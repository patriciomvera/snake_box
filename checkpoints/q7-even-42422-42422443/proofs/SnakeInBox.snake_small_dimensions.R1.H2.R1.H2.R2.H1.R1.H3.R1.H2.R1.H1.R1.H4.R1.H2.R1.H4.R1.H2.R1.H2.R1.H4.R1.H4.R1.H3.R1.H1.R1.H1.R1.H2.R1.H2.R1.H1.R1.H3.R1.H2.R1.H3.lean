import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s12440 : Store4 := (node (node (node (node (node (lf 57349) (lf 12953526453) (lf 3318163) (lf 84670985486350)) (node (lf 1215988393071165446) (lf 1761367) (lf 837764095133827116) (lf 81371243003924)) (node (lf 12684861595) (lf 69826572574767) (lf 76974940848136) (lf 1048686)) (node (lf 26941055082509) (lf 3227913) (lf 666609718046916620) (lf 26941055082509))) (node (node (lf 872488965) (lf 139101174472885) (lf 3506547) (lf 1048590)) (node (lf 46732801155093) (lf 2064540) (lf 105560633049152) (lf 1062934181703106586)) (node (lf 12751986838) (lf 7852564565) (lf 74775380738056) (lf 12751986838)) (node (lf 130304812884109) (lf 3195157) (lf 738667312084975628) (lf 130304812884109))) (node (node (lf 11074183301) (lf 869299194305118384) (lf 702645111196188696) (lf 7382548494)) (node (lf 14429642899) (lf 64328745918533) (lf 1144050653250650224) (lf 882795694300626980)) (node (lf 24741763391523) (lf 17114833147) (lf 738665111987978248) (lf 24741763391523)) (node (lf 11215908654132681343016) (lf 3391789) (lf 846753700457709580) (lf 11215908654132681343016))) (node (node (lf 79791760605869319544422404) (lf 12027736542807803314182) (lf 6420241643651337650206) (lf 738671711339446292)) (node (lf 102265051635858) (lf 8255299691) (lf 81371846983700) (lf 11812208688)) (node (lf 2751782947) (lf 70927023743073) (lf 882780301137838088) (lf 2751782947)) (node (lf 93091568025198314593337380) (lf 3227973) (lf 9932275726) (lf 93091568025198314593337380)))) (node (node (node (lf 286727) (lf 1531963) (lf 3457383) (lf 90164651393038)) (node (lf 1155209) (lf 16711852185) (lf 94565516771372) (lf 8707601877799440515098)) (node (lf 12684861581) (lf 13503584177088541573166) (lf 630578720930889736) (lf 96763332050992)) (node (lf 59926672416781) (lf 3178765) (lf 6493947545257412608012) (lf 59926672416781))) (node (node (lf 1409392645) (lf 4362592303) (lf 3187075) (lf 1062946276330831886)) (node (lf 83418980840616371656237060) (lf 53332690001951) (lf 1116998268757999680) (lf 107763145932836)) (node (lf 4362330137) (lf 16443416757) (lf 666607517949919240) (lf 4362330137)) (node (lf 61026184060967) (lf 3162395) (lf 107761535320076) (lf 61026184060967))) (node (node (lf 1006706695) (lf 565315) (lf 1143997876692320280) (lf 8590704654)) (node (lf 1677910037) (lf 15369789605) (lf 90167939727374) (lf 90167336026148)) (node (lf 88253503491431971867082756) (lf 14020102025499227619388) (lf 103363220307976) (lf 88253503491431971867082756)) (node (lf 11879702701) (lf 3309873) (lf 882782500161093644) (lf 11879702701))) (node (node (lf 11342651529) (lf 5839167571) (lf 864777994706092062) (lf 9932685332)) (node (lf 4093878299) (lf 13429788193594314408036) (lf 11811577904) (lf 12617367612)) (node (lf 15503515783) (lf 70926621089857) (lf 1062924286098653192) (lf 15503515783)) (node (lf 9002857884217955877012) (lf 3162439) (lf 81368558239758) (lf 9002857884217955877012)))) (node (node (node (lf 77978150488493595035746308) (lf 1126004373065261234) (lf 3260781) (lf 90168543707150)) (node (lf 1543675923) (lf 6376087635) (lf 95665028399150) (lf 10335535130)) (node (lf 6375596059) (lf 70926084186161) (lf 666607512983814152) (lf 107758448328772)) (node (lf 59927477723149) (lf 3293453) (lf 693631317019148300) (lf 59927477723149))) (node (node (lf 4630683653) (lf 17114341567) (lf 3383707) (lf 103361475477518)) (node (lf 7822230218758660702340) (lf 12913288357932669026334) (lf 9371981922920320254016) (lf 11006754852)) (node (lf 6509797401) (lf 2089207) (lf 6051225685288554807304) (lf 6509797401)) (node (lf 11142328850567594819598) (lf 3211553) (lf 9396142092) (lf 11142328850567594819598))) (node (node (lf 4764852231) (lf 11953940559313576148996) (lf 6420223628153316507676) (lf 6051225691885624573972)) (node (lf 31337759285257) (lf 130307497435301) (lf 7986724878) (lf 1062939679395774500)) (node (lf 99517413499043) (lf 1139548161054703804) (lf 129751499767816) (lf 99517413499043)) (node (lf 434227) (lf 3473719) (lf 76973196492812) (lf 434227))) (node (node (lf 221195) (lf 1531287650685304852) (lf 86868935573534) (lf 7231916391796985692180)) (node (lf 1946329101) (lf 139104127590573) (lf 15838666860) (lf 129755526299716)) (node (lf 10920724715757726105608) (lf 116061638510494949099438144) (lf 76972122292236) (lf 10920724715757726105608)) (node (lf 1515671) (lf 3260747) (lf 81372450553870) (lf 1515671)))) (node (node (node (lf 1204359) (lf 95509714830349899516968988) (lf 3285391) (lf 573454)) (node (lf 1220629) (lf 16980287645) (lf 864790089333997620) (lf 8707655920994969059354)) (node (lf 6375858207) (lf 2056403) (lf 792708304429236232) (lf 7382745158)) (node (lf 130304812916909) (lf 3244303) (lf 7231862344203410636812) (lf 130304812916909))) (node (node (lf 13221568645) (lf 17114325151) (lf 864776894858919964) (lf 107759522054158)) (node (lf 5838675991) (lf 15504023779) (lf 117655261151318) (lf 792723700679311396)) (node (lf 1297089473536049180) (lf 2040053) (lf 90169080578056) (lf 1297089473536049180)) (node (lf 12752117926) (lf 3309861) (lf 792710506539778060) (lf 12752117926))) (node (node (lf 1122313) (lf 14228693124) (lf 864776897878818844) (lf 6493992585651732906004)) (node (lf 828746454143238280) (lf 16711999657) (lf 16576937998) (lf 11811733552)) (node (lf 8412490009117514285188) (lf 17114775742) (lf 792708307516522504) (lf 8412490009117514285188)) (node (lf 1482931) (lf 3309885) (lf 1062926485256241164) (lf 1482931))) (node (node (lf 1206988891270258698) (lf 1745045) (lf 1144006672785342504) (lf 882786897133862932)) (node (lf 86322065875085) (lf 16913375404) (lf 1062952874139287612) (lf 901190)) (node (lf 11879653513) (lf 3326211) (lf 6493920523659648335884) (lf 11879653513)) (node (lf 9076653869361316282518) (lf 3490135) (lf 882790193923571726) (lf 9076653869361316282518))))) (node (node (node (node (lf 155653) (lf 12416622761) (lf 3514795) (lf 11006148622)) (node (lf 1215997189164187654) (lf 52232641372183) (lf 864785692898099244) (lf 81371243200532)) (node (lf 103914386137229) (lf 69826438324271) (lf 6936606350433440595976) (lf 882802290296651824)) (node (lf 59926672416805) (lf 3260681) (lf 666609719254876172) (lf 59926672416805))) (node (node (lf 1409359877) (lf 106115557073053) (lf 3539315) (lf 882802288551657486)) (node (lf 83417800140907063963435012) (lf 16913170588) (lf 954868680561950784) (lf 1062934181703303194)) (node (lf 2080612377) (lf 7852564533) (lf 6051198663690790535176) (lf 2080612377)) (node (lf 846773498580074636) (lf 3227925) (lf 738667313292935180) (lf 846773498580074636))) (node (node (lf 13221666949) (lf 106115624304816) (lf 7084261376612771282968) (lf 8590508046)) (node (lf 10671546503) (lf 59930162274341) (lf 12013600776) (lf 882795695508586532)) (node (lf 55528088969251) (lf 16980598971) (lf 8707601867903835865096) (lf 55528088969251)) (node (lf 11216124826914795126824) (lf 3440943) (lf 846753703142064140) (lf 11216124826914795126824))) (node (node (lf 9740205152083657170950) (lf 40136939708425) (lf 7084324430306089467934) (lf 96766955749396)) (node (lf 1286173) (lf 1941613) (lf 10335182874) (lf 107764756545596)) (node (lf 3154452519) (lf 70927023743041) (lf 882780302345797640) (lf 3154452519)) (node (lf 103915996881045) (lf 3260741) (lf 792714901499052046) (lf 103915996881045)))) (node (node (node (lf 548871) (lf 11585104751532957909018) (lf 3178861) (lf 90166262005774)) (node (lf 1450125) (lf 14363033752) (lf 9371909854331165917228) (lf 96767358402586)) (node (lf 846763051944411276) (lf 70926084202605) (lf 8707493781512778776584) (lf 96764405792816)) (node (lf 33538124849165) (lf 3195149) (lf 693631313126834188) (lf 33538124849165))) (node (node (lf 2483134469) (lf 4228243487) (lf 3219847) (lf 882808885621522446)) (node (lf 6641530511650192507012) (lf 69825498701855) (lf 1135012667535917120) (lf 11006427172)) (node (lf 6509813785) (lf 1040503) (lf 8707529810309797806088) (lf 6509813785)) (node (lf 61027123601455) (lf 3195163) (lf 9395814412) (lf 61027123601455))) (node (node (lf 4764803079) (lf 581699) (lf 6346391615862070296604) (lf 129749754937358)) (node (lf 1677910025) (lf 15906676933) (lf 417806) (lf 90168543985700)) (node (lf 88255274414894044227608610) (lf 16980599021) (lf 107761266884616) (lf 88255274414894044227608610)) (node (lf 11879686313) (lf 3473717) (lf 882782501369053196) (lf 11879686313))) (node (node (lf 756688309476966532) (lf 14430150867) (lf 864777996316704798) (lf 9932881940)) (node (lf 15944730714125) (lf 13429734148749317144620) (lf 12616958003) (lf 12617515068)) (node (lf 1384489) (lf 70926620958785) (lf 74774173433864) (lf 1384489)) (node (lf 93696104730989123072213014) (lf 3227975) (lf 81370168852494) (lf 93696104730989123072213014)))) (node (node (node (lf 1106053) (lf 35738222026805) (lf 3309933) (lf 11811553294)) (node (lf 1812111379) (lf 8255168603) (lf 1144009971320029230) (lf 129752707727386)) (node (lf 6375596055) (lf 111830139851395718072385586) (lf 693629111150690312) (lf 1062957271447486532)) (node (lf 11068532865974057410596) (lf 3326221) (lf 90169349013516) (lf 11068532865974057410596))) (node (node (lf 4630814725) (lf 12819325087) (lf 3441023) (lf 107756837699598)) (node (lf 7822230220957683957892) (lf 8657838175) (lf 1116998268758130752) (lf 11006902308)) (node (lf 6510092313) (lf 2023655) (lf 84671522357256) (lf 6510092313)) (node (lf 11812593830) (lf 3277089) (lf 9396289548) (lf 11812593830))) (node (node (lf 4764917767) (lf 97926681115941660810297348) (lf 7084360458003596869660) (lf 84672327663636)) (node (lf 10268893321) (lf 1892455) (lf 7986855950) (lf 1062939680603734052)) (node (lf 125906229469349) (lf 70927023726687) (lf 9127706632) (lf 125906229469349)) (node (lf 483379) (lf 3506487) (lf 76974404452364) (lf 483379))) (node (node (lf 1155085) (lf 1745107) (lf 1144001175227203614) (lf 792714902975676436)) (node (lf 4093878293) (lf 16913375460) (lf 901171) (lf 13154238532)) (node (lf 97318121808009) (lf 3162371) (lf 76974403993612) (lf 97318121808009)) (node (lf 1564839) (lf 3342667) (lf 10334978062) (lf 1564839)))) (node (node (node (lf 1335431) (lf 103916399665325) (lf 3309935) (lf 770062)) (node (lf 15944596496403) (lf 2064596) (lf 864790090944610356) (lf 7231970438291049119770)) (node (lf 52228882915343) (lf 1859795) (lf 846751500762988552) (lf 129750962896966)) (node (lf 103915460010125) (lf 3260687) (lf 738667309400621068) (lf 103915460010125))) (node (node (lf 10000375941) (lf 4362575921) (lf 5829873772398985314328) (lf 107760730013710)) (node (lf 5838725143) (lf 15504007331) (lf 136347495825504) (lf 8707655926492527198244)) (node (lf 1297089473536049176) (lf 2039993) (lf 6493992579054663139336) (lf 1297089473536049176)) (node (lf 1450033) (lf 3375401) (lf 8707655913298387664908) (lf 1450033))) (node (node (lf 9740061028098481635332) (lf 15302434948) (lf 9371810766343270563868) (lf 738671709057744916)) (node (lf 85231410240267290920763402) (lf 15436906664) (lf 9932529684) (lf 11811930160)) (node (lf 8412526037914533249156) (lf 70927023808625) (lf 792708308590264328) (lf 8412526037914533249156)) (node (lf 1532083) (lf 3350935) (lf 1062926486464200716) (lf 1532083))) (node (node (lf 9887652997285959254020) (lf 14295802005) (lf 7084333445201925619756) (lf 882786898207604756)) (node (lf 103914386186389) (lf 69826572574827) (lf 5460866824533992112136) (lf 901214)) (node (lf 6789194545579406164104) (lf 3383707) (lf 7231790286609372577804) (lf 6789194545579406164104)) (node (lf 3825639465) (lf 3490139) (lf 84667093172238) (lf 3825639465))))) (node (node (node (node (lf 286725) (lf 16711622837) (lf 3391845) (lf 846766893925957646)) (node (lf 1215997190170861578) (lf 12618104422856248672278) (lf 864785693971841068) (lf 81372451291156)) (node (lf 10537312397) (lf 13503584177088541573222) (lf 7231754255613330292744) (lf 8707746005082144538672)) (node (lf 33538393350157) (lf 3293449) (lf 6051225687487578062860) (lf 33538393350157))) (node (node (lf 2483101701) (lf 103915996946589) (lf 3252619) (lf 96761721257998)) (node (lf 83418980840616371656237074) (lf 69825498701915) (lf 954868681635692608) (lf 84669778083866)) (node (lf 4362330141) (lf 16712114357) (lf 81372987424776) (lf 4362330141)) (node (lf 1062952877965025420) (lf 3277077) (lf 96766418878476) (lf 1062952877965025420))) (node (node (lf 13221798021) (lf 106115624272048) (lf 711652310450946072) (lf 129749620604942)) (node (lf 14429642887) (lf 13134604257418382426148) (lf 16577003528) (lf 90166262284324)) (node (lf 55528357437477) (lf 2072701) (lf 738665113061720072) (lf 55528357437477)) (node (lf 11216124835161333678124) (lf 3178801) (lf 882782499087351820) (lf 11216124835161333678124))) (node (node (lf 9740205152083657170948) (lf 876635) (lf 7895981169550786134046) (lf 103364025614356)) (node (lf 1946378261) (lf 62129722662957) (lf 11006271524) (lf 12617236540)) (node (lf 6912548903) (lf 70927023611969) (lf 1062924286098456584) (lf 6912548903)) (node (lf 9002857885867424759972) (lf 3293509) (lf 846758097832804366) (lf 9002857885867424759972)))) (node (node (node (lf 286739) (lf 138001394393243) (lf 3195245) (lf 1062939679260966926)) (node (lf 1450121) (lf 16644751512) (lf 1144008871808598060) (lf 103364428267546)) (node (lf 1302559) (lf 62129856946225) (lf 630578722004631560) (lf 1062946276331208752)) (node (lf 59927477723173) (lf 3244301) (lf 693631314737446924) (lf 59927477723173))) (node (node (lf 4630618117) (lf 8523341855) (lf 3375485) (lf 103358791122958)) (node (lf 7822122132367603810436) (lf 69825364451359) (lf 1144019866924875840) (lf 11006623780)) (node (lf 6510092319) (lf 974951) (lf 666607519023661064) (lf 6510092319)) (node (lf 61026184060943) (lf 3277083) (lf 9396011020) (lf 61026184060943))) (node (node (lf 1543626759) (lf 55531042054213) (lf 7084261378811794538524) (lf 129750962896910)) (node (lf 1677893641) (lf 15906676901) (lf 1466382) (lf 1062939679261442084)) (node (lf 88255274414894044026257412) (lf 16980549869) (lf 9127378952) (lf 88255274414894044026257412)) (node (lf 12953460909) (lf 3359031) (lf 76972122750988) (lf 12953460909))) (node (node (lf 106507) (lf 14430134419) (lf 864777997390446622) (lf 129752305074196)) (node (lf 33537051025429) (lf 13429788193594314407980) (lf 573491) (lf 13153910852)) (node (lf 26940786647049) (lf 70926084087873) (lf 74775381524488) (lf 26940786647049)) (node (lf 1564857) (lf 3162443) (lf 1062930883167813646) (lf 1564857)))) (node (node (node (lf 1204357) (lf 95507501207548606221221916) (lf 3342701) (lf 12616957966)) (node (lf 5570207763) (lf 6376087579) (lf 95665028595758) (lf 7231916395095520575514)) (node (lf 4228112399) (lf 2007267) (lf 738665108095483912) (lf 107759522267204)) (node (lf 103915728511141) (lf 3162383) (lf 6493992581253686394892) (lf 103915728511141))) (node (node (lf 10000343173) (lf 12819226783) (lf 3277185) (lf 107758448312334)) (node (lf 7822230220957885309060) (lf 6913040483) (lf 1144019866925006912) (lf 7231916400593078714404)) (node (lf 1297071879068287000) (lf 2023639) (lf 6493947543058389352456) (lf 1297071879068287000)) (node (lf 12752126127) (lf 3195173) (lf 7231916387398939181068) (lf 12752126127))) (node (node (lf 10134560903) (lf 11953940565910645915652) (lf 864776895194464284) (lf 6936669407425293664276)) (node (lf 10268876937) (lf 13208400238163494748198) (lf 8590352398) (lf 103365904662576)) (node (lf 6641602578041397330052) (lf 115457138711704186634616894) (lf 7231916385199915925512) (lf 6641602578041397330052)) (node (lf 417827) (lf 3522875) (lf 1062926485121908748) (lf 417827))) (node (node (lf 1206980094170578948) (lf 14295916693) (lf 864783493874843688) (lf 792714905660030996)) (node (lf 4093878285) (lf 138554371768492) (lf 1048695) (lf 770118)) (node (lf 11879653541) (lf 3227907) (lf 6051198665889813790732) (lf 11879653541)) (node (lf 1564823) (lf 3391829) (lf 792718200033984526) (lf 1564823)))) (node (node (node (lf 1335443) (lf 139100906021045) (lf 3482023) (lf 15838576654)) (node (lf 46730922074131) (lf 1736860) (lf 1144013269855109172) (lf 882790195668746266)) (node (lf 10671571094) (lf 9224480056518695862450) (lf 74773099036680) (lf 8590835782)) (node (lf 130304812884133) (lf 3293455) (lf 738667311011233804) (lf 130304812884133))) (node (node (lf 11074117765) (lf 8657575997) (lf 6420169582758764707864) (lf 6308806670)) (node (lf 84023517438318590189256710) (lf 1876069) (lf 139646433362016) (lf 882795693226885156)) (node (lf 1297089473536032792) (lf 8523849851) (lf 7231862342004387381256) (lf 1297089473536032792)) (node (lf 26941189365801) (lf 3408169) (lf 792710507613519884) (lf 26941189365801))) (node (node (lf 9740205143286557491204) (lf 125358554259588) (lf 1144000075715575836) (lf 8707601874500905631764)) (node (lf 85232590831888008332066826) (lf 16644866216) (lf 9933086740) (lf 129754184122416)) (node (lf 8412526040113556504708) (lf 70927023808609) (lf 8707709954294892953608) (lf 8412526040113556504708)) (node (lf 1482805) (lf 3547567) (lf 76974404780044) (lf 1482805))) (node (node (lf 11611119757) (lf 14295802005) (lf 7084360466799689891884) (lf 81370169262100)) (node (lf 10537361557) (lf 69826572574823) (lf 5682227753418909384712) (lf 1048670)) (node (lf 1417261) (lf 3178761) (lf 666609715362562060) (lf 1417261)) (node (lf 4362543145) (lf 3211615) (lf 1062934181702746126) (lf 4362543145))))) (node (node (node (node (lf 155655) (lf 12416524441) (lf 3424615) (lf 882795691481792526)) (node (lf 9961448981879698046982) (lf 135254360342678) (lf 9371810775139363586092) (lf 6493992588950267789338)) (node (lf 12684861589) (lf 13503521126143666995246) (lf 630578719320277000) (lf 882802291370393648)) (node (lf 59927477755949) (lf 3326217) (lf 84671790792716) (lf 59927477755949))) (node (node (lf 4630585349) (lf 139100905971869) (lf 3449251) (lf 96763331870734)) (node (lf 83418980840616371454885892) (lf 69825498701911) (lf 105560633245760) (lf 96768029491236)) (node (lf 6509813789) (lf 16980549813) (lf 6493920521460625080328) (lf 6509813789)) (node (lf 1433647) (lf 3227927) (lf 103363488743436) (lf 1433647))) (node (node (lf 1105927) (lf 106115490054320) (lf 864774697781821464) (lf 7382745102)) (node (lf 1253401) (lf 13134604253569890156580) (lf 90163376324622) (lf 1062939679261245476)) (node (lf 55528894308389) (lf 70926889492541) (lf 738665114269679624) (lf 55528894308389)) (node (lf 11216124835161333661736) (lf 3211569) (lf 8707745985290935238668) (lf 11216124835161333661736))) (node (node (lf 10268778629) (lf 1486246157188874250) (lf 9371720695450234617886) (lf 107762072190996)) (node (lf 1946378253) (lf 68726792429613) (lf 11006828580) (lf 129754989428796)) (node (lf 15503515811) (lf 70926621089889) (lf 74774173237256) (lf 15503515811)) (node (lf 9002857885867424759956) (lf 3342661) (lf 882786895388639246) (lf 9002857885867424759956)))) (node (node (node (lf 548883) (lf 855787295844221082) (lf 3244397) (lf 90167335747598)) (node (lf 11812307080) (lf 16644735128) (lf 864786792409727022) (lf 107762474844186)) (node (lf 2080595983) (lf 70926084202545) (lf 630578723212591112) (lf 103361475559484)) (node (lf 59926403915789) (lf 3260685) (lf 693631315811188748) (lf 59926403915789))) (node (node (lf 2483200005) (lf 12953575583) (lf 3416479) (lf 1062952873400696846)) (node (lf 7822230220957885309074) (lf 69825364418591) (lf 1026926275673751616) (lf 129753378816036)) (node (lf 4362313753) (lf 974935) (lf 666607520231620616) (lf 4362313753)) (node (lf 61026049777679) (lf 3178785) (lf 129751768203276) (lf 61026049777679))) (node (node (lf 2617368583) (lf 11953868501719538221060) (lf 711654509474201628) (lf 8590835726)) (node (lf 3825410069) (lf 15369543845) (lf 2023438) (lf 90167336222756)) (node (lf 88255274414894044227608580) (lf 16980484285) (lf 9127575560) (lf 88255274414894044227608580)) (node (lf 864788446912544936) (lf 3424567) (lf 1062926485121712140) (lf 864788446912544936))) (node (node (lf 122891) (lf 1744981) (lf 9371810767442782191646) (lf 9933013012)) (node (lf 33537051025421) (lf 13429788191944845590572) (lf 15838576691) (lf 13154107460)) (node (lf 10920724719606218145828) (lf 116061638510497148122693696) (lf 9395355660) (lf 10920724719606218145828)) (node (lf 1515687) (lf 3195211) (lf 81371242594318) (lf 1515687)))) (node (node (node (lf 1335429) (lf 95509714830349899919622172) (lf 3162479) (lf 13153894414)) (node (lf 10403094675) (lf 12765696389844703002650) (lf 1144009971320356910) (lf 792718201510559770)) (node (lf 6375596047) (lf 2007251) (lf 9126920200) (lf 107760730357828)) (node (lf 130304007577765) (lf 3211535) (lf 6936714439023520940044) (lf 130304007577765))) (node (node (lf 11074084997) (lf 17114325167) (lf 3309953) (lf 1062957271447273486)) (node (lf 2080579607) (lf 6778806307) (lf 9372062987713613070400) (lf 792723699068698660)) (node (lf 1297089471254331416) (lf 2039929) (lf 8707556831907562078216) (lf 1297089471254331416)) (node (lf 104465417232550) (lf 3260709) (lf 792710504929165324) (lf 104465417232550))) (node (node (lf 11208302727) (lf 15302557893) (lf 864776896805077020) (lf 90169885884436)) (node (lf 12416393353) (lf 135255434215590) (lf 12013535246) (lf 107763951239216)) (node (lf 8412526040113757855906) (lf 17114808566) (lf 792708305905909768) (lf 8412526040113757855906)) (node (lf 417811) (lf 3277117) (lf 76973196689420) (lf 417811))) (node (node (lf 1206988890263601156) (lf 1745093) (lf 92366493712424) (lf 846758098504220692)) (node (lf 33537050976269) (lf 15906668716) (lf 1062952873400696883) (lf 15838576710)) (node (lf 11342749833) (lf 3252619) (lf 81373255860236) (lf 11342749833)) (node (lf 1368215) (lf 3408215) (lf 846761396367736846) (lf 1368215)))) (node (node (node (lf 89070240841860) (lf 106115557138589) (lf 3359091) (lf 901134)) (node (lf 29139004497941) (lf 16913170588) (lf 105559559307328) (lf 84668704145434)) (node (lf 12751986842) (lf 8389566565) (lf 1062924286097997832) (lf 129749754937438)) (node (lf 130303739076749) (lf 3326223) (lf 8707601870102859120652) (lf 130303739076749))) (node (node (lf 13221601413) (lf 8657575985) (lf 7084252369413516525592) (lf 129749620408334)) (node (lf 10671562903) (lf 59930162520133) (lf 1144050653250650208) (lf 8707745998485074772004)) (node (lf 1351717) (lf 8389615707) (lf 738665110377365512) (lf 1351717)) (node (lf 35737416622125) (lf 3457321) (lf 7231970430594467725324) (lf 35737416622125))) (node (node (lf 9740205152082650513412) (lf 12027664485213765386246) (lf 1134992876326748188) (lf 738671710131486740)) (node (lf 86871888846994) (lf 7449976939) (lf 81368558493716) (lf 11812061232)) (node (lf 8412526040113757855876) (lf 70927023808577) (lf 882780300064096264) (lf 8412526040113757855876)) (node (lf 33538661720085) (lf 3195205) (lf 738671705165299726) (lf 33538661720085))) (node (node (lf 94568470126724) (lf 16443416725) (lf 810742497369554988) (lf 1062930883168223252)) (node (lf 10537361549) (lf 62129856897071) (lf 6051162634893771505672) (lf 15838593132)) (node (lf 33538393350181) (lf 3211529) (lf 8707529812508821061644) (lf 33538393350181)) (node (lf 3825541145) (lf 3277151) (lf 84669777526798) (lf 3825541145))))))
set_option maxRecDepth 524288 in
private def p12440 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1043b5815c8f7b039c1de47bb828a051c10c47b9839a090a3dbc041016200740ad47b58236104a3d9c18b00f51ec608380ae847308e40f347af80921e5c02f47ad805a01da1fdc7270e520fea3d5c04900a2141a21bc02d086d0306060801e810f014404347a9805a1d34127455780a201242ab47a78092017a3d2c0ef00f11e8e02080aa86ef09241bb44238092108c1c447a183120c3417643f987f203723cfc05104bd1e2e1a982b08e871d0c03d440580a208420dec02100921014040875700ba08ac05b81bd02c60eea1e0c391073a01dc0008080877b00b403a419380de046c14a878b010105be0b7819307820ef23cec02b0797063c03b43bf877e0f2a218c4310eb50b160b782c507d70fac1de479b8076041403f475180461d423ccc0f90eb51e5e211837c8f2b0cd41c64793809609c601082708f231ca41e2478f822e02123c6c01900d51e2e1cf83f28e97009c13184130e960942210c263004e1cbc16184208f1300cc16182548f0f0144040478583ee04823c1c1ad01091d260498284886308cc070442b821e104a01fc03f0e9107e616180d785be10c2069c0d701a607e21fbc0fd07eb025c07043dd86fe0e2c20b43d582220a541ee431387aa0c4a142c111052a0372138c0f108561d42134c269050a09c41fa83f68e830c9419d87408f03006c0ad4137826e1dfe1d9839a8e7f00d439f477d822e02023bdc0970ef300d43bbc27901aa02b23bac051021e039c3b9c0810e5601d23b0c2a301c208cc0ed47558092017221bc43700e91d46066805c8e9f060403b473b886a096a396c11b01091c8605583290159080e1018740886f1a2c1284435872e0e2c03b442f87260fca021c0430ea10b4600e8158816b0b443b040af816a0054057442b8eca01d2214c2cb00711026165873a875b1cac03d435988120d62133c3ad04cd109e1c48074884b0b3417b44238e520202210c77304a110660248730882f008403a40eb852a03aa209c049010110160248082880705dc0354401835a096a1fdc11b07b60fe6003808087e30b7c0d68308877700841dd43ef80da104a1eec0710ea9083e036820e86ef00b41bb40eb805203aa02bc24900ad0f6e038874e85ab0cb416a424f8492093a129c24904a50956124825484a30924128420b83a6082a142c32f05090d56197872084c30cac1aa40db80e2036a12fc24b04c1037603880dc810b01bc04241e183a20782043c06f010d020603780808423092c12f407580da01d203cc06d00f101ee036807a83b7076c10843d587ba0f521abc42706ad00461ed8010873f0f6c1cf437588560dd21dac42b07690a5e201829687db100c1fc43eb885e10121e0c42f07810f66200843687a710041ec43d1883210d205ec42501790cd62128334879f10941f5437388520dca199c42906650e9e21484168627108c189437988420c4a14bc3fb052d099e1f8826686eb0fbc133437387da099a0f5c3d303d50d661e881ea86af0f3c0f540bd874e02f2008c37900210cd61ba801086670dcc008425b80de1cb201cc03904b50cc6198835683cf0cc41ac41d983b2079a16bc33305ad0a1e19a82868e8f09bc14e43ff88320ffa075c06d01d6024c3a3807a8ee70f7c1bf441b8802106a3b8c3530611015e016818f05860dda02ac05500ad1dbe0b582d305b5015e02b81f887771d5c02e81ff07751db620782ea870f0f6c1c3415f8502031c145404584ee011412c415780961d5a00bc15f002e055a1d5c42b07551dae00e80b08ed300dc0bb815e8ecf00e43a441a5834a057a3b2c37f071710ac1c5476383121b9a3b0c04504b51cde39b81c4848308bc09081f104811d7e13c829a8ebb08ec0e243a9803605621d0c37f00cb10ac1d0406380ca000403143a3871e0ecc09e4343884a0e8a09ac135075210a41d74211868608421ebc41907ad0e4e1ed8392886709dc14e43b388320eca203c407084e10ca167c03f059e096a3adc09701bd1d6601080768eaf008402f475581ce086c0498746875b10641d647538e8601da3a8c27b01591d0e39182ec879310041e44413805a1d0a13ec04304fa096210dc06d005203c403a420f805201ec39182ea83cb1004209415183b6086c0f381e5041e01040a88097003d097601c825c872b0e54214837c87e70fcc1334381884a0e02206c42b08191d3e14a811b01b909160fa82448e9b1a2c03b474b872e0f7e21583de8e9309dc12c474781ba1d1639383888e8701d4127868b87260f6c1f34655845e09121e6c279051d0eee0b781eb079a0eea1a0c33106820d5a1fac42f07e908060ec822104020c9c0f3441d8d16046c36d43bf883a0efa0f4c1d903d1047e0738654823b04740fa811e883f0e2c21583b088131074204437b86f6107c189474183b2079239fc0d500d50e9635386dd031e16920dac1910da906ce0d981f30369091e20c83a48487091c0f682428e7b12b425e8369097d103e20783e1884a0f8239dc03f04b51ce60e18737871610ac1e3437780ee0e341bb83e104a11cd612482c300660942399c033049209440a683e5077310041dc4731835a020a03bc06d00ed1cbe019816d04c6012c02f408380de020a1f4c42907d110c618682ea879b10c41e6472d80a2020a395c3890e5310a41ca472788520ea2392c3ab08560e5a391c41308020e42390c2690509) (ReplayFast.packedGroup 6 0x72421b807507ba0e2c0a287b08393038c0ca41af886e0af417b41a7820e065613c829c82bb049c09883a082ab010430e40e1805a139c3e340b7852a046c3c540b388ee11e41b1847480bb045c3c3405781f61d6a020c08d008201740ba8057005a145c1bb8077057a0e241f4806385b60b4c3cf854c8083018c0be805d02ea073c0c880570a92010421b82bd05ca0b9c00b8221043e117a031c1a700ae145c02e81910a9205f4016804100ea0e24394825b0a99010626184c501c6039c07885330a4a01041fb820d01c10176196805780ba05d401680b300ee0e241f4872906ee0af416d82d300ae018c024879f0efa09c433e406382ea0ddc15e82db05a600b403b838d06860e041c483e9072207940aa80f104e2018c0258195016e19020aac7c30bd1015e02e817501660ddc15e82db05a600b403b838d07020e241f4839107a61ea413781bb02ba055402487330f3e0ccc0ee80570e3a1c3c07a87dc82ab0ddc15e8175005a01dc1c683810f5209bc0ae82db05a60e241f4839103ca02dc1c483e90f86190205bc7c30c5a1f6c3214057819601241c6838107121ca402b802d00da092416f84130422020c09181af0f2a0eec13a830b09e9017601680b300ee0ddc15e838d07020e241f4805700ba01243ab816b05b60b4c3cf86aa80bb00b403b838d0702015c0ed8155005a015c26484c703761d5c02e80b7019607240e684910942058c11483ba83b702dc24441558096182205bc0570c220c2c30740b3816e05d40c8817d00ae00b40598075086e0e241c682bd0e520e041a1806302aa1784024877d0cd5055621b82bd032206ec3b084eb04fe1ba2059c17d005a038c07380f101661784332865309b6137407082bd04a20f7c3d840e182ea005c16880e1043a0a82059c0e701c605d405981550d1a1ddc1fb823303b61d7a0aac02d09d6078c0aa82bd003a09443d183e7018e0e1c3aa40b382ea133c26686150be61d841fb820d016502de02b81bb0c061ac427384e5005a02dc3d883df06a909fe16f804900ae00b403682490f2a01d421b82e504eb0e4420d8305016d05760ca815c80c7033403186a707ad083613a827f0592083418e47dd868e08f410c40d9817e036217ec2fd09251f6e1a387988f8f02dc03a42e985be0c2c17443a180920e823dbc18f032218123d8c37f072e06f23a1c30b05be1d0a3d2c1910c291d0e1a380f70e851e6618580c88ec313ac30a473981ee01ea399c7590eca1d52275c19509d502de0248389071a1ca41c08081010602dc02e432d80ae14e205bc0b7045606bc1dd432b81ce044409c424f805a0a6c150826f01c6093a182c32b065a0c12357c1e30f490a7e083829e8d4f05ac0ee801682af098c0ab409d813a017209dc2b3047e04ea170c3110f310a4e170829306e5100e39c8746879b035414b428381aa0f3204ac09501260a0a1fac18f0d4d0fb60c086ae86f3009c06681df01e61ccc00680a2826b044409a874886df0b7c1b940bb87da02ea118c23103cd0cce02e805f018e05ac3db429784f21d82141c29706f1074611f835306dd032616f82ec813b027419940bd81f20fd2019c2df061a00ca048c037080500ce01982c303060742029c09100a6032414180bc8ebb061c3ae476183c61ec2133c27903361d8209cc23f056604e2038c071052a099c3a447a5812e03ec3d144cb80e2132a3bdc2c303060baa345c23d02710b4600a82d0823f03d4078811e849f01ec345824e89d3066427444cb852a0dca0aec1e302ba005c063816b00c50f5e0668751000e028a06dc0db0995085603d83d704291db61a784ed82020a82020c09701f60102059c097008301040f180b286070c0c21744eb83c6005a1f8c30d07e1138e0c887a4836b06240da41d5832e10920e8c76d04a1036e016824900de075c0ea80db02fa01dc1c4833300a213b206dc4e303a2036c274c34f05e9074615e82cd09ca074427444e381b60cd60cc87cc83a300b40e840db89da13ac06d802d049201bc0eb81d500a20cd43ca839901c603dc04084db021a1d6c271474581fa1dea0e9c0bf0241036e0eb81d301ce043c1de874501b51e6611f81c48e9f0c3418341d18e9e06041c883b903a11e560eb81d5005a1e541de4173806e05ca0aac04102a907460ea81d1005605321aac7c706aa0ef23bbc0fd0eb507e60c181f881a7034c035442d81aa1dda1bdc0490ef90d261bd842d06911d8608280970ec21e623a4c0e50e911f6615e825685970b2c3e247d78596095a3eac26308091f4e01d807e8fa309e40ec433d831218720b9c17302b108de11b81e684c30cf413044238846105a1e5c02d07961a2c3c442a385460af4137825487bb008402483dd00bd1f3e10281d887af0f5c1c747cd869e0be2392c0ff02390f6e13c828a810f046c1ed8725010d1dde01a878d0eed1f2e0428791038907f60e181fd0389066e084819a8f2f00ac3a743a9883206b40fbc7910385066e01e819b00fd05ee0fb817a86130c2404143a18f2e0172009c01307510c261ce841b0611018603083a1014505560f181548f93059415a82d484230454209415f871a0e041c483e9009601740af82108f8f00b412747c584ee095a3e1c04b04bd1d1e0c4807686ab038c3a340bb81760d523e0c0ff05391efe034820701b103be07783fa8ed7012c131805c82bb)) (q (ReplayFast.packedGroup 6 0x43c34e425b822e04442fc4213890211fc109848281f304ac39e84bb06be129a01dc03b01f201fa12ac11701ea0912129c3b1075e0eac39483f884a316ac0c086d884970af4129424585661a2a100c1a10f99054e0148738817f0bcc100829a815f00a407883ad0ef9010e07180d500860f343a2869a808709ec02180af04ba054c05f401f803e0b5a057c27b01aa02ba117c1850dc508960c286e882eb0d3c11741698aee1d242c341518d2a19c43a28554825b077c07b800282531d9c2d440d380aa034a092c5890eee15e2091c243093e048605e86e1047a1b52076c1df0931018e006806281bb03340fb40c3880206b40a140bf802a1e3205ec23b02e902ae07680dc81531d9c31a40a5824604b409481250881025e082879b012e00ec05e80df00c204840f680bf01861c840a880aa800702a400180a4803f059c0b4801e818b089406241fb835a00b439d414583f6051211bc789081e1dea119c0270ed5072e19481ca83af00a4119409583ae0252119c1910e8504d6072813483ff061c37541eb80a207aa0f8c1f1048902ce07b80b2813b0c5c04e415f8dd606143704001861a06240af81ad0002100a0a3c1ef043505161918147028903f607e819482c307fc0b085ae83ff05840ff422f833a0bd2100c26f0401002e39482df06e6002c398422b8e8e1cac39841ed83e207b4090422182da009411040b7856602da114c26f0fb1089e0c480d70816105439483930e6200043a3421f830605b410f40dd8f6a046c14a809301ba0e5a110c0490f4e0e54398421f861a0ea20f1c18f0eb1049e0f18126818b0c943e740c1818a0302100c2bd0401087613180108423098c3e1420d85be0fca02ec35300b9081e0718432840b0d4c159847282af00840ab807682bf06b40af41578eca055a100c02d0e9a09520ffc3a50306164a0b0c161074905ee10387bf00d205ea0fbc117074107be395877c83d700b421a877c83d30a041ed414f822e1e0a0a5c02500b500160a780050295078635181170bf9073e08b81110be5040e08181ce83b7039c1fd83890f79073e0d087d2839708143e841bd845e04820dcc1b908ca0a9c23341b985520aac245411383120fd2029c11300a5018604b84308047008c03041af892a08dc25e419980de1ca41b9800b0ef9065e16f874e82f3092c1b74175847e1baa0b9c2df0f4105be16f818f02821e720b0c18907d9057e0fb808282ab06b40e2414d861a1f2a0a2c1e1077e05c2095c12b028a12a41b184be828b0d841b684b682570da41b3835b095901ae01b878100d503761d580dc824f067416687688247049c095812308ad049e2238127087d050e3c8875c80c700bc03141418e460bba007c0e70e4e132c007828481d7064417740e183221f6a02ec1110e920a5402e40db822203aa068c2630f25032e39a83e3048e0b0c0c6837881730c9c0f440b380561eca056c1df0939027618c8350813700bc07981df0145018e0ef814c80bb0eac1fe82b0808309941584019820e1de200bc0490ea1004604680b300ba01040168249037602e400880770f520e241c683e907c2094415e809d00c6072c17b4011817202cc02e8019002203840be84e905ea032c1a68016802305f4020802d049201b40dd8049015a03dc17b82bd04a20f9c1c387a70eaa034404d8011028205840b740b98166017406d8019028614940168077071a0e041c483e90e521ea439980b90cd1050e00c805d066a05141668142828b05f427482f5069a005c0a1c6650316195a059c02d003201740a18077071a0f8412882bd07220f4c27485e1028a146c07b82f30a3a0bdc1a281cd039607542908341047a0acc28a87bb016505163d4802d00ee09bc0af8618828717840a180e102fa0bd41a680170c2a062c301409d864201dc1c68381071201b404e40cb8a92062c29c40ad805a0924065401782ea005c10080ad03b1050e27480e1857a03c421b40ad839e07bc0b9405d811a006402080e1015a14ac10d83890e52159402e8568815b0064070804904e202b2070c0410bda147c138804b0c7d027639980490f4e07fc04e814302a9032e21b83ef00ea0e341c08389064201b402483dd0eaa02740a280d102a902b6020866c803302b406580e1003102b607080ad02f200b40ca80e300f60e24394854f00ba15320bcc0cb015a036c070802d0e661d641c4838d0f521ca41f48381017202ee024877d0de902e601687a703fe01243ea87c30f0e096c19780b902ca08ac0f5877d017505ce0f681b8815b032c07081af003300b403b87a9071a09bc1f08251057a02b40bc803501aa1cfc16e8019003602c43a0819702e502b63d4826f005a01dc1c683e104a20af40bc819905ea00d406a873f003202c411380ac835f032c070802d032a038c03d843707120af41f482f703960b6c16986190f86145a065c08d019505560b082b70589032e0708155019601040168077071206542b480e301fa0fec29b40cb808200b439987a90eb20e2439483e9071a0f84128832100920264065877d04d210140ca80fd08561a82070c08d037a05f421281af031606f40ed80db037603d429c80e10d61076e0ea8602837b02340d7818b008200b407a815500ea0e241c687290702154427784f1037906be0be81db039206ba0edc1a7008218bc0ed808d0ab9076e27b84f9005a) (ReplayFast.packedGroup 6 0x10c00f86628087007400a8680803f007400080150cae007400a879707121ca408a401d8002002c00e801f00860e2439480470f0d007e00f83970716010e0e483bc803f1e1c20081170df5007603986ab04a21eb41c48729003a013438c401d80e609443d683890e5203dc36c4001808600dc0008177059a0b7416d833b067202bc00e82bb003d010e021800b01c203ac07781850f5a07ec1c4872901ef053c37a40ef85521d1434640eb844a0c4c37c40e180861b54005802d0db203d40288773008f045c36d4043824e000602180d5000203840da82970086000407080eb031e011c130800a81d706d406a86af022503860218745008e0bb40054047800203ac02180d5001601cc0c480f705521a4c3578160800303ac021800b01c206b40fd87ad07220e241e487290e62011c39f816b0002070c187871a81c31b74075800b0f5a0e440f280e1034e010a075c0eb04521b7a075c043001600b407587190eea1d1435240eb8f5a0e2439481eb009b1e3c0e9870a8087002c00a8663005a005407d8043005a0054028822b0cd9010e33f84df09c20132005c015001609f4331800b00720af413e8043002a089c33684290017002c377404381d61bca005c04302a2002c13e8705002a045c0ed829501ce094c0a386d504aa1b82021c01500861d9c333404382b2053c1cb838b04fa1e5c021838b0f2e09f4117827d079a1aa2021c07901ce03d402186a88017018402c80ef0312045c1e081e50792106c08f8159035a0c34000822702e6002c0cb81fd063e0e240b282b50f3a05c41f582c682b309f4379411f802a199c3b3806081df01640a8827d023e1c1c14a80ef05be066436a83890f3a0f3435a4151802a1d9c338411f802a09f40a8406180c20962070c0e10da9018608f806102b203f40ce821d0d3e045c0e48422833b018408f80fd0339047e039808f023e056400a8657008a199c10e8668823f005433581590092078c08f80150cd9078e0f781e2823f0b2c08f41db8d2a03f4338411f83b6047c0ac801504360dec08b839708460e2c1ef826501fa03d41aa82630ced09960ed876d023d086e0ed811f002a03f4335411f80c2056410d8691022e108c0718195023d0966039808e84370184348815906f60e5c1c583df04e9076e030868f01fa0054333419d84fa1a3a030c15900c20e24394842a80c301840ac415b802a198a0acc54f02b206740ed815a833b056413e854a82b703f42994159802a14920a3c34f04c903ee00a866e81d7005413e866e81bf1c3420c871e81770c5415c80af82b206740ad405d8566017200ac015017602bc02887670a9902be00a80bb01be01143b380af028e1b940c58540815f1d9c057854e81bf02ec07581010865005600a80bb0092033413b804505960a7414d834501be0404075c2c5028e1a4206fc257057a037c16f821b028e0e4437281e501d5037e3738063028e1b3200ac2d5017603c400a87190ace045c211401581e200a404c80510eea09dc0228259002a051c3b986a50ad6043406680df020203ea16ac76701770bd402880bb05a90bd637680bb81760bd436c80bb05ea01440a386da817702ec02880d1028e02342a740bb84360e2439480bb011a153217ac2f504360e3c1d983890e5203c4183811702721e1c38e431383d61bea183c6fb05eb086c1c48729029e100437a42c581e200a41624275869e09d2176c69903b61c32172c263004e104c3a587af07320af40b583cf05ca0b6a173c2b3047e11aa172c2d304210376013826301b904ee066811706f61dfc09d42d5828e1bba130c6b903b61a1a10ac1dd042904ce052843b02661132114c1890dfd04ce063813304171114235812f089d04de09b878681f71a0c07d86ce822b053c200867c809f0c3416f81ad0476061c061875d0f960f1c1e28117022a103439483a705da1f6c06b8731032e0fc415f804f04c2101c16a40e181c21b820e8c3a7001503ee03186e480af03ec02b412d85660c3c0e840b386820a6a03bc3130415018e0c580b307220e341dc8343025a08a4031802b00ed0b4611d817f0381043e08b810f0b1908b60c6822c846f0c3411b42c9835a169204bc65d012e1a22162c10f0ee50ade07982450b450ac62e080f30af90abe07f82a0855b01f417c41d988e208e425e400b8e52002a0cec19d03b10aa63de810f05510646079824482a706440a9406181ce105a02bc06100ad030e18680c281ef06143b140a384d60a6a03bc1df01ee028a026c189009a01da154c72b0f050a9e0d685b0809b0e440268388853f061439b807883a706b437c406b82ee01aa026c3c908361ca4026411b852a046c14f40ef81de0e24271406180c2074c357423785be08da142c249050a053a010c0210a95002e00583f1055a1e0a151c0cd0269097600e825c845b018c04d404d83120c3416f81ad044e000439883f108021e0c0fe830702ca1f24026822d06b10a7e3c18285873e0832050c0a1094509fe195841f0f7909ee08b837b0efe091204fc09f0cdd09d601687ad077a05f407182a305e909c61218121094d07161b281c484db12f411884a684d30d0425e412b897a11c415784b881f304ac07c826906d60d94260426981f204ac25a835d0965097600a825c84cb09e414f400b80de002a106c06f0419097613680c181820a1a12dc25b0c6a))) (q (q (ReplayFast.packedGroup 6 0x8fc342823f0376017c03ec19b0241017e00b821f0cc101460288041011214ba023c0890a4e045c02f401d800200742bb4025800215da00ec047002e02040cd8089004a197c29182df061a00741a98660804b005c0c18024808f199400b8001008e01f42c08575010615e40c38017061a05540e883c481070004022857b022e023427d82e50af901f603e80818116198a03ec017030e045c00f866e808f005c0c68001004a01f42bc808d09f60dec2be80470af610cc071827b0b0501f600b818d004a00fc03e808b0ce101f600b818d004a045c161808b0112149c02fc74b0ce5009608b8001003e160408b801f007e19ec0128051811214b2012c017022e007c2108680803f005c0d6814c802f005c09f801f004a022c044820100a2017c0908243022602e404081ad0106053c020839d0dd60f240bf80e100fa14ba041c081002e04fc012801f0402014408980b9007e022c121812100be0224372817f00fa14a433e867904c6088203ec0f303be114c03e847c8103005c09f8025003e08040288113017200fc04582430242022404087150e321b942b5868304c603b2040c01f022600fc04480810d0a15b438b80dd0e39020608b8017027e009400f820100a2044c05c80890116090c09083410566020c24d872503da115c06c809f088d017e012801f0402022c36a80890aae014408986e10242090c1a080f9010a03fc02f810d01d602041cd83b301260acc0c8848f094e12b418086748127007c04580250402090c3708051068203e4090808501fe017c0448557021a020401f87030ab2011c3844085803e009402883410116080412181210dc2047420e808388de11ac1b0846c80bf0a7414480a50266110c098820a80a30ab41504025804a007c0448550804b1bdc01280510db9009600b816d004a007c01f80510de21cbc131837d0f5e1ca408b80de80a3022c00fc0010b5e007c000808d00a203f43b6805f0b0200042e180f30105017e028876d01fa007c046800100be174c2e685070b820ac413d405f800216b41658001003e02343d5805f0a1e021c3be405f803e023402880fd05961db400087ab002e04fc1a9805f068202e404280010efa011c2d4405f8596000415080e300be1402042c50309f60acc056405f80021df413d80470b7d014600f805f011a047419a809304f2042c02882a106820212049c01f066a023408e805f053a0a6c0718341010602160428001021e104c04382050b8a011c2e640878002172c02385d2810b047400085090a1e043c1024083800214342eb85c304f6177202fc27d04ee0a7419a810a80a300042e1850d0b02163c05585d6803f017c00f800100a216e408b824302421b84159835308d608e42564051803e000402885a68083053c0d6804080a300042d6823b002e05fc00f813f00a1018623180eb08f5017e00085bd003e170c11d801702fe04fc2eb8051822e00040d981a3054e1184120847a803f00042d88001003e051c3b685790b1216dc2dc809301ca00041648086803f06b400081470eda043c0428397075605a42d64017802e007c07786f7003e02242a8801f0116014416780df008e1c4a028c0450de2009c131801f0116066c121811702460484234815d0e4a1152020c30f0081011e1cc83cf00a2098c12f87d505a60a04013839707320f7c1c0875500be031c07b401f8002007c02285c7008e16ec2e7808d0a161754013826306f603740fb83990afe031c1e7806107b5011e00f80010bb6007c023404187360ffc1ce841b06a60acc08b80410ee1011e00085d9061e06b42ea8353056606ba00fc001003e075402382c9036616e416681750486048437082b3091d011e041801f035a07540d98401073a0f2404b8495008e0b3417b82f302fa0d040aa8365092d025e000830f0b65020e00085aa803f020c000850d011a007c00085dd069e090c00085bd047e175c159811705ce03ac153848e810700042d8801f0002012405a81d5059206cc212834102fa020c1ce839907920f3c04b85cb0ba6098c10882fd0921025e04b830f092e071424a40978b6a16e42db835304c6124a00bc001002e167c2ce8097011a13fc2cd837b07320e041e782cb0b32037411987d501f615d204bc001022e16842ca814f072e0e6c1d583b3012e15d43a485850eda0adc2cb4097800216842ca814f07360ffc07e8585016e168a00bc08b002e025c0448542812f022c00b86cd0da21aec0a7839b07fe045404b80b70da5045601f86bf01ba1b1a00bc409002e1b3c36080890a8a1b241bd8399079e0e0406e82330faa197c07dc0c703d103de145816b04de092c16d4017811203dc2a086bd0d7210641cc8381079e1b1413182330faa005c063828107b6196a07bc0f701f60abc07e876d0682196433080bd04860d4c15984ac81f7045407d81130ca1045632c8113820a065207dc14f07360ffc05b86b281ef03dc35a853d02761b0a07bc0f70a7e1adc09d86ca81ef045c06e87870a760e5c1ce83ab07b21d2429882af068a04b42a340ef833e1092075c2350f0a06da070c16d05a1018614087d4809b00042d64047800216ca021c0010b49007e16682f2803b01240d68308800300040304015831206543af80e3068a002e03c872302e50006046800b002a000400e801f02b619bc00a81fb0302195a00fc01d002a) (ReplayFast.packedGroup 6 0x134159806880b70224024401d803a013e01f80ba80670814042401d81160b0c12482df0226013c019805f00d603b413180710e6a032c06283e50daa13b40f2801c8067092416f830d046e00cc3bd826f04c6102c3e0806f099602fa027c24901120b7c07a8067009e08dc038826f0f82030a017c30b05660d4c134400383be03cc017817f02da033400380030292091c004838300b5001e06683b70772091c1c2809b000e052a000c0010f49045e00087b6822b0004269410f80021802086c00109a1042e00081b081f7000431f40f9800218da07bc0010c5103d6000851881df00042f640ed8002178a075c0010bc90386000864081bf000431840dd800217da06cc0010bf1034e00085f2819300042ff40c5800217d2061c0010a2502fe00085fa817b000430a40bb8002185a05cc0010bd102de0008606816b000430140af80021812056c0010bbd02ae00085fc815300042b740a58002179a04fc0010bdd02660008646812f000432740938002187a048c0010c59021e000862a810b000431d4083800218e2040c0010c4501f6000861880f300042f0406f800218f2035c0010c4d01a6000861a80cf000428e4065800218d2030c0010c89017e000862480af000431940558002190a028c0010c95013e0008510809b000431040498002145a023c0010c19010e000861080730004304402b8002193200ac00109a9004e046801300720234009801f002e1d9c00a800100da00ac31d824900320d041a78243024209c4375815f096a03d414f87ad054a0c0a00ac767011a004c00f8017002a0a6c150875f04e6038c0218047047e0acc2534047800209bc32685f10c760b7c0c483cb041e092430882bd00e205dc30082dd09da0a240e5806a8087000412181f10462088c14381bd025606e415981890c9900e6000801f002e02242b9802b847e0d4c159826c802b00041a08345003e005c0158039001605cc078841107a204b400a827d0be100e6000864d06a60acc25e402b80020d1419e80010f5a0e440f283d9019204b43264015800218dc16f818900161d4c07880e701ea00ac2f385f90c56015c30340138002022400f80170ae2004c1a280150c8a0b7c0c4800b0ea603c401685eb04fa18d200ac001069e090c09086e5094203d40c28459090a0a641788767094a12bc12686348027000404485710026191400c80a88027000415080e3053609bc0448571031201e41c881e501ae0af401c86350796182c0bb82dd002a0a240358091018a004a012c00105be05e41b982490c65002e0c4800a803f005c1868089003e0a840208001061e0d3c1a586eb04860cc43248573047603d421c842900da115c22d863b05f60a9421783bc803f000400b830d061e007c02080250c910106000861c804b00040718089061e15cc1de801907220d1414c8341069a0d3c1e483d30dd6090c090815f0432085c0ee820900820bc4012816b00d2070414782ff06020b6425840418426121c18082ab00c1009600082db05ba0cec01281f503e60b5c18d82bb050e0a2c06a80670be202ec0ef8610804b000426c84d700aa1cfc2f881df0c2200dc057816701a5007e00087670c75006617c817d017d005e3098001803200042d680190df6009400f8019002e0b7c186803f00821b94084819b011215042af81830085010601f801f0032005c02080c30e21010600f804f002d009600f8041035a005c00c80250dca0c340a184188083006437d402580321bec0cd801f0032005c10f86ac803f006436d808b0032013200ec34505d21b8200cc01d004a0064000827d0b51006601280190002007c08b82e50ba1007e00b82490032012416f8193004a006400e800101fa045c172858a8033007c00c801d002e09f404580fd0112156c29a855505be09242ab8192803f007413e8019002e000403780fd003e141428684fd04920b7c14a837507fa02dc287401f803a03f4000827d0132005c08e808d024a16d42de8295049208341cf82c90e59006600e827d003a005c000802501fa0064282850d09fa092408d4019800216c400e80d507b6097400c801e804b044c00ec0250116005c02f8051003a0c340d6814f050a0e7420d83f10366011a00ec0250082022437082b300be0d4c08b801d055e0d04102845d03da195406c84ad025e112200ec0250112005c028801d00be0b7c12480710a6a037434b404180be0094084804080bf0144012805f011200742ad80dd0e15017e012801d0112154c09d870080a3019402f8025007e014403e819b0083090c00b8121003e1b8436a8353068e0acc25683410955007e08b8017003e01040ff407d8d86010435a40658116009202fc02501160094028803f004a005c044805f043e01042b1405f804a00fc36b401f817a007a028c0250112009400e803f0e0e158409d87168087005c161829d04de0bac2078788804b00042d88017004a010c1868001059206cc3c7839d08360fc40238285011e00040944047854a1252012c01d0002023401285dd0a1a00042e881170566033406e8137040e1722012c01d011a0004012850f06f60e5c1d587490b220e5c1da8065019a005c0008087008a10cc3e285a302020af411686ea804b045c00b830b06a60acc0ec401d804a0074023808b00f9011e02880170116196401f86710586011a028c051003a)) (q (ReplayFast.packedGroup 5 0x7400380fb01ee012c131875106fe0e141d583d90e9202ac1578345025a00aa00ac019001e00540548093003a010200ac0170052062407883bd071a0d0c1c883c903ca0e2403680590062005404c810d00de007c005817901ae0d1419f82c1057e1bf41278095047e075c170824d014e071c0d48144802b005c07883bd071e0ecc1c4872707220f643a480150192007c016810e802b00a400b8015003e0c4404b4015802e03c41de838f07660e441ec801501c200b402a4015802e03c41de839107b20e3c1d980150052106c012811505be0c1200ac4f3005a0052012c01701e20ef41c6805307121c9c3a4802903120e3c1d98391079200c40128097056608fc09c82e1027a071c08c8163019e0d5c1e1810a804b06241de838f07660e441ec81e5071201cc036824903f2002c01280d7052600b41a28291057a0b0415f804309da0d240bb803702420a7c0d281ab00ee0852014c01701e20ef41c783b307220f640308051003e00b40154019801e00a400b8009000602a407883bd07220e3c1e983b30026006404c8097068a0d3c159823f01be090c09e818508ae086414c80a0805b0acc11f8353027a0dc40638337051a0a3c135828703ea07c40f384ac8053000c054808d00720344024400f801e03e400180a5007602a402480cd005203c40328009066a07540438085005a0acc11e83a28077004c041400f814a0194041801d05be02a40788029001e036404281d7005e13b4043400f801e109a01cc05701c2000c0548335012201bc00c8055047a0acc0ea834106a612b401c81cd03161232016c3bd00f6062c05b4027812202e40eb80548047098c0ab876f0f8500860168020801b027405140098006023a003c003003a0182001c00301250016069806900ba0132001c08b00d6000c00280b48007000c01d804f00b6005c03c80cd021201a43b680d3023a073c0728135037e112a002c05b002e05b4001803b00d606cc03c80cd02120014072876d01a5001621e817b08a1000e00b803d00b601ac01d80bd004e01e405a80cd01e605b40bf81df000e000c0028149049a002400680228077013c00b803b020601c4069823b00d20474088806680e3040c05e406b884a013e044804e80cf090c026830f08d9013e00b803d0092013c131807c809f068405e823b0486013418784a0807b102405d401d81160b7c01f801d01fe041401e8081018a03b4124807100d500f60278249003a041408480ff05be00f406e80eb00e21b9201ec05b003a03fc069823b020a01e41518068803b022c00b801d016a00f40cd80bd01e603a403c826701a500f601e807f033602f411d87b908ae) (q (ReplayFast.packedGroup 4 0xd141c8838903ca0fa400581070001002e16f82ef0f320af4042802300a90026171800504f200d406a828307b60ce40048177032a097408382030161002601a873f085a006c083800d0181001e0018073000a09f400380650132004c047800b00dd001e00280fd000609f4003808d002e004c04b808304fe0322003c00504fa03f4003825b0092000c08881e1017e087400440078126012400280fd023a09e4001827d000e02cc0048039043a00ca003c003000a03f413e80f901561ef4073838f0766001c08386e7048a00aa003c1950009000e00280fd04f202a4001811d000e01840558111012602cc102802a800f02a400e8092800b003c0498007008a00fc13b80a904ae0af43eb829b068a0014056816f01dd001613b829b068a1f5c12b82bd007e02a40228049019a0014008806302de1b9a008c047015e0b7c08b814102a5001621981010009003e3b38006801708740244007800e002c0078011001203ba008c00f04b202a400e809e801f004c04f400b811a012400780070172098c008808b0151001e003808d0126003c00c80070092022c054821d00de002c024821d07aa02fa005c00f011602a410e80fb004e015401784ec800f006400780150092024c00380a901e2034403780fb00be062400580db068a02fc2768026800f) (ReplayFast.packedGroup 0 0x1800504fa001c004804901260084001800504fa0654071875f00ea)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12440 : (runProg 5 (evenMask 217) (s12440,get4 s12440 0) p12440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h80 h85 h104 h108 h110 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u110 (R u104 (R u101 Z1933 101) 104) 110)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u108 (R u104 Z2472 104) 108) 110)
  have u57 := Z2912
  have u121 := Z2913
  have u103 := (R (R (R u104 (R (R Z2058 u100 100) u102 102) 104) u112 112) u120 120)
  have u72 := (R (R (R u104 (R (R Z2063 u100 100) u102 102) 104) u112 112) u120 120)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have good : Claims4 f s12440 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u91 Z1421 91),Z3756,(R (R Z7067 u71 71) u128 128)⟩,⟨(R (R Z322 u8 8) u39 39),Z2170,(R Z5447 u112 112),(R (R Z7263 u99 99) u119 119)⟩,⟨(R u110 Z707 110),Z2815,(R (R Z6718 u21 21) u85 85),(R (R (R (R Z7632 u21 21) u85 85) u119 119) u128 128)⟩,⟨Z1107,Z3353,(R Z6915 u119 119),Z1107⟩⟩,⟨⟨(R u1 Z36 1),Z1539,Z3840,(R (R (R (R Z7106 u21 21) u71 71) u85 85) u128 128)⟩,⟨Z475,(R (R u110 (R (R Z2379 u102 102) u109 109) 110) u112 112),(R (R Z5713 u100 100) u120 120),(R Z7367 u99 99)⟩,⟨(R (R (R Z775 u71 71) u80 80) u111 111),(R u57 Z2954 57),(R (R Z6747 u71 71) u128 128),(R (R (R Z775 u71 71) u80 80) u111 111)⟩,⟨Z1141,Z3413,(R Z6957 u119 119),Z1141⟩⟩,⟨⟨(R u65 Z69 65),(R Z1653 u80 80),(R Z4914 u112 112),(R (R (R Z7143 u71 71) u99 99) u119 119)⟩,⟨(R u91 Z554 91),Z2558,(R Z5870 u120 120),(R Z7529 u119 119)⟩,⟨Z884,(R u121 Z3132 121),(R Z6801 u111 111),Z884⟩,⟨(R Z1222 u8 8),Z3528,(R Z6983 u99 99),(R Z1222 u8 8)⟩⟩,⟨⟨Z165,(R Z1788 u39 39),Z5208,(R Z7214 u128 128)⟩,⟨(R (R Z669 u69 69) u109 109),(R u37 Z2714 37),(R Z6199 u99 99),(R (R (R Z7577 u21 21) u85 85) u128 128)⟩,⟨(R u27 Z938 27),Z3272,(R Z6846 u119 119),(R u27 Z938 27)⟩,⟨Z1329,Z3635,(R (R (R Z7040 u21 21) u71 71) u85 85),Z1329⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),Z1447,Z3789,(R (R Z7086 u71 71) u99 99)⟩,⟨(R u104 (R u72 Z392 72) 104),(R u108 Z2265 108),(R (R Z5469 u100 100) u120 120),Z7317⟩,⟨(R u110 Z717 110),(R Z2830 u39 39),(R Z6726 u111 111),(R (R Z7655 u99 99) u111 111)⟩,⟨Z1111,Z3372,Z6920,Z1111⟩⟩,⟨⟨(R u1 Z40 1),(R u27 Z1558 27),Z3866,(R Z7115 u71 71)⟩,⟨Z485,Z2389,(R Z5735 u112 112),(R (R Z7491 u21 21) u85 85)⟩,⟨(R u16 Z783 16),(R u121 Z2982 121),(R Z6759 u111 111),(R u16 Z783 16)⟩,⟨Z1155,Z3441,(R (R Z6961 u21 21) u85 85),Z1155⟩⟩,⟨⟨(R u1 Z89 1),(R u37 (R u1 Z1666 1) 37),(R Z5041 u112 112),(R (R (R Z7166 u71 71) u111 111) u128 128)⟩,⟨(R u16 Z566 16),(R u116 Z2571 116),(R Z6115 u71 71),(R (R Z7537 u99 99) u119 119)⟩,⟨Z904,(R Z3181 u46 46),(R (R Z6807 u21 21) u85 85),Z904⟩,⟨(R u72 Z1230 72),Z3550,(R Z6999 u119 119),(R u72 Z1230 72)⟩⟩,⟨⟨(R u72 Z184 72),(R u57 Z2067 57),(R Z5258 u100 100),(R (R (R Z7218 u21 21) u85 85) u99 99)⟩,⟨(R u16 Z674 16),(R Z2774 u38 38),(R (R Z6401 u21 21) u85 85),(R (R (R Z7586 u21 21) u85 85) u119 119)⟩,⟨(R u91 Z982 91),Z3282,(R Z6875 u111 111),(R u91 Z982 91)⟩,⟨Z1358,Z3642,(R (R Z7044 u71 71) u99 99),Z1358⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R Z1495 u85 85),Z3814,(R (R Z7094 u71 71) u128 128)⟩,⟨(R u1 Z408 1),(R u37 Z2287 37),(R (R Z5547 u100 100) u120 120),(R (R (R Z7327 u21 21) u85 85) u111 111)⟩,⟨(R u16 Z728 16),Z2874,(R Z6731 u71 71),(R (R Z7736 u99 99) u111 111)⟩,⟨Z1115,Z3378,(R Z6931 u128 128),Z1115⟩⟩,⟨⟨(R u1 Z44 1),(R u91 Z1586 91),Z3881,(R (R Z7126 u71 71) u119 119)⟩,⟨Z509,(R Z2406 u39 39),Z5746,(R (R (R Z7499 u21 21) u85 85) u119 119)⟩,⟨(R u16 Z790 16),(R u121 (R u91 Z3038 91) 121),Z6765,(R u16 Z790 16)⟩,⟨(R Z1174 u21 21),Z3470,(R (R (R Z6969 u21 21) u85 85) u119 119),(R Z1174 u21 21)⟩⟩,⟨⟨(R u1 Z101 1),(R Z1735 u38 38),Z5074,Z7174⟩,⟨Z579,Z2586,(R (R Z6151 u71 71) u111 111),(R Z7564 u119 119)⟩,⟨Z914,(R Z3206 u128 128),(R (R Z6815 u21 21) u85 85),Z914⟩,⟨(R u57 (R u27 Z1258 27) 57),Z3577,(R (R Z7007 u99 99) u119 119),(R u57 (R u27 Z1258 27) 57)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z2140 u44 44) u46 46),(R (R Z5294 u112 112) u120 120),Z7228⟩,⟨(R u16 Z682 16),Z2797,(R (R Z6439 u21 21) u85 85),(R (R Z7594 u21 21) u85 85)⟩,⟨(R Z1013 u52 52),Z3289,(R (R Z6896 u71 71) u111 111),(R Z1013 u52 52)⟩,⟨(R u91 Z1381 91),Z3666,(R (R Z7052 u71 71) u128 128),(R u91 Z1381 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1526,Z3823,(R (R (R (R Z7098 u21 21) u71 71) u85 85) u99 99)⟩,⟨Z459,(R u110 Z2374 110),(R Z5598 u100 100),Z7340⟩,⟨(R u16 Z734 16),(R u121 Z2940 121),(R Z6736 u71 71),(R (R (R Z7789 u99 99) u111 111) u119 119)⟩,⟨Z1136,Z3385,Z6949,Z1136⟩⟩,⟨⟨(R u65 Z65 65),(R u91 Z1598 91),Z4147,(R (R Z7135 u71 71) u119 119)⟩,⟨(R u27 Z522 27),(R u121 Z2516 121),(R (R Z5819 u112 112) u120 120),(R Z7507 u111 111)⟩,⟨(R u16 (R Z801 u8 8) 16),(R u116 (R u108 Z3092 108) 116),(R (R Z6793 u21 21) u85 85),(R u16 (R Z801 u8 8) 16)⟩,⟨(R (R (R Z1200 u71 71) u85 85) u119 119),Z3495,(R Z6977 u111 111),(R (R (R Z1200 u71 71) u85 85) u119 119)⟩⟩,⟨⟨Z141,(R (R (R Z1760 u97 97) u100 100) u102 102),(R Z5144 u120 120),Z7203⟩,⟨(R Z612 u80 80),(R u116 Z2682 116),(R (R Z6168 u71 71) u128 128),(R (R (R Z7569 u21 21) u85 85) u99 99)⟩,⟨Z932,(R (R (R Z3262 u111 111) u119 119) u128 128),(R Z6824 u111 111),Z932⟩,⟨(R u121 (R u91 Z1284 91) 121),Z3603,(R Z7034 u119 119),(R u121 (R u91 Z1284 91) 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R u110 (R u108 Z2156 108) 110),(R Z5402 u112 112),(R Z7252 u111 111)⟩,⟨Z702,(R (R (R Z2803 u102 102) u117 117) u120 120),Z6523,(R (R (R (R Z7603 u21 21) u85 85) u99 99) u119 119)⟩,⟨(R u116 Z1034 116),Z3327,Z6905,(R u116 Z1034 116)⟩,⟨(R u91 Z1393 91),Z3722,(R Z7058 u71 71),(R u91 Z1393 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u91 Z1422 91),Z3763,(R (R (R Z7082 u21 21) u71 71) u85 85)⟩,⟨(R (R Z323 u8 8) u39 39),Z2188,(R Z5457 u112 112),(R (R Z7285 u111 111) u119 119)⟩,⟨Z714,Z2821,Z6720,(R Z7647 u111 111)⟩,⟨Z1108,Z3355,(R Z6916 u128 128),Z1108⟩⟩,⟨⟨(R u1 Z37 1),Z1540,Z3841,(R Z7108 u71 71)⟩,⟨Z480,(R u110 (R (R Z2380 u102 102) u109 109) 110),(R Z5718 u112 112),(R Z7389 u111 111)⟩,⟨(R u16 Z778 16),(R u57 Z2955 57),Z6750,(R u16 Z778 16)⟩,⟨(R Z1142 u85 85),Z3415,(R Z6958 u128 128),(R Z1142 u85 85)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1656 u80 80) u128 128),Z4926,(R (R (R Z7144 u71 71) u99 99) u128 128)⟩,⟨(R u91 Z555 91),Z2560,(R (R Z5978 u21 21) u85 85),(R Z7530 u128 128)⟩,⟨Z887,(R u121 Z3138 121),Z6803,Z887⟩,⟨(R Z1224 u8 8),Z3539,(R Z6990 u119 119),(R Z1224 u8 8)⟩⟩,⟨⟨(R Z166 u8 8),Z1822,Z5211,(R (R Z7215 u21 21) u85 85)⟩,⟨Z671,Z2753,(R (R Z6241 u21 21) u85 85),(R (R Z7578 u21 21) u85 85)⟩,⟨(R u27 Z941 27),Z3273,(R Z6847 u128 128),(R u27 Z941 27)⟩,⟨Z1350,Z3637,(R Z7041 u71 71),Z1350⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R Z1473 u21 21),Z3810,(R (R Z7090 u71 71) u111 111)⟩,⟨(R u104 (R u72 Z395 72) 104),(R (R u108 (R Z2271 u100 100) 108) u112 112),Z5487,(R (R Z7320 u21 21) u85 85)⟩,⟨(R Z718 u80 80),Z2861,Z6728,(R (R Z7658 u99 99) u119 119)⟩,⟨Z1112,Z3373,(R Z6923 u99 99),Z1112⟩⟩,⟨⟨(R u1 Z41 1),(R u27 Z1570 27),Z3868,(R Z7118 u71 71)⟩,⟨Z506,Z2392,(R Z5736 u112 112),(R (R (R Z7492 u21 21) u85 85) u99 99)⟩,⟨(R u16 Z784 16),(R u57 (R u27 Z3012 27) 57),Z6761,(R u16 Z784 16)⟩,⟨Z1157,Z3443,(R (R (R Z6962 u21 21) u85 85) u99 99),Z1157⟩⟩,⟨⟨(R u1 Z92 1),(R u37 (R u1 Z1672 1) 37),Z5058,(R (R Z7170 u71 71) u119 119)⟩,⟨(R u16 Z570 16),(R u116 Z2579 116),(R (R (R Z6117 u21 21) u71 71) u85 85),(R (R Z7538 u99 99) u128 128)⟩,⟨Z905,(R u110 Z3192 110),(R (R Z6808 u21 21) u85 85),Z905⟩,⟨(R u72 Z1239 72),Z3568,(R Z7000 u128 128),(R u72 Z1239 72)⟩⟩,⟨⟨(R Z191 u100 100),(R u121 Z2093 121),(R Z5261 u112 112),(R (R (R Z7222 u21 21) u85 85) u111 111)⟩,⟨Z676,(R Z2776 u38 38),(R (R Z6405 u21 21) u85 85),(R (R (R Z7587 u21 21) u85 85) u128 128)⟩,⟨Z989,Z3283,(R (R Z6876 u111 111) u119 119),Z989⟩,⟨(R u27 Z1377 27),Z3645,(R (R Z7048 u71 71) u111 111),(R u27 Z1377 27)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1501,Z3816,(R (R (R Z7095 u21 21) u71 71) u85 85)⟩,⟨(R u1 Z411 1),(R u37 Z2290 37),(R Z5550 u100 100),(R (R Z7329 u21 21) u85 85)⟩,⟨(R u16 Z731 16),(R u57 Z2929 57),(R Z6732 u71 71),(R Z7760 u111 111)⟩,⟨(R Z1117 u21 21),Z3380,(R (R Z6946 u21 21) u85 85),(R Z1117 u21 21)⟩⟩,⟨⟨(R u1 Z45 1),(R u91 Z1591 91),Z3883,(R (R Z7128 u71 71) u99 99)⟩,⟨Z510,(R u16 Z2445 16),(R Z5747 u120 120),(R (R (R Z7500 u21 21) u85 85) u128 128)⟩,⟨(R u16 Z796 16),(R u121 (R u91 Z3040 91) 121),(R (R Z6766 u21 21) u85 85),(R u16 Z796 16)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u119 119),Z3472,(R (R (R Z6970 u21 21) u85 85) u128 128),(R (R (R Z1197 u71 71) u85 85) u119 119)⟩⟩,⟨⟨(R u1 Z103 1),Z1736,Z5116,(R (R Z7175 u21 21) u85 85)⟩,⟨(R u108 Z600 108),Z2594,(R (R Z6163 u71 71) u119 119),(R Z7565 u128 128)⟩,⟨Z924,Z3219,(R (R (R Z6816 u21 21) u85 85) u119 119),Z924⟩,⟨(R u57 (R u27 Z1267 27) 57),Z3578,(R (R Z7008 u99 99) u128 128),(R u57 (R u27 Z1267 27) 57)⟩⟩,⟨⟨Z247,(R u110 (R u108 Z2144 108) 110),(R Z5297 u112 112),(R Z7229 u99 99)⟩,⟨(R u16 Z683 16),(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R (R Z6441 u21 21) u85 85) u119 119),(R (R (R Z7595 u21 21) u85 85) u119 119)⟩,⟨Z1027,Z3317,(R (R Z6900 u71 71) u128 128),Z1027⟩,⟨(R u91 Z1387 91),Z3670,(R (R (R Z7055 u21 21) u71 71) u85 85),(R u91 Z1387 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1531,Z3824,(R (R (R (R Z7102 u21 21) u71 71) u85 85) u111 111)⟩,⟨Z460,(R (R u110 (R (R Z2376 u102 102) u109 109) 110) u112 112),(R Z5601 u112 112),Z7343⟩,⟨Z739,(R u121 Z2942 121),(R Z6737 u71 71),(R (R Z7795 u99 99) u128 128)⟩,⟨Z1138,Z3386,(R Z6950 u99 99),Z1138⟩⟩,⟨⟨(R u65 Z66 65),(R u16 Z1620 16),Z4904,(R (R Z7136 u71 71) u128 128)⟩,⟨(R u27 Z531 27),(R u121 Z2529 121),(R (R Z5847 u112 112) u120 120),Z7509⟩,⟨(R u16 (R Z802 u8 8) 16),(R u116 (R u108 Z3098 108) 116),Z6794,(R u16 (R Z802 u8 8) 16)⟩,⟨Z1201,Z3508,Z6979,Z1201⟩⟩,⟨⟨(R Z162 u8 8),(R (R (R Z1761 u97 97) u100 100) u102 102),Z5147,(R Z7210 u111 111)⟩,⟨Z639,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R Z6181 u21 21) u85 85),(R (R (R Z7573 u21 21) u85 85) u111 111)⟩,⟨Z933,Z3269,(R Z6827 u119 119),Z933⟩,⟨(R u121 (R u91 Z1293 91) 121),Z3613,(R Z7035 u128 128),(R u121 (R u91 Z1293 91) 121)⟩⟩,⟨⟨(R Z272 u38 38),(R u108 Z2158 108),Z5420,(R Z7255 u119 119)⟩,⟨Z703,Z2808,Z6714,(R (R (R (R Z7625 u21 21) u85 85) u111 111) u119 119)⟩,⟨Z1036,Z3341,Z6907,Z1036⟩,⟨(R u27 Z1396 27),Z3739,(R (R Z7059 u71 71) u99 99),(R u27 Z1396 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u91 Z1424 91),Z3776,(R Z7084 u71 71)⟩,⟨(R (R Z324 u8 8) u39 39),(R Z2193 u44 44),(R Z5460 u120 120),(R (R Z7292 u119 119) u128 128)⟩,⟨(R u110 Z715 110),(R Z2827 u39 39),Z6721,Z7649⟩,⟨Z1109,Z3357,Z6918,Z1109⟩⟩,⟨⟨(R u1 Z38 1),Z1543,Z3854,(R (R Z7109 u71 71) u99 99)⟩,⟨Z482,Z2385,(R Z5721 u120 120),(R (R Z7390 u111 111) u119 119)⟩,⟨(R u16 Z780 16),(R u121 Z2976 121),(R (R Z6751 u21 21) u85 85),(R u16 Z780 16)⟩,⟨(R Z1145 u85 85),Z3417,(R (R Z6959 u21 21) u85 85),(R Z1145 u85 85)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1657 u80 80) u128 128),(R Z4930 u112 112),(R (R Z7164 u71 71) u111 111)⟩,⟨(R u91 Z558 91),(R Z2563 u52 52),(R (R Z5980 u21 21) u85 85),(R (R Z7534 u99 99) u111 111)⟩,⟨Z896,Z3158,(R Z6804 u119 119),Z896⟩,⟨(R Z1225 u8 8),Z3545,(R Z6996 u111 111),(R Z1225 u8 8)⟩⟩,⟨⟨(R Z167 u8 8),(R u37 Z1885 37),Z5214,(R (R Z7216 u21 21) u85 85)⟩,⟨(R u16 Z672 16),Z2766,(R (R Z6349 u21 21) u85 85),(R (R (R Z7583 u21 21) u85 85) u111 111)⟩,⟨(R u27 Z945 27),Z3274,(R Z6853 u99 99),(R u27 Z945 27)⟩,⟨Z1355,Z3639,(R Z7042 u71 71),Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1483,Z3811,(R Z7092 u71 71)⟩,⟨(R u104 (R u72 Z398 72) 104),(R (R u108 (R Z2274 u100 100) 108) u112 112),(R Z5493 u112 112),(R (R Z7321 u21 21) u85 85)⟩,⟨Z724,Z2863,(R Z6729 u119 119),(R Z7679 u111 111)⟩,⟨Z1113,Z3375,(R Z6927 u111 111),Z1113⟩⟩,⟨⟨(R u1 Z42 1),(R u27 Z1572 27),Z3873,(R (R Z7119 u71 71) u99 99)⟩,⟨Z507,Z2398,(R Z5737 u112 112),(R (R (R Z7496 u21 21) u85 85) u111 111)⟩,⟨(R u16 Z787 16),(R u57 (R u27 Z3014 27) 57),(R Z6762 u119 119),(R u16 Z787 16)⟩,⟨Z1158,Z3446,(R (R (R Z6966 u21 21) u85 85) u111 111),Z1158⟩⟩,⟨⟨(R u1 Z99 1),Z1726,Z5062,(R (R Z7171 u71 71) u128 128)⟩,⟨(R u16 Z576 16),(R u116 Z2580 116),(R (R (R Z6118 u21 21) u71 71) u85 85),(R Z7558 u111 111)⟩,⟨Z908,(R u110 Z3201 110),(R (R (R Z6809 u21 21) u85 85) u99 99),Z908⟩,⟨(R u72 Z1241 72),Z3572,(R (R Z7004 u99 99) u111 111),(R u72 Z1241 72)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R u121 Z2106 121),(R Z5264 u120 120),(R (R Z7224 u21 21) u85 85)⟩,⟨Z677,(R Z2777 u38 38),(R (R (R Z6413 u21 21) u85 85) u99 99),(R (R (R Z7588 u21 21) u85 85) u99 99)⟩,⟨Z1001,Z3284,(R (R Z6883 u119 119) u128 128),Z1001⟩,⟨(R u91 Z1379 91),Z3661,(R Z7050 u71 71),(R u91 Z1379 91)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1521,Z3817,(R (R (R Z7096 u21 21) u71 71) u85 85)⟩,⟨(R u1 Z415 1),(R u37 Z2291 37),(R (R Z5568 u112 112) u120 120),Z7333⟩,⟨(R u16 Z732 16),(R u121 Z2932 121),(R Z6734 u71 71),(R (R Z7761 u111 111) u119 119)⟩,⟨Z1132,Z3382,Z6947,Z1132⟩⟩,⟨⟨(R u65 Z63 65),(R u91 Z1596 91),Z3890,(R (R Z7132 u71 71) u111 111)⟩,⟨Z511,(R u57 Z2490 57),(R Z5749 u120 120),Z7502⟩,⟨(R u16 (R Z798 u8 8) 16),(R u121 (R u91 Z3041 91) 121),Z6767,(R u16 (R Z798 u8 8) 16)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u119 119),Z3489,Z6972,(R (R (R Z1198 u71 71) u85 85) u119 119)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1737 u38 38),(R Z5138 u100 100),Z7177⟩,⟨(R u108 Z606 108),(R Z2618 u52 52),(R (R Z6165 u71 71) u128 128),(R (R Z7567 u21 21) u85 85)⟩,⟨Z930,Z3234,Z6819,Z930⟩,⟨(R u57 (R u27 Z1269 27) 57),Z3596,(R Z7028 u111 111),(R u57 (R u27 Z1269 27) 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R u110 Z2150 110),(R Z5366 u112 112),(R Z7236 u119 119)⟩,⟨(R u16 Z685 16),(R (R Z2801 u117 117) u120 120),(R (R (R Z6447 u21 21) u85 85) u128 128),(R (R (R (R Z7600 u21 21) u85 85) u99 99) u111 111)⟩,⟨(R u116 Z1028 116),Z3321,Z6903,(R u116 Z1028 116)⟩,⟨(R u91 Z1388 91),Z3708,(R Z7056 u71 71),(R u91 Z1388 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1533,Z3830,(R (R (R Z7104 u21 21) u71 71) u85 85)⟩,⟨Z463,(R (R u110 (R (R Z2377 u102 102) u109 109) 110) u112 112),(R Z5637 u112 112),(R Z7357 u111 111)⟩,⟨(R (R (R Z772 u71 71) u80 80) u111 111),(R u121 Z2945 121),(R (R Z6743 u71 71) u111 111),(R (R (R Z7796 u99 99) u119 119) u128 128)⟩,⟨Z1139,Z3388,(R Z6954 u111 111),Z1139⟩⟩,⟨⟨(R u65 Z67 65),(R u16 Z1622 16),Z4907,(R (R (R Z7140 u71 71) u99 99) u111 111)⟩,⟨Z534,Z2541,(R (R Z5849 u112 112) u120 120),(R Z7526 u111 111)⟩,⟨(R u16 (R Z803 u8 8) 16),(R u57 Z3106 57),Z6796,(R u16 (R Z803 u8 8) 16)⟩,⟨Z1202,Z3509,(R Z6980 u119 119),Z1202⟩⟩,⟨⟨(R Z163 u8 8),(R (R Z1762 u97 97) u100 100),(R Z5177 u112 112),Z7212⟩,⟨Z640,(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R Z6183 u21 21) u85 85),(R (R Z7575 u21 21) u85 85)⟩,⟨Z934,Z3270,Z6836,Z934⟩,⟨Z1307,Z3620,(R (R Z7036 u119 119) u128 128),Z1307⟩⟩,⟨⟨(R u72 Z287 72),(R u110 Z2161 110),Z5432,(R (R Z7260 u99 99) u111 111)⟩,⟨(R u110 Z704 110),Z2811,Z6715,(R (R (R (R Z7626 u21 21) u85 85) u111 111) u128 128)⟩,⟨Z1095,Z3351,(R Z6908 u99 99),Z1095⟩,⟨(R u27 Z1399 27),Z3752,(R Z7065 u71 71),(R u27 Z1399 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u91 Z1428 91),Z3787,(R Z7085 u71 71)⟩,⟨(R Z326 u39 39),(R (R Z2222 u99 99) u111 111),Z5463,Z7308⟩,⟨(R u110 Z716 110),(R Z2829 u39 39),(R Z6722 u99 99),(R Z7650 u119 119)⟩,⟨Z1110,Z3359,(R (R Z6919 u21 21) u85 85),Z1110⟩⟩,⟨⟨(R u1 Z39 1),Z1545,Z3861,(R (R Z7113 u71 71) u111 111)⟩,⟨Z484,Z2388,(R (R Z5734 u112 112) u120 120),(R (R Z7489 u21 21) u85 85)⟩,⟨(R u16 Z781 16),(R u121 Z2979 121),Z6752,(R u16 Z781 16)⟩,⟨Z1148,Z3425,(R (R Z6960 u21 21) u85 85),Z1148⟩⟩,⟨⟨Z88,(R (R Z1658 u80 80) u128 128),(R Z5005 u112 112),(R (R (R Z7165 u71 71) u111 111) u119 119)⟩,⟨Z565,(R Z2565 u52 52),(R Z6113 u71 71),(R Z7536 u99 99)⟩,⟨Z898,Z3173,(R Z6805 u128 128),Z898⟩,⟨(R Z1227 u8 8),Z3546,Z6998,(R Z1227 u8 8)⟩⟩,⟨⟨(R u72 Z178 72),(R (R (R u37 Z1888 37) u38 38) u39 39),Z5221,(R (R Z7217 u21 21) u85 85)⟩,⟨(R u16 Z673 16),Z2771,(R (R Z6351 u21 21) u85 85),(R (R Z7585 u21 21) u85 85)⟩,⟨(R u91 Z977 91),Z3281,(R (R Z6854 u99 99) u119 119),(R u91 Z977 91)⟩,⟨Z1356,Z3641,(R Z7043 u71 71),Z1356⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R Z1494 u85 85),Z3813,(R (R Z7093 u71 71) u119 119)⟩,⟨(R (R u72 (R Z400 u71 71) 72) u80 80),(R (R u108 (R Z2275 u100 100) 108) u112 112),(R Z5535 u112 112),(R (R Z7322 u21 21) u85 85)⟩,⟨(R u16 Z726 16),Z2868,(R Z6730 u128 128),(R (R Z7703 u99 99) u119 119)⟩,⟨Z1114,Z3376,(R Z6930 u119 119),Z1114⟩⟩,⟨⟨(R u1 Z43 1),(R u91 Z1585 91),Z3875,(R Z7125 u71 71)⟩,⟨Z508,Z2401,(R Z5739 u120 120),(R (R Z7498 u21 21) u85 85)⟩,⟨(R u16 Z789 16),(R u57 (R u27 Z3015 27) 57),(R Z6763 u128 128),(R u16 Z789 16)⟩,⟨Z1167,Z3469,(R (R Z6968 u21 21) u85 85),Z1167⟩⟩,⟨⟨(R u1 Z100 1),(R Z1734 u38 38),(R Z5066 u112 112),(R (R (R Z7172 u71 71) u119 119) u128 128)⟩,⟨(R u16 Z577 16),(R u116 Z2583 116),(R (R (R Z6120 u21 21) u71 71) u85 85),(R (R Z7559 u111 111) u119 119)⟩,⟨Z909,(R u110 Z3204 110),(R (R (R Z6813 u21 21) u85 85) u111 111),Z909⟩,⟨(R Z1249 u120 120),Z3575,(R Z7006 u99 99),(R Z1249 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z2117,Z5267,(R (R (R Z7225 u21 21) u85 85) u119 119)⟩,⟨Z679,(R Z2778 u38 38),(R (R Z6437 u21 21) u85 85),(R (R (R Z7592 u21 21) u85 85) u111 111)⟩,⟨(R Z1011 u52 52),Z3288,(R (R (R Z6888 u21 21) u71 71) u85 85),(R Z1011 u52 52)⟩,⟨(R u91 Z1380 91),Z3663,(R (R Z7051 u71 71) u119 119),(R u91 Z1380 91)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1524,Z3818,(R (R (R Z7097 u21 21) u71 71) u85 85)⟩,⟨(R u65 Z437 65),(R Z2299 u46 46),(R Z5583 u120 120),(R Z7334 u99 99)⟩,⟨(R u16 Z733 16),(R u121 Z2933 121),(R (R (R Z6735 u21 21) u71 71) u85 85),(R (R Z7768 u119 119) u128 128)⟩,⟨Z1134,Z3384,Z6948,Z1134⟩⟩,⟨⟨(R u65 Z64 65),(R u91 Z1597 91),Z3891,(R Z7134 u71 71)⟩,⟨(R u27 Z518 27),(R u57 Z2497 57),Z5751,(R Z7503 u99 99)⟩,⟨(R u16 (R Z799 u8 8) 16),Z3052,Z6776,(R u16 (R Z799 u8 8) 16)⟩,⟨(R (R Z1199 u71 71) u119 119),Z3493,(R Z6973 u99 99),(R (R Z1199 u71 71) u119 119)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1759 u97 97) u100 100) u102 102),(R Z5141 u112 112),(R (R Z7202 u21 21) u85 85)⟩,⟨(R u108 Z611 108),(R (R Z2646 u99 99) u119 119),(R (R Z6166 u71 71) u128 128),(R (R Z7568 u21 21) u85 85)⟩,⟨Z931,(R (R (R Z3258 u111 111) u119 119) u128 128),(R Z6820 u99 99),Z931⟩,⟨(R u57 (R u27 Z1270 27) 57),Z3602,(R (R Z7029 u111 111) u119 119),(R u57 (R u27 Z1270 27) 57)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R u110 (R u108 Z2154 108) 110),(R (R Z5399 u112 112) u120 120),(R Z7239 u99 99)⟩,⟨Z688,(R (R (R Z2802 u102 102) u117 117) u120 120),Z6521,(R (R (R Z7602 u21 21) u85 85) u99 99)⟩,⟨(R u116 Z1031 116),Z3322,(R (R Z6904 u21 21) u85 85),(R u116 Z1031 116)⟩,⟨(R u91 Z1390 91),Z3718,(R Z7057 u71 71),(R u91 Z1390 91)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z1538,Z3833,(R (R (R (R Z7105 u21 21) u71 71) u85 85) u119 119)⟩,⟨Z471,(R (R u110 (R Z2378 u109 109) 110) u112 112),(R (R Z5710 u100 100) u112 112),(R (R Z7365 u99 99) u111 111)⟩,⟨(R (R (R Z774 u71 71) u80 80) u111 111),(R u57 Z2951 57),(R Z6745 u71 71),(R (R Z7846 u111 111) u119 119)⟩,⟨Z1140,Z3390,Z6956,Z1140⟩⟩,⟨⟨(R u65 Z68 65),(R u16 Z1626 16),Z4910,(R (R Z7142 u71 71) u99 99)⟩,⟨(R u91 Z544 91),Z2547,(R Z5851 u112 112),Z7528⟩,⟨Z883,(R u57 Z3111 57),(R Z6797 u99 99),Z883⟩,⟨Z1203,Z3512,Z6982,Z1203⟩⟩,⟨⟨(R Z164 u8 8),(R Z1787 u39 39),(R Z5188 u120 120),(R Z7213 u119 119)⟩,⟨(R (R Z666 u69 69) u109 109),(R u37 Z2703 37),(R Z6197 u99 99),(R (R (R Z7576 u21 21) u85 85) u119 119)⟩,⟨Z935,Z3271,(R Z6843 u111 111),Z935⟩,⟨Z1324,Z3633,(R Z7039 u71 71),Z1324⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R u110 Z2162 110),(R Z5436 u112 112),(R Z7262 u99 99)⟩,⟨(R u110 Z706 110),Z2813,Z6717,(R (R (R Z7630 u21 21) u85 85) u119 119)⟩,⟨Z1106,Z3352,Z6914,Z1106⟩,⟨(R u27 Z1402 27),Z3754,(R (R Z7066 u71 71) u119 119),(R u27 Z1402 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12440 ok12440)
