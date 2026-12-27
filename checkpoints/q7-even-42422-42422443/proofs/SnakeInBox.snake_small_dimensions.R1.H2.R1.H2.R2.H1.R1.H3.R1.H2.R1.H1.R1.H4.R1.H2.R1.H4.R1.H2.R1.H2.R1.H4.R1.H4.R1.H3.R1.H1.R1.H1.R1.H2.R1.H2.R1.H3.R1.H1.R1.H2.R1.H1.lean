import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s41409 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889590881) (lf 96766955749396) (lf 57349)) (node (lf 35736342749213) (lf 1144006673658003496) (lf 35736342749213) (lf 35736342749213)) (node (lf 139101174472861) (lf 1026906484464451612) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202699612375) (lf 16577822828) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 40134926082057) (lf 3359031) (lf 103364830920736) (lf 40134926082057)) (node (lf 11745419399) (lf 1144030866671910996) (lf 11745419399) (lf 11745419399)) (node (lf 1630279) (lf 1144052852273938544) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 8781442887394336833544) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117110136316053) (lf 3195245) (lf 8191237171017337569328) (lf 117110136316053)) (node (lf 61026049777679) (lf 139648446742556) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465223) (lf 806229005224329230) (lf 5436465223) (lf 5436465223)) (node (lf 9372022478413690945710) (lf 8707583855704349605900) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 8043618171440365453450) (lf 16644137080) (lf 130855843250256) (lf 8043618171440365453450)) (node (lf 1515687) (lf 139652339056726) (lf 1515687) (lf 1515687)) (node (lf 14430134471) (lf 891811143516471332) (lf 14430134471) (lf 14430134471)) (node (lf 2039929) (lf 7305604285601620901902) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1204363) (lf 3416479) (lf 9933160468) (lf 1204363)) (node (lf 123705863938201) (lf 1035926879670681652) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575599) (lf 8265042151815214858270) (lf 12953575599) (lf 12953575599)) (node (lf 15101321377) (lf 6493884492663606050824) (lf 15101321377) (lf 15101321377))) (node (node (lf 1155211) (lf 3260741) (lf 8781587015776552484896) (lf 1155211)) (node (lf 97318121824393) (lf 1144037459983581280) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120437257) (lf 1112503466297262088) (lf 44535120437257) (lf 44535120437257)) (node (lf 136354744303784) (lf 8707800026287440527368) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 10268893319) (lf 3375481) (lf 8707863098672456384560) (lf 10268893319)) (node (lf 3288719401) (lf 109962437656616) (lf 3288719401) (lf 3288719401)) (node (lf 13893165199) (lf 1112479277846396948) (lf 13893165199) (lf 13893165199)) (node (lf 974947) (lf 96766418878476) (lf 974947) (lf 974947))) (node (node (lf 86322065875085) (lf 1026904287253135384) (lf 86322065875085) (lf 86322065875085)) (node (lf 3825639449) (lf 9371954879332323426328) (lf 3825639449) (lf 3825639449)) (node (lf 16711868569) (lf 1112497971423395888) (lf 16711868569) (lf 16711868569)) (node (lf 16980599019) (lf 96766553096206) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630683653) (lf 3244303) (lf 103364428267546) (lf 4630683653)) (node (lf 15235063971) (lf 900825487919087680) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268288241712) (lf 1144006672785473576) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 59930162274341) (lf 81372987424776) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 927828394254614662) (lf 3293521) (lf 103365099356196) (lf 927828394254614662)) (node (lf 3959808035) (lf 138547794247792) (lf 3959808035) (lf 3959808035)) (node (lf 13490495625) (lf 1112479277309526028) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930661) (lf 78074720927756) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10330428900450345582600) (lf 10201686040) (lf 108864805060676) (lf 10330428900450345582600)) (node (lf 1466419) (lf 136351522422836) (lf 1466419) (lf 1466419)) (node (lf 123159329734856) (lf 10335182874) (lf 123159329734856) (lf 123159329734856)) (node (lf 1859795) (lf 882782501369053196) (lf 1859795) (lf 1859795))) (node (node (lf 18144022421519) (lf 954848892238331932) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711622809) (lf 756690506821730332) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867118911640) (lf 891820490371940420) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 139105000128748) (lf 114358739402766) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 2617319431) (lf 3408159) (lf 130852219371546) (lf 2617319431)) (node (lf 1026913085091496068) (lf 1008916277022687304) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 581699) (lf 9298276011418640646208) (lf 581699) (lf 581699)) (node (lf 134706081079493) (lf 6493992579054663139336) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 15944596496403) (lf 3342687) (lf 8191291207615796346916) (lf 15944596496403)) (node (lf 7315365937) (lf 139648178307096) (lf 7315365937) (lf 7315365937)) (node (lf 1925327) (lf 9396215820) (lf 1925327) (lf 1925327)) (node (lf 69826572574767) (lf 6051225687487578062860) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6789122479188201341064) (lf 13087801408) (lf 114362497499206) (lf 6789122479188201341064)) (node (lf 103915996881045) (lf 117661166649416) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531287650685304900) (lf 891811143248035872) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16712114357) (lf 8707863078881247084556) (lf 16712114357) (lf 16712114357))) (node (node (lf 122608365609119) (lf 900806796221415454) (lf 122608365609119) (lf 122608365609119)) (node (lf 33539064504349) (lf 9297996768450533867548) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701915) (lf 1071965574978715718) (lf 69825498701915) (lf 69825498701915)) (node (lf 1148555360443678942) (lf 8781343814799604269076) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 548871) (lf 70926889394241) (lf 107762072190996) (lf 548871)) (node (lf 53328528777241) (lf 1035935128356700206) (lf 53328528777241) (lf 53328528777241)) (node (lf 1135012671898730652) (lf 9298194926834138529820) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9371954918371161194654) (lf 1048627) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 79791760605869319544422404) (lf 3522871) (lf 107762877497376) (lf 79791760605869319544422404)) (node (lf 1384489) (lf 117660831318102) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 1112466082901360648) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16711999689) (lf 7674728314962298044424) (lf 16711999689) (lf 16711999689))) (node (node (lf 7822230220957885309074) (lf 3285391) (lf 108863462883376) (lf 7822230220957885309074)) (node (lf 105015240155279) (lf 102265185058846) (lf 105015240155279) (lf 105015240155279)) (node (lf 6375989319) (lf 1112492471583473678) (lf 6375989319) (lf 6375989319)) (node (lf 70926084202577) (lf 7231862344203410636812) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 18143888236557) (lf 17046790270) (lf 999913475076243536) (lf 18143888236557)) (node (lf 1466535) (lf 136354475212896) (lf 1466535) (lf 1466535)) (node (lf 14430036119) (lf 11006271524) (lf 14430036119) (lf 14430036119)) (node (lf 1693423836756623416) (lf 6936696425724523053070) (lf 1693423836756623416) (lf 1693423836756623416)))) (node (node (node (lf 1597587) (lf 3211529) (lf 1062930884510711828) (lf 1597587)) (node (lf 1008894837821505688) (lf 1116999922052169780) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12819325087) (lf 9150611968144450551838) (lf 12819325087) (lf 12819325087)) (node (lf 1859683) (lf 76974940848136) (lf 1859683) (lf 1859683))) (node (node (lf 147336437276676) (lf 3211591) (lf 130852622024736) (lf 147336437276676)) (node (lf 97318121808009) (lf 1117018061242564708) (lf 97318121808009) (lf 97318121808009)) (node (lf 110514274869385) (lf 16577003528) (lf 110514274869385) (lf 110514274869385)) (node (lf 893035) (lf 130851011411976) (lf 893035) (lf 893035))) (node (node (lf 14429708439) (lf 3473785) (lf 1062946277673500720) (lf 14429708439)) (node (lf 62126769446959) (lf 139649252048936) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 9932529684) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 792710508821479436) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914654638229) (lf 1135014318682636312) (lf 103914654638229) (lf 103914654638229)) (node (lf 8120705081) (lf 7084261378811794538524) (lf 8120705081) (lf 8120705081)) (node (lf 16711852233) (lf 16577331248) (lf 16711852233) (lf 16711852233)) (node (lf 17114816731) (lf 103363622961166) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 11074084997) (lf 3358995) (lf 8781532969282489057306) (lf 11074084997)) (node (lf 55528088969251) (lf 1008911878976176192) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115691323553) (lf 9371846805035894243374) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906676963) (lf 84671522357256) (lf 15906676963) (lf 15906676963))) (node (node (lf 1204243) (lf 3490133) (lf 7674728330355460833316) (lf 1204243)) (node (lf 401421) (lf 1135043454868357240) (lf 401421) (lf 401421)) (node (lf 1646729) (lf 1112485874379390988) (lf 1646729) (lf 1646729)) (node (lf 13429788193594314408036) (lf 639588121490604044) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10805780631) (lf 13087506460) (lf 891820486949388356) (lf 10805780631)) (node (lf 417811) (lf 117660227125306) (lf 417811) (lf 417811)) (node (lf 5704933395) (lf 1112511164086730778) (lf 5704933395) (lf 5704933395)) (node (lf 2007157) (lf 8707754992490189996044) (lf 2007157) (lf 2007157))) (node (node (lf 52231030431771) (lf 1008913529384468508) (lf 52231030431771) (lf 52231030431771)) (node (lf 94905178124558541550665754) (lf 7822203199355556839452) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087579) (lf 999906881429028932) (lf 6376087579) (lf 6376087579)) (node (lf 1139548161054703804) (lf 130851414065166) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4764852231) (lf 3277089) (lf 7231862355198526914592) (lf 4764852231)) (node (lf 1368103) (lf 1135017070347386952) (lf 1368103) (lf 1368103)) (node (lf 1859779) (lf 1008916275210747976) (lf 1859779) (lf 1859779)) (node (lf 9003074083391570215076) (lf 7674584199774221926408) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 29139004497941) (lf 3514795) (lf 122056797306916) (lf 29139004497941)) (node (lf 7315169293) (lf 98966515908636) (lf 7315169293) (lf 7315169293)) (node (lf 1925339) (lf 1112511163147206668) (lf 1925339) (lf 1925339)) (node (lf 110620845065368920025317422) (lf 84671790792716) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 50029725442067) (lf 14228217940) (lf 936857582734803014) (lf 50029725442067)) (node (lf 6936804533563976614036) (lf 136352864600136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916693) (lf 16577200160) (lf 14295916693) (lf 14295916693)) (node (lf 16443547861) (lf 1062926486464200716) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606218076303) (lf 1116979578335592478) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362575925) (lf 954848890426392604) (lf 4362575925) (lf 4362575925)) (node (lf 69825498701855) (lf 16577593424) (lf 69825498701855) (lf 69825498701855)) (node (lf 9408965512754617893054) (lf 7231844334202947633172) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138821) (lf 70926084087873) (lf 108861583835156) (lf 1138821)) (node (lf 10625756967207516225560) (lf 1144021519413788718) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362592287) (lf 9298275991627431346204) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 1071978769118249054) (lf 1843297) (lf 1843297))) (node (node (lf 110511187370117) (lf 3350935) (lf 882793496485330976) (lf 110511187370117)) (node (lf 31338833158153) (lf 1144031966183538774) (lf 31338833158153) (lf 31338833158153)) (node (lf 7896134315035445444742) (lf 806232303356608520) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16711983273) (lf 7674737322161552801800) (lf 16711983273) (lf 16711983273))) (node (node (lf 1237015) (lf 3457393) (lf 114361021104176) (lf 1237015)) (node (lf 131404458745999) (lf 125354929586206) (lf 131404458745999) (lf 131404458745999)) (node (lf 6375989263) (lf 9530433550) (lf 6375989263) (lf 6375989263)) (node (lf 70926084186161) (lf 8191093036038052151308) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 33537051025421) (lf 756688309610414104) (lf 14899216478) (lf 33537051025421)) (node (lf 2023615) (lf 136354743648356) (lf 2023615) (lf 2023615)) (node (lf 14430150857) (lf 999897534573559844) (lf 14430150857) (lf 14430150857)) (node (lf 8523849851) (lf 8707583856803861233678) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 872488965) (lf 3178765) (lf 7674566195271317061658) (lf 872488965)) (node (lf 1008911880453062808) (lf 864793392365174842) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17114325151) (lf 810740299420041256) (lf 17114325151) (lf 17114325151)) (node (lf 15772459235) (lf 5460875831733246869512) (lf 15772459235) (lf 15772459235))) (node (node (lf 112160656171146) (lf 3195211) (lf 1062937481580478496) (lf 112160656171146)) (node (lf 11342749833) (lf 126453166243942) (lf 11342749833) (lf 11342749833)) (node (lf 1646791) (lf 98415418540040) (lf 1646791) (lf 1646791)) (node (lf 876643) (lf 8781713103371979554824) (lf 876643) (lf 876643))) (node (node (lf 18143619768329) (lf 3277179) (lf 108864268189756) (lf 18143619768329)) (node (lf 62126769446953) (lf 109962840309806) (lf 62126769446953) (lf 62126769446953)) (node (lf 1513271052884099144) (lf 999897533499818004) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2007251) (lf 8707709956493916209164) (lf 2007251) (lf 2007251))) (node (node (lf 720662262378037388) (lf 878288799225069596) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953526453) (lf 711654510547943452) (lf 12953526453) (lf 12953526453)) (node (lf 15101141145) (lf 12616958003) (lf 15101141145) (lf 15101141145)) (node (lf 2072701) (lf 107761669537806) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221601413) (lf 3277077) (lf 8781541976481743814682) (lf 13221601413)) (node (lf 6778331173) (lf 105562445316160) (lf 6778331173) (lf 6778331173)) (node (lf 106115288670369) (lf 1144013269855240244) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307497681061) (lf 6493974564656153624584) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10134659219) (lf 3473751) (lf 8781532974780047196196) (lf 10134659219)) (node (lf 892965) (lf 1144052856904466556) (lf 892965) (lf 892965)) (node (lf 1486246157188972610) (lf 891811141905858572) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 138554371817676) (lf 7231790286609372577804) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 10805780629) (lf 13087604776) (lf 122058944790596) (lf 10805780629)) (node (lf 1466515) (lf 136351925076026) (lf 1466515) (lf 1466515)) (node (lf 14698586323) (lf 806234503990509600) (lf 14698586323) (lf 14698586323)) (node (lf 8121131061) (lf 8191291194421656813580) (lf 8121131061) (lf 8121131061))) (node (node (lf 88521357615255) (lf 1116978478823964700) (lf 88521357615255) (lf 88521357615255)) (node (lf 855787295844221082) (lf 9150368772665060474908) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967070931) (lf 1112503470458011718) (lf 14967070931) (lf 14967070931)) (node (lf 69827243663455) (lf 999877191192526862) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 13355786375) (lf 3457321) (lf 8781388857392947822624) (lf 13355786375)) (node (lf 3154436103) (lf 1026937272601968724) (lf 3154436103) (lf 3154436103)) (node (lf 11953868501719538221060) (lf 1144024264971518024) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13208400242012121219110) (lf 8781388844198808289288) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 83417800140907063963435012) (lf 3457381) (lf 8707863092075386617892) (lf 83417800140907063963435012)) (node (lf 7449485359) (lf 116558702215196) (lf 7449485359) (lf 7449485359)) (node (lf 14027432133) (lf 1071955127001006092) (lf 14027432133) (lf 14027432133)) (node (lf 140203773485231) (lf 6051252709085342334988) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10404369013426501156891) (lf 15033524320) (lf 13288603718) (lf 10404369013426501156891)) (node (lf 9002857884217955877012) (lf 14227996756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098995421161226388) (lf 1112518861070893088) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 991351) (lf 6051198666989325418510) (lf 991351) (lf 991351))) (node (node (lf 7010483411371519295630) (lf 864783496760524840) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557187765) (lf 963856089681149980) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364418639) (lf 1112519963803762768) (lf 69825364418639) (lf 69825364418639)) (node (lf 70927023841345) (lf 7231862348601457147924) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1138823) (lf 3227907) (lf 8707800032884510294036) (lf 1138823)) (node (lf 123705863954589) (lf 954862086377865268) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341883) (lf 8486285987109820284958) (lf 8523341883) (lf 8523341883)) (node (lf 70925010214945) (lf 135805658988654) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 900812293645844612) (lf 3547567) (lf 891800695740088352) (lf 900812293645844612)) (node (lf 10920724719606218145800) (lf 1117015862219309152) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1646665) (lf 882803942382665736) (lf 1646665) (lf 1646665)) (node (lf 136354878750888) (lf 8781541966586139164680) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 5838659603) (lf 3473779) (lf 122057602613296) (lf 5838659603)) (node (lf 1071961176731410574) (lf 139648580960286) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040730831) (lf 1071955127135223822) (lf 16040730831) (lf 16040730831)) (node (lf 13577380161132323012656) (lf 6936768482219049484300) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 33537050976269) (lf 900803497686532120) (lf 8781713150650979549278) (lf 33537050976269)) (node (lf 9076653869361316282518) (lf 16643981424) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711950551) (lf 1071955128611618852) (lf 16711950551) (lf 16711950551)) (node (lf 8255266875) (lf 8191093037137563779086) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1409392645) (lf 3293453) (lf 7674638252865355120666) (lf 1409392645)) (node (lf 6644080675) (lf 107214866874426) (lf 6644080675) (lf 6644080675)) (node (lf 70922862567457) (lf 864783494948585512) (lf 70922862567457) (lf 70922862567457)) (node (lf 1876069) (lf 5682263782215928414216) (lf 1876069) (lf 1876069))) (node (node (lf 1216014783430647814) (lf 3178833) (lf 96768029491236) (lf 1216014783430647814)) (node (lf 12416524425) (lf 1144040758518464614) (lf 12416524425) (lf 12416524425)) (node (lf 14027399365) (lf 1112470481216372748) (lf 14027399365) (lf 14027399365)) (node (lf 16846266603) (lf 6493893502061884063756) (lf 16846266603) (lf 16846266603))) (node (node (lf 31338296188937) (lf 3441021) (lf 129754989428796) (lf 31338296188937)) (node (lf 11879694504) (lf 105565196386356) (lf 11879694504) (lf 11879694504)) (node (lf 1008921229322191048) (lf 806232304564568090) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023603) (lf 107761535320076) (lf 2023603) (lf 2023603))) (node (node (lf 846764701413179532) (lf 878300893853155356) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953526441) (lf 6420223628153316507676) (lf 12953526441) (lf 12953526441)) (node (lf 1008923978503880856) (lf 1062952873400696883) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 14020102025499227619388) (lf 108861181181966) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 7231862348606289805445) (lf 3162395) (lf 8781587012478017601562) (lf 7231862348606289805445)) (node (lf 125906229469349) (lf 1135014321366990912) (lf 125906229469349) (lf 125906229469349)) (node (lf 869299194305052832) (lf 9298167925027583557696) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15906676901) (lf 7674566185375712411656) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161207443) (lf 3162463) (lf 8191246171619522560036) (lf 14161207443)) (node (lf 4094042149) (lf 102264782405656) (lf 4094042149) (lf 4094042149)) (node (lf 1925325) (lf 936825696293617676) (lf 1925325) (lf 1925325)) (node (lf 62129856929895) (lf 8707529812508821061644) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 101715631349897) (lf 13087703092) (lf 8781650085962545086532) (lf 101715631349897)) (node (lf 93091568025198314593337364) (lf 12885819456) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8043744303020015894674) (lf 846775146974248992) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852433461) (lf 122055186694156) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521357582479) (lf 756691608145297438) (lf 88521357582479) (lf 88521357582479)) (node (lf 1548349) (lf 7822257242551085383708) (lf 1548349) (lf 1548349)) (node (lf 16846119067) (lf 16577511494) (lf 16846119067) (lf 16846119067)) (node (lf 115457138711704186634616894) (lf 7231817312605183361044) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13355901063) (lf 3309867) (lf 96767761055776) (lf 13355901063)) (node (lf 11342766215) (lf 1117009265149542484) (lf 11342766215) (lf 11342766215)) (node (lf 7822338331541218279556) (lf 9298276029010826690656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 7674638242969750470664) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516071190675) (lf 3424615) (lf 1062939680603734052) (lf 99516071190675)) (node (lf 61026184060943) (lf 126454307012636) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758931085) (lf 98415686975500) (lf 13758931085) (lf 13758931085)) (node (lf 1144045712696983726) (lf 7305631306099873546252) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 102815008776339) (lf 15436177510) (lf 1062958372301406278) (lf 102815008776339)) (node (lf 974887) (lf 125358687682646) (lf 974887) (lf 974887)) (node (lf 12618104422856248672326) (lf 846766893926080548) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2040055) (lf 8781316789903305113614) (lf 2040055) (lf 2040055))) (node (node (lf 8191210140627843072142) (lf 92368305782824) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100906021045) (lf 1008892085954936860) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658228184424664121374) (lf 16577708126) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023743073) (lf 8707601874500905631764) (lf 70927023743073) (lf 70927023743073)))))) (node (node (node (node (node (lf 155653) (lf 70926889590849) (lf 8191147083631627206676) (lf 155653)) (node (lf 53328528793629) (lf 1144021519011135528) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100905971869) (lf 9150611967044938924060) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202699579551) (lf 15972810803) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 9740061028098481635332) (lf 3424567) (lf 8707709967489032486944) (lf 9740061028098481635332)) (node (lf 15503581351) (lf 1008923973604081750) (lf 15503581351) (lf 15503581351)) (node (lf 56630687899719) (lf 9372081032898448162936) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711999717) (lf 103363220307976) (lf 16711999717) (lf 16711999717))) (node (node (lf 117110136348821) (lf 3309933) (lf 8707746005082144538672) (lf 117110136348821)) (node (lf 61027123585039) (lf 92369580261406) (lf 61027123585039) (lf 61027123585039)) (node (lf 6376005711) (lf 806232303759261710) (lf 6376005711) (lf 6376005711)) (node (lf 70926084202605) (lf 8781370831999322030092) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 8043618172539877081226) (lf 16644595832) (lf 13959692368) (lf 8043618172539877081226)) (node (lf 1515671) (lf 125359358771296) (lf 1515671) (lf 1515671)) (node (lf 14430134423) (lf 1112497970618089508) (lf 14430134423) (lf 14430134423)) (node (lf 1693423836756623476) (lf 84671925010446) (lf 1693423836756623476) (lf 1693423836756623476)))) (node (node (node (lf 1335435) (lf 3514795) (lf 8707863083279293595668) (lf 1335435)) (node (lf 123708011454621) (lf 98965375549492) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575583) (lf 900806794409476126) (lf 12953575583) (lf 12953575583)) (node (lf 123710025113761) (lf 7231754255613330292744) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1171595) (lf 3293509) (lf 936836692013875232) (lf 1171595)) (node (lf 11879653543) (lf 1144037463741677664) (lf 11879653543) (lf 11879653543)) (node (lf 114912455614661) (lf 9127223304) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925227) (lf 936823497874341896) (lf 1925227) (lf 1925227))) (node (node (lf 10671546515) (lf 3408249) (lf 8781650074967428808752) (lf 10671546515)) (node (lf 7583703087) (lf 117659019165736) (lf 7583703087) (lf 7583703087)) (node (lf 16040845519) (lf 1112485874916261908) (lf 16040845519) (lf 16040845519)) (node (lf 1007699) (lf 8191147079233580695564) (lf 1007699) (lf 1007699))) (node (node (lf 103914386186389) (lf 1035911486507892760) (lf 103914386186389) (lf 103914386186389)) (node (lf 8120639541) (lf 1143997876692451352) (lf 8120639541) (lf 8120639541)) (node (lf 15101239497) (lf 11811577904) (lf 15101239497) (lf 15101239497)) (node (lf 16980599003) (lf 8191147080333092323342) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4630814725) (lf 3260687) (lf 107762474844186) (lf 4630814725)) (node (lf 1017911383462019235) (lf 954868683447631936) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 96718788228420168508112928) (lf 864786793483468846) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 64328208785445) (lf 8191020976244990836744) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 927837190347636870) (lf 3342673) (lf 8707709969688055742500) (lf 927837190347636870)) (node (lf 1342130966965370914) (lf 138551552344176) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1712329) (lf 792710503654096908) (lf 1712329) (lf 1712329)) (node (lf 7584194661) (lf 8190993956846249820172) (lf 7584194661) (lf 7584194661))) (node (node (lf 88520954929301) (lf 10201096216) (lf 8191246189211708604484) (lf 88520954929301)) (node (lf 434227) (lf 139650057355316) (lf 434227) (lf 434227)) (node (lf 1728595) (lf 12013748250) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 7674737324360576057356) (lf 1859763) (lf 1859763))) (node (node (lf 34636831121423) (lf 954870333855924252) (lf 34636831121423) (lf 34636831121423)) (node (lf 9150449853405299277976) (lf 9297915703657241051164) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1794139) (lf 936856486645727300) (lf 1794139) (lf 1794139)) (node (lf 1139548161054703804) (lf 8781587005880947834894) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4764803079) (lf 3440927) (lf 10335813658) (lf 4764803079)) (node (lf 8412526037914533249156) (lf 109960491827272) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 9372062987713613070400) (lf 1614019) (lf 1614019)) (node (lf 134706081079461) (lf 6936714436824497684488) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 46730922074131) (lf 3375457) (lf 8707800041680603316260) (lf 46730922074131)) (node (lf 7315267597) (lf 86871887822876) (lf 7315267597) (lf 7315267597)) (node (lf 1695883) (lf 16577036300) (lf 1695883) (lf 1695883)) (node (lf 61030076833839) (lf 6493947545257412608012) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1269787) (lf 13422911560) (lf 8191291226307494019142) (lf 1269787)) (node (lf 134702859460773) (lf 123158724870216) (lf 134702859460773) (lf 134702859460773)) (node (lf 1531287650685304852) (lf 936847139521822752) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16980549861) (lf 8781650055176219508748) (lf 16980549861) (lf 16980549861))) (node (node (lf 87421577519247) (lf 963857191004717086) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860085) (lf 9371783744745506291740) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690034719) (lf 1112519963132674118) (lf 53332690034719) (lf 53332690034719)) (node (lf 1148555360443678910) (lf 6051252713483388846100) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 548883) (lf 70926621089889) (lf 8191237155624174780436) (lf 548883)) (node (lf 10625612834976808796184) (lf 95666840666158) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1135012671898681500) (lf 1116978477548830748) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 9371954918371161129118) (lf 1466496) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 9740205152083657170950) (lf 3359035) (lf 8191237162221244547104) (lf 9740205152083657170950)) (node (lf 22542605918217) (lf 1117010364661170262) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821735768159698950) (lf 806222407751811080) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16711999657) (lf 107761266884616) (lf 16711999657) (lf 16711999657))) (node (node (lf 7822230218758660702340) (lf 3309935) (lf 8191246178216592326704) (lf 7822230218758660702340)) (node (lf 131404458762415) (lf 109961766567966) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731143) (lf 882803942785318926) (lf 7449731143) (lf 7449731143)) (node (lf 70926084202545) (lf 7305649320498383061004) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 33537319477275) (lf 17047249022) (lf 8781713142954398154832) (lf 33537319477275)) (node (lf 1466519) (lf 138553498501216) (lf 1466519) (lf 1466519)) (node (lf 122609976533143) (lf 12013830180) (lf 122609976533143) (lf 122609976533143)) (node (lf 2040053) (lf 7231844330904412749838) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1597603) (lf 3227913) (lf 1071938083765469204) (lf 1597603)) (node (lf 8265006124671624773784) (lf 1135014320561684532) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325179) (lf 9298185920734395400222) (lf 17114325179) (lf 17114325179)) (node (lf 6913040483) (lf 8190984947447971807240) (lf 6913040483) (lf 6913040483))) (node (node (lf 85771370446980) (lf 3227975) (lf 10738466848) (lf 85771370446980)) (node (lf 11879653541) (lf 1135032463510175844) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 999897532694511624) (lf 14027399367) (lf 14027399367)) (node (lf 7449960547) (lf 9127854088) (lf 7449960547) (lf 7449960547))) (node (node (lf 7895918115861830975622) (lf 3506553) (lf 107764756545596) (lf 7895918115861830975622)) (node (lf 4362477609) (lf 98967723868206) (lf 4362477609) (lf 4362477609)) (node (lf 62128917192777) (lf 12013699092) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023669) (lf 7231970430594467725324) (lf 2023669) (lf 2023669))) (node (node (lf 103914654638221) (lf 1143997877564981272) (lf 103914654638221) (lf 103914654638221)) (node (lf 3825541145) (lf 7895918118056491204636) (lf 3825541145) (lf 3825541145)) (node (lf 14295834777) (lf 1071955129416925232) (lf 14295834777) (lf 14295834777)) (node (lf 17114816699) (lf 8707709957593427836942) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221568645) (lf 3178773) (lf 7674737332057157451802) (lf 13221568645)) (node (lf 3557072931) (lf 1008913531800387648) (lf 3557072931) (lf 3557072931)) (node (lf 106115557171377) (lf 1144009971320356910) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789637) (lf 8191047997842755108872) (lf 15369789637) (lf 15369789637))) (node (node (lf 1812111379) (lf 3359063) (lf 107763145932836) (lf 1812111379)) (node (lf 892977) (lf 1135043458626453624) (lf 892977) (lf 892977)) (node (lf 745551) (lf 1112492471449255948) (lf 745551) (lf 745551)) (node (lf 1135037413930598604) (lf 5903624713299868942348) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10268893321) (lf 10604339230) (lf 114362363281476) (lf 10268893321)) (node (lf 1482931) (lf 123157785346106) (lf 1482931) (lf 1482931)) (node (lf 6107619411) (lf 1062947928685772826) (lf 6107619411) (lf 6107619411)) (node (lf 8389599349) (lf 8781541968785162420236) (lf 8389599349) (lf 8389599349))) (node (node (lf 52228882882575) (lf 1026906486276390940) (lf 52228882882575) (lf 52228882882575)) (node (lf 105016045559963) (lf 7895990175650529263644) (lf 105016045559963) (lf 105016045559963)) (node (lf 6107586587) (lf 1112518863486812228) (lf 6107586587) (lf 6107586587)) (node (lf 139104597409980) (lf 9530507278) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 9597689991) (lf 3326241) (lf 7674584212968361459744) (lf 9597689991)) (node (lf 3154452519) (lf 1144024265844047944) (lf 3154452519) (lf 3154452519)) (node (lf 1613893) (lf 9371954905720602493000) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 90169080578056) (lf 1892455) (lf 1892455))) (node (node (lf 46731190542357) (lf 3375461) (lf 129753378816036) (lf 46731190542357)) (node (lf 7315365901) (lf 102265050841116) (lf 7315365901) (lf 7315365901)) (node (lf 1794187) (lf 1062947927746248716) (lf 1794187) (lf 1794187)) (node (lf 110621361578709332567638062) (lf 8191048000041778364428) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 50031738740763) (lf 14228676692) (lf 122059079008326) (lf 50031738740763)) (node (lf 9002857885867424759972) (lf 138551887888456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416773) (lf 1062937480237834272) (lf 16443416773) (lf 16443416773)) (node (lf 16443547829) (lf 1071933685718958092) (lf 16443547829) (lf 16443547829))) (node (node (lf 122608365592731) (lf 1144001176099864606) (lf 122608365592731) (lf 122608365592731)) (node (lf 8389140541) (lf 9150539909450900865052) (lf 8389140541) (lf 8389140541)) (node (lf 69825364451415) (lf 999913478498795600) (lf 69825364451415) (lf 69825364451415)) (node (lf 70927023841401) (lf 87970862596116) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1204357) (lf 116061638510497148122693696) (lf 8781541973183208931348) (lf 1204357)) (node (lf 10625756967207516209176) (lf 864790093830291508) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523358271) (lf 9372062967922403770396) (lf 8523358271) (lf 8523358271)) (node (lf 70925010329681) (lf 135804585246814) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 110512261243017) (lf 3375425) (lf 7674737335355692335136) (lf 110512261243017)) (node (lf 31339370061833) (lf 1026943869671735392) (lf 31339370061833) (lf 31339370061833)) (node (lf 8486430125394151096454) (lf 806234502379896840) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369576617) (lf 108860778528776) (lf 15369576617) (lf 15369576617))) (node (node (lf 1677910035) (lf 3482023) (lf 8191291214212866113584) (lf 1677910035)) (node (lf 855780697969049742) (lf 10604118046) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7449731087) (lf 16577052686) (lf 7449731087) (lf 7449731087)) (node (lf 62129722499121) (lf 8707601870102859120652) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 18143888187405) (lf 810731505138958360) (lf 130857722298476) (lf 18143888187405)) (node (lf 1368215) (lf 138553766936676) (lf 1368215) (lf 1368215)) (node (lf 16711868629) (lf 1062939679261089828) (lf 16711868629) (lf 16711868629)) (node (lf 8389615675) (lf 6936714440123032567822) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1409359877) (lf 3195149) (lf 87971265249306) (lf 1409359877)) (node (lf 1335331) (lf 963872584167505978) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 7896044225443127574568) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 6936615357632695353352) (lf 15369789603) (lf 15369789603))) (node (node (lf 1171471) (lf 3260747) (lf 1071944680835235872) (lf 1171471)) (node (lf 101716705222793) (lf 126456924340326) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490512009) (lf 135798813884424) (lf 13490512009) (lf 13490512009)) (node (lf 1007723) (lf 1062924287440945160) (lf 1007723) (lf 1007723))) (node (node (lf 18143619751945) (lf 3375485) (lf 8781541995173441486908) (lf 18143619751945)) (node (lf 106114751783081) (lf 123156980039726) (lf 106114751783081) (lf 106114751783081)) (node (lf 1513271053890756686) (lf 1112511163684077588) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007219) (lf 8781496932788888633356) (lf 2007219) (lf 2007219))) (node (node (lf 846764701413228692) (lf 756690508633669660) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12416622761) (lf 9150296715071022415900) (lf 12416622761) (lf 12416622761)) (node (lf 16711950489) (lf 12617932860) (lf 16711950489) (lf 16711950489)) (node (lf 68727732019261) (lf 8191237152325639897102) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 11074183301) (lf 3375385) (lf 114359544709146) (lf 11074183301)) (node (lf 55528894308389) (lf 107215269527616) (lf 55528894308389) (lf 55528894308389)) (node (lf 7121298999747529801888) (lf 8265042170506912530496) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 125909316706469) (lf 6936696422425988169736) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10403094675) (lf 3490135) (lf 882795695508586532) (lf 10403094675)) (node (lf 499725) (lf 85772107743256) (lf 499725) (lf 499725)) (node (lf 1695949) (lf 1112497969007476748) (lf 1695949) (lf 1695949)) (node (lf 1135037413930598604) (lf 7305577262904345001996) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 101715094446217) (lf 11678081070) (lf 129755526299716) (lf 101715094446217)) (node (lf 1482805) (lf 138550948364346) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 738678307805233184) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 8707800028486463782924) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357615247) (lf 1116999920441557020) (lf 88521357615247) (lf 88521357615247)) (node (lf 1126004373065261234) (lf 9297942725255005323292) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16846151899) (lf 13288128563) (lf 16846151899) (lf 16846151899)) (node (lf 69827243663423) (lf 8781713106670514438158) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 10134610055) (lf 3506473) (lf 738678308409212960) (lf 10134610055)) (node (lf 6912598055) (lf 1035944471856726100) (lf 6912598055) (lf 6912598055)) (node (lf 11953940559313576148996) (lf 1117015860944175200) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13208400238163494748198) (lf 738665114269679624) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 83418980732527781374738436) (lf 3506533) (lf 8781650068370359042084) (lf 83418980732527781374738436)) (node (lf 26941189316623) (lf 117658213859356) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906513101) (lf 1071933685114978316) (lf 15906513101) (lf 15906513101)) (node (lf 140203773452463) (lf 6493974566855176880140) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10404369013426366930962) (lf 15033983072) (lf 8707863110767084290118) (lf 10404369013426366930962)) (node (lf 466995) (lf 138552693194836) (lf 466995) (lf 466995)) (node (lf 1761367) (lf 1071955128343183392) (lf 1761367) (lf 1761367)) (node (lf 1040503) (lf 7231790287708884205582) (lf 1040503) (lf 1040503))) (node (node (lf 8191075032088930599054) (lf 900812293779554344) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557187741) (lf 9150548916650155622428) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825364418591) (lf 114361222824016) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023808625) (lf 7674584206371291693076) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 122055723565076) (lf 1204359)) (node (lf 106113677910169) (lf 954870335466537012) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228243487) (lf 783713204097630238) (lf 4228243487) (lf 4228243487)) (node (lf 1585337444088922144) (lf 5460866824533992112136) (lf 1585337444088922144) (lf 1585337444088922144))) (node (node (lf 7379454317793297612932) (lf 3178821) (lf 114359947362336) (lf 7379454317793297612932)) (node (lf 97318121824421) (lf 1117015865977405536) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120453701) (lf 891811141637423112) (lf 44535120453701) (lf 44535120453701)) (node (lf 126459139653800) (lf 891787501600555016) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 5838725143) (lf 3506547) (lf 129754184122416) (lf 5838725143)) (node (lf 8781505959783715618958) (lf 95668786282536) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448463) (lf 98415821193230) (lf 14027448463) (lf 14027448463)) (node (lf 13577380161132188794928) (lf 7231916387398939181068) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 88521223397525) (lf 954846693215076376) (lf 1062971566440939614) (lf 88521223397525)) (node (lf 1515577) (lf 16912449648) (lf 1515577) (lf 1515577)) (node (lf 15101255833) (lf 98417297588260) (lf 15101255833) (lf 15101255833)) (node (lf 8255135803) (lf 8707601871202370748430) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 2483134469) (lf 3326221) (lf 96767358402586) (lf 2483134469)) (node (lf 319523) (lf 1116994971498381370) (lf 319523) (lf 319523)) (node (lf 70922862534689) (lf 1008898683024703528) (lf 70922862534689) (lf 70922862534689)) (node (lf 59930162520133) (lf 5903624711100845686792) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1216014783430770703) (lf 3211601) (lf 8191147092427720228900) (lf 1216014783430770703)) (node (lf 6789194545579406164104) (lf 1144040762276560998) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912455598217) (lf 806232303625043980) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943843) (lf 7231763265011608305676) (lf 16040943843) (lf 16040943843))) (node (node (lf 10330428900450345598996) (lf 3359103) (lf 130854501072956) (lf 10330428900450345598996)) (node (lf 12886352046) (lf 109963242962996) (lf 12886352046) (lf 12886352046)) (node (lf 114912791199944) (lf 806234503587856410) (lf 114912791199944) (lf 114912791199944)) (node (lf 2056419) (lf 8191237151226128269324) (lf 2056419) (lf 2056419))) (node (node (lf 1302559) (lf 837755301926486044) (lf 1302559) (lf 1302559)) (node (lf 12953526425) (lf 6862945485923151052828) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867253227672) (lf 1062952878165819452) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 14020088513050675347516) (lf 8191246159524894654478) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1105927) (lf 3195163) (lf 936833393478991898) (lf 1105927)) (node (lf 125906229436549) (lf 1144019867797536832) (lf 125906229436549) (lf 125906229436549)) (node (lf 869299194036617376) (lf 1116998268758130752) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16443547845) (lf 87970057289736) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161240211) (lf 3211615) (lf 8781541981979301953572) (lf 14161240211)) (node (lf 3288637453) (lf 109961363914776) (lf 3288637453) (lf 3288637453)) (node (lf 1679499) (lf 1112503466565697548) (lf 1679499) (lf 1679499)) (node (lf 69826572574827) (lf 8781316788803793485836) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10805780617) (lf 12483387450) (lf 999906878006476868) (lf 10805780617)) (node (lf 103916265447589) (lf 136352327729216) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 846764698862321696) (lf 1744981) (lf 1744981)) (node (lf 16980582645) (lf 129751768203276) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606352326807) (lf 810734803673841694) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738222026805) (lf 8264979100320919928860) (lf 35738222026805) (lf 35738222026805)) (node (lf 1126021967331868826) (lf 999907980940656710) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 140204578824415) (lf 7674539170375017906196) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13356032135) (lf 3375413) (lf 8191147090228696973344) (lf 13356032135)) (node (lf 15503532199) (lf 1117009268907638868) (lf 15503532199) (lf 15503532199)) (node (lf 8412634141899923931268) (lf 1144039658134306916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 96766150443016) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525670547) (lf 3457383) (lf 103365904662576) (lf 117108525670547)) (node (lf 3154436111) (lf 10469900316) (lf 3154436111) (lf 3154436111)) (node (lf 15906480269) (lf 76974404853772) (lf 15906480269) (lf 15906480269)) (node (lf 1076488969238724782) (lf 7674566187574735667212) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 6862900449933387776138) (lf 15436636262) (lf 1071965571556163654) (lf 6862900449933387776138)) (node (lf 93696104730989123072213014) (lf 14362214486) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104422856248672278) (lf 846775147242684452) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2089207) (lf 666610818766503950) (lf 2089207) (lf 2089207))) (node (node (lf 8191210140077751713934) (lf 107213658914856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021021) (lf 9150593952646429409308) (lf 139100906021021) (lf 139100906021021)) (node (lf 105785658228184424395685918) (lf 15838576691) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023743041) (lf 7231916391796985692180) (lf 70927023743041) (lf 70927023743041)))))) (node (node (node (node (node (lf 155655) (lf 70926889525345) (lf 8707655917696434176020) (lf 155655)) (node (lf 35736342749209) (lf 864786795295408174) (lf 35736342749209) (lf 35736342749209)) (node (lf 864795044787683484) (lf 9298185919634883772444) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 9371954918371161194702) (lf 15973376110) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 9740205143286557491204) (lf 3473719) (lf 8781496943784004911136) (lf 9740205143286557491204)) (node (lf 15503515783) (lf 1026938372113596502) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821735768226848834) (lf 98417297514532) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15504023753) (lf 8707709954294892953608) (lf 15504023753) (lf 15504023753))) (node (node (lf 6641530511650192507012) (lf 3211631) (lf 8781532981377116962864) (lf 6641530511650192507012)) (node (lf 97318524477583) (lf 95668115193886) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449747535) (lf 806234502782550030) (lf 7449747535) (lf 7449747535)) (node (lf 62129856946257) (lf 720652914783420428) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1286173) (lf 16912572540) (lf 8707863116264642429008) (lf 1286173)) (node (lf 2023609) (lf 126458870415456) (lf 2023609) (lf 2023609)) (node (lf 14967038151) (lf 936847139790258212) (lf 14967038151) (lf 14967038151)) (node (lf 13872528070710259515448) (lf 693632416530776078) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1597579) (lf 3383707) (lf 8781650059574266019860) (lf 1597579)) (node (lf 123708011454617) (lf 107214464221236) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114341567) (lf 1008893185466564638) (lf 17114341567) (lf 17114341567)) (node (lf 15101206689) (lf 7305541231908302716936) (lf 15101206689) (lf 15101206689))) (node (node (lf 1269899) (lf 3342661) (lf 122056528871456) (lf 1269899)) (node (lf 11342766217) (lf 1035953267949748324) (lf 11342766217) (lf 11342766217)) (node (lf 13490512069) (lf 12013600776) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 122054918258696) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429642899) (lf 3424633) (lf 999895882890199088) (lf 14429642899)) (node (lf 35737416622121) (lf 123156577386536) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972559) (lf 846775146168942612) (lf 14966972559) (lf 14966972559)) (node (lf 811091) (lf 8707655913298387664908) (lf 811091) (lf 811091))) (node (node (lf 103914386186381) (lf 107212585173016) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543145) (lf 6420178592157042720796) (lf 4362543145) (lf 4362543145)) (node (lf 16711950549) (lf 12013928496) (lf 16711950549) (lf 16711950549)) (node (lf 16980598971) (lf 8707655914397899292686) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 9463472261) (lf 3293455) (lf 8191237158922709663770) (lf 9463472261)) (node (lf 1351717) (lf 954870336271843392) (lf 1351717) (lf 1351717)) (node (lf 106115691421873) (lf 8486403089496225153070) (lf 106115691421873) (lf 106115691421873)) (node (lf 13134604257418382426180) (lf 6493947543058389352456) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 927837191354310794) (lf 3375445) (lf 8781496945983028166692) (lf 927837191354310794)) (node (lf 401445) (lf 139647305891952) (lf 401445) (lf 401445)) (node (lf 14027399305) (lf 806241099718197260) (lf 14027399305) (lf 14027399305)) (node (lf 8389533805) (lf 8707502790911056789516) (lf 8389533805) (lf 8389533805))) (node (node (lf 10268893333) (lf 13087473688) (lf 8707755023276515573828) (lf 10268893333)) (node (lf 483379) (lf 105565599039546) (lf 483379) (lf 483379)) (node (lf 5839167571) (lf 16577151002) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 108861046964236) (lf 1728691) (lf 1728691))) (node (node (lf 52229017165839) (lf 963856091493089308) (lf 52229017165839) (lf 52229017165839)) (node (lf 1531963) (lf 6862972507520915324956) (lf 1531963) (lf 1531963)) (node (lf 6376087635) (lf 13154803780) (lf 6376087635) (lf 6376087635)) (node (lf 139105000128700) (lf 122055320911886) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 1543626759) (lf 3178785) (lf 6493992592248802672672) (lf 1543626759)) (node (lf 1026919682161262724) (lf 109964249923656) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630403) (lf 9372081002112122585152) (lf 1630403) (lf 1630403)) (node (lf 130307497435301) (lf 7231862342004387381256) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 46731190509587) (lf 3440993) (lf 8781587017975575740452) (lf 46731190509587)) (node (lf 4093943821) (lf 92369446043676) (lf 4093943821) (lf 4093943821)) (node (lf 1794243) (lf 999876089398845452) (lf 1794243) (lf 1794243)) (node (lf 69826438291503) (lf 7231817308207136849932) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 17044376608787) (lf 13422362691) (lf 8707800060372300988486) (lf 17044376608787)) (node (lf 134702859460757) (lf 125357748158536) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308434414017740820) (lf 10737836064) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549845) (lf 999876091680899084) (lf 16980549845) (lf 16980549845))) (node (node (lf 122606218076311) (lf 1008893187278503966) (lf 122606218076311) (lf 122606218076311)) (node (lf 8389107771) (lf 864776897878818844) (lf 8389107771) (lf 8389107771)) (node (lf 69825498701911) (lf 13959299123) (lf 69825498701911) (lf 69825498701911)) (node (lf 1148555360443547838) (lf 6493974571253223391252) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 9518817198302440767492) (lf 70926621089857) (lf 8781532965983954173972) (lf 9518817198302440767492)) (node (lf 10625756950164884652056) (lf 107214061568046) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592315) (lf 1134992876326748188) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918370892693662) (lf 2023552) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 9740205152083657170948) (lf 3391803) (lf 8707745996286051516448) (lf 9740205152083657170948)) (node (lf 26940786663433) (lf 1135024766928781398) (lf 26940786663433) (lf 26940786663433)) (node (lf 127008023044231) (lf 806225706286743560) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503794345) (lf 8707745983091911983112) (lf 15503794345) (lf 15503794345))) (node (node (lf 7822230220957683957892) (lf 3342703) (lf 8707755012281399296048) (lf 7822230220957683957892)) (node (lf 131403519221903) (lf 117658348077086) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302181903) (lf 9529876494) (lf 5302181903) (lf 5302181903)) (node (lf 62129856716849) (lf 7674584201973245181964) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 15944730714125) (lf 702645114081869848) (lf 129757271130206) (lf 15944730714125)) (node (lf 1564839) (lf 139653010145376) (lf 1564839) (lf 1564839)) (node (lf 9076798001593970114710) (lf 11006828580) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039993) (lf 7674566188674247294990) (lf 2039993) (lf 2039993)))) (node (node (node (lf 7158066364012550996100) (lf 3260681) (lf 6051252716781923729434) (lf 7158066364012550996100)) (node (lf 1008911880453079196) (lf 1144013270727770164) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819226783) (lf 9371972897029367824414) (lf 12819226783) (lf 12819226783)) (node (lf 7181492323) (lf 8781280757807751200776) (lf 7181492323) (lf 7181492323))) (node (node (lf 918820095354028164) (lf 3342663) (lf 8707863089876363362336) (lf 918820095354028164)) (node (lf 101716168319113) (lf 1144039659006836836) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027399367) (lf 1062947927477813256) (lf 14027399367) (lf 14027399367)) (node (lf 8255299691) (lf 8707863076682223829000) (lf 8255299691) (lf 8255299691))) (node (node (lf 1253401) (lf 3187075) (lf 8707746011679214305340) (lf 1253401)) (node (lf 7583703081) (lf 102266258800686) (lf 7583703081) (lf 7583703081)) (node (lf 12396716473473078771784) (lf 9933086740) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2056437) (lf 7305757406889440149516) (lf 2056437) (lf 2056437))) (node (node (lf 103914386137229) (lf 1144021517937393688) (lf 103914386137229) (lf 103914386137229)) (node (lf 8120639529) (lf 8264852999531353325596) (lf 8120639529) (lf 8120639529)) (node (lf 16711852185) (lf 882808893070671932) (lf 16711852185) (lf 16711852185)) (node (lf 16846250171) (lf 8781496933888400261134) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10000375941) (lf 3195157) (lf 108861986488346) (lf 10000375941)) (node (lf 6778298403) (lf 1026926277485690944) (lf 6778298403) (lf 6778298403)) (node (lf 106115557171361) (lf 864790092018352180) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789605) (lf 8707556831907562078216) (lf 15369789605) (lf 15369789605))) (node (node (lf 5570207763) (lf 3408215) (lf 8191237164420267802660) (lf 5570207763)) (node (lf 499749) (lf 1144050654123114616) (lf 499749) (lf 499749)) (node (lf 745539) (lf 882803942651101196) (lf 745539) (lf 745539)) (node (lf 138554371817700) (lf 6051198665889813790732) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 88520954912905) (lf 13087522846) (lf 8707800059272789360708) (lf 88520954912905)) (node (lf 1532083) (lf 125356808634426) (lf 1532083) (lf 1532083)) (node (lf 5839151123) (lf 1071955127940530202) (lf 5839151123) (lf 5839151123)) (node (lf 8121131109) (lf 891789700623810572) (lf 8121131109) (lf 8121131109))) (node (node (lf 52231030431759) (lf 1035913685531148316) (lf 52231030431759) (lf 52231030431759)) (node (lf 138001394393243) (lf 8264925057125391384604) (lf 138001394393243) (lf 138001394393243)) (node (lf 8255135771) (lf 1071964475467087940) (lf 8255135771) (lf 8255135771)) (node (lf 2089087) (lf 8707863079980758712334) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134560903) (lf 3375401) (lf 90170691190816) (lf 10134560903)) (node (lf 6912548903) (lf 1144024269602144328) (lf 6912548903) (lf 6912548903)) (node (lf 55531042054213) (lf 1026930673720262728) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808365639) (lf 8191093033839028895752) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 46732801155093) (lf 3391845) (lf 130852890460196) (lf 46732801155093)) (node (lf 1433647) (lf 105563585773596) (lf 1433647) (lf 1433647)) (node (lf 1925259) (lf 1112518859728715788) (lf 1925259) (lf 1925259)) (node (lf 110621361578709332299202606) (lf 8707556834106585333772) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10404224882845128286226) (lf 14362435670) (lf 129755660517446) (lf 10404224882845128286226)) (node (lf 9002857885867424759956) (lf 139651399532616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295802005) (lf 1062947929088426016) (lf 14295802005) (lf 14295802005)) (node (lf 16443416757) (lf 5682263785514463297550) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606218043535) (lf 810740301231980584) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311901) (lf 9298113862040845713436) (lf 68723839311901) (lf 68723839311901)) (node (lf 52232909938719) (lf 1062963873282097232) (lf 52232909938719) (lf 52232909938719)) (node (lf 70927023841393) (lf 8191075026037589147668) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 114359142055956) (lf 1335429)) (node (lf 88521357631641) (lf 878307492533633076) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228341807) (lf 9372080982320913285148) (lf 4228341807) (lf 4228341807)) (node (lf 53332689952801) (lf 135805524770924) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 756688309476966532) (lf 3440961) (lf 108862389141536) (lf 756688309476966532)) (node (lf 89462576903014139050622984) (lf 123154631360608) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8486466154191170060422) (lf 806241099449761800) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16711753897) (lf 8191246156226359771144) (lf 16711753897) (lf 16711753897))) (node (node (lf 2080579607) (lf 3359091) (lf 8707800048277673082928) (lf 2080579607)) (node (lf 1071961176731410598) (lf 136350046027806) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027448519) (lf 999897533097164814) (lf 14027448519) (lf 14027448519)) (node (lf 70926083956785) (lf 8781388846397831544844) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 33537319477269) (lf 878300893584719896) (lf 15838740588) (lf 33537319477269)) (node (lf 2023591) (lf 139653278580836) (lf 2023591) (lf 2023591)) (node (lf 14430150809) (lf 1062947929356861476) (lf 14430150809) (lf 14430150809)) (node (lf 8523833435) (lf 7231862345302922264590) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 2483101701) (lf 3244301) (lf 90170288537626) (lf 2483101701)) (node (lf 2617548835) (lf 1008908580441292858) (lf 2617548835) (lf 2617548835)) (node (lf 35738221944865) (lf 8264979106917989695528) (lf 35738221944865) (lf 35738221944865)) (node (lf 15504007331) (lf 78074452492296) (lf 15504007331) (lf 15504007331))) (node (node (lf 1215997190170861574) (lf 3293515) (lf 7305703376888051138596) (lf 1215997190170861574)) (node (lf 12416589993) (lf 1117019160754192486) (lf 12416589993) (lf 12416589993)) (node (lf 13490512009) (lf 806222408020246540) (lf 13490512009) (lf 13490512009)) (node (lf 16040960235) (lf 5903597691702104670220) (lf 16040960235) (lf 16040960235))) (node (node (lf 31338296188949) (lf 3391869) (lf 114361826410556) (lf 31338296188949)) (node (lf 105564995961000) (lf 11677859886) (lf 105564995961000) (lf 105564995961000)) (node (lf 1513271053890756680) (lf 1062947928283119636) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2056439) (lf 7305793435686459179020) (lf 2056439) (lf 2056439))) (node (node (lf 846764701413228684) (lf 783712106397941788) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12416622745) (lf 9297870667660967264284) (lf 12416622745) (lf 12416622745)) (node (lf 16711753881) (lf 12617441340) (lf 16711753881) (lf 16711753881)) (node (lf 70926889492541) (lf 8781532962685419290638) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13221666949) (lf 3408153) (lf 8191291202118238208026) (lf 13221666949)) (node (lf 6778429477) (lf 1116998270033264704) (lf 6778429477) (lf 6778429477)) (node (lf 869299194305118384) (lf 1008911877164236864) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443613413) (lf 7231844327605877866504) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161191059) (lf 3539287) (lf 7674737337554715590692) (lf 14161191059)) (node (lf 892989) (lf 95667712540696) (lf 892989) (lf 892989)) (node (lf 1679555) (lf 936825693676134412) (lf 1679555) (lf 1679555)) (node (lf 138554371768524) (lf 81373255860236) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 10268876937) (lf 13087653934) (lf 130855037943876) (lf 10268876937)) (node (lf 33538661720085) (lf 109964048269376) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698602707) (lf 1112479278651703328) (lf 14698602707) (lf 14698602707)) (node (lf 8389566517) (lf 8781587004781436207116) (lf 8389566517) (lf 8389566517))) (node (node (lf 105014166282395) (lf 1135014318951071772) (lf 105014166282395) (lf 105014166282395)) (node (lf 1126003273486450842) (lf 9371729701549977747484) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14967070875) (lf 13289021510) (lf 14967070875) (lf 14967070875)) (node (lf 69826438225983) (lf 1062927585975828494) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 11208351879) (lf 3195179) (lf 7231916398394055458848) (lf 11208351879)) (node (lf 11342766243) (lf 116557561593940) (lf 11342766243) (lf 11342766243)) (node (lf 11953940565910645915652) (lf 1135030259722092640) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911075) (lf 7231916385199915925512) (lf 16040911075) (lf 16040911075))) (node (node (lf 83418980840616371656237074) (lf 3359079) (lf 999889285820432420) (lf 83418980840616371656237074)) (node (lf 34637904994319) (lf 123155772080156) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027432077) (lf 1112519959240359948) (lf 14027432077) (lf 14027432077)) (node (lf 140203773255855) (lf 6936696424625011425292) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 87421711769747) (lf 15301959780) (lf 8781650087062056714310) (lf 87421711769747)) (node (lf 974905) (lf 139652204838996) (lf 974905) (lf 974905)) (node (lf 52232641470535) (lf 1112519960582537248) (lf 52232641470535) (lf 52232641470535)) (node (lf 974951) (lf 81373390077966) (lf 974951) (lf 974951))) (node (node (lf 8191210140627843104918) (lf 963862688562855976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472891) (lf 9298122869240100470812) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424664186958) (lf 14898937907) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023808609) (lf 90169885884436) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 129752305074196) (lf 1335431)) (node (lf 123708011454623) (lf 1008905281906409524) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341855) (lf 9371729702649489375262) (lf 8523341855) (lf 8523341855)) (node (lf 12987084341976450596896) (lf 5903588682303826657288) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 900812294652502150) (lf 3195205) (lf 8191291205416773091360) (lf 900812294652502150)) (node (lf 92919941079177) (lf 1135030260728823904) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 1112497968739041288) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117019166727536808) (lf 114358336749576) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 10268893331) (lf 3539315) (lf 130853695766576) (lf 10268893331)) (node (lf 1071961176664227982) (lf 102265856147496) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966972615) (lf 806232304161914900) (lf 14966972615) (lf 14966972615)) (node (lf 958547) (lf 7305703363693911605260) (lf 958547) (lf 958547))) (node (node (lf 88521223397517) (lf 963853892469833752) (lf 1071978765695696990) (lf 88521223397517)) (node (lf 4362543157) (lf 17046683760) (lf 4362543157) (lf 4362543157)) (node (lf 16711868617) (lf 135800692932644) (lf 16711868617) (lf 16711868617)) (node (lf 114248139091603012690067514) (lf 7231916388498450808846) (lf 114248139091603012690067514) (lf 114248139091603012690067514)))) (node (node (node (lf 4630618117) (lf 3162383) (lf 8191147086930162090010) (lf 4630618117)) (node (lf 811043) (lf 1135014320964337722) (lf 811043) (lf 811043)) (node (lf 70922862469153) (lf 1116985074618597416) (lf 70922862469153) (lf 70922862469153)) (node (lf 55531981545509) (lf 6051198663690790535176) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 9961593105864873598982) (lf 3244369) (lf 8707655926492527198244) (lf 9961593105864873598982)) (node (lf 385059) (lf 136348770959472) (lf 385059) (lf 385059)) (node (lf 1646789) (lf 1112477078286237708) (lf 1646789) (lf 1646789)) (node (lf 16846282987) (lf 7305550241306580729868) (lf 16846282987) (lf 16846282987))) (node (node (lf 10330428896601853558792) (lf 3383707) (lf 12617515068) (lf 10330428896601853558792)) (node (lf 105564995961000) (lf 123157382692916) (lf 105564995961000) (lf 105564995961000)) (node (lf 123159329751244) (lf 882803943590625306) (lf 123159329751244) (lf 123159329751244)) (node (lf 2056403) (lf 8707745985290935238668) (lf 2056403) (lf 2056403))) (node (node (lf 18144022454287) (lf 864776899690758172) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711688377) (lf 7822176177757792567324) (lf 16711688377) (lf 16711688377)) (node (lf 1117010369560772760) (lf 1062952874139287612) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 139105067180221) (lf 8707754993589701623822) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1006706695) (lf 3244315) (lf 122056126218266) (lf 1006706695)) (node (lf 810740302977712260) (lf 1144021520621748288) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 869298094524989600) (lf 1135012667536048192) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16443547813) (lf 8707583853505326350344) (lf 16443547813) (lf 16443547813))) (node (node (lf 7748434236364146507923) (lf 3277151) (lf 891802894763343908) (lf 7748434236364146507923)) (node (lf 7315267621) (lf 123155503644696) (lf 7315267621) (lf 7315267621)) (node (lf 1695939) (lf 9395658764) (lf 1695939) (lf 1695939)) (node (lf 69826572574823) (lf 666609719254876172) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12416458905) (lf 13087752250) (lf 8781713136357328388164) (lf 12416458905)) (node (lf 103916265447573) (lf 138551351017536) (lf 103916265447573) (lf 103916265447573)) (node (lf 46734814781461) (lf 1112492472791433248) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114405) (lf 130851279847436) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014166282383) (lf 878300893987373086) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362575931) (lf 837755300114546716) (lf 4362575931) (lf 4362575931)) (node (lf 1826911) (lf 1062958375723958342) (lf 1826911) (lf 1826911)) (node (lf 140204578824383) (lf 84672327663636) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 7305658333200028598407) (lf 3391797) (lf 8707655924293503942688) (lf 7305658333200028598407)) (node (lf 11745419427) (lf 1135023667417153620) (lf 11745419427) (lf 11745419427)) (node (lf 8412670170696942895236) (lf 1135043453861691504) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 8191147077034557440008) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516339658901) (lf 3506535) (lf 7674728336952530599984) (lf 99516339658901)) (node (lf 4228243471) (lf 136349911810076) (lf 4228243471) (lf 4228243471)) (node (lf 1062963875027648652) (lf 135799082319884) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1144045712696787118) (lf 87970325725196) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 8043492070650799079562) (lf 1138800) (lf 122059750096976) (lf 8043492070650799079562)) (node (lf 1515699) (lf 136353804124246) (lf 1515699) (lf 1515699)) (node (lf 12618104419007622332438) (lf 882803944261713956) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023655) (lf 6493947546356924235790) (lf 2023655) (lf 2023655))) (node (node (lf 1318945) (lf 1116999921246863400) (lf 1318945) (lf 1318945)) (node (lf 106115557138589) (lf 9298167905236374257692) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202833862871) (lf 15839158380) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023611969) (lf 7305703368091958116372) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 286727) (lf 70926889525313) (lf 103364025614356) (lf 286727)) (node (lf 53328528793625) (lf 1035923581135798318) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401697948) (lf 1035913683719208988) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8265145767599913156766) (lf 16577839214) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 9740205152082650513412) (lf 3506487) (lf 7674728328156437577760) (lf 9740205152082650513412)) (node (lf 8486285992611741450374) (lf 117657073221718) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98530627489893313900199942) (lf 806221308240166920) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504023721) (lf 7305793433487435923464) (lf 15504023721) (lf 15504023721))) (node (node (lf 7822122132367603810436) (lf 3260783) (lf 7674737344151785357360) (lf 7822122132367603810436)) (node (lf 131403519221927) (lf 98966650126366) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465167) (lf 846775145766289422) (lf 5436465167) (lf 5436465167)) (node (lf 62129856946225) (lf 6493992581253686394892) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 18143888236565) (lf 16913031292) (lf 8781650092559614853200) (lf 18143888236565)) (node (lf 1564851) (lf 15033303136) (lf 1564851) (lf 1564851)) (node (lf 14967038103) (lf 1112503468176310308) (lf 14967038103) (lf 14967038103)) (node (lf 1693419988264583224) (lf 6051252710184853962766) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1335443) (lf 3178761) (lf 8781713109969049321492) (lf 1335443)) (node (lf 864779649745649816) (lf 1116991672963498036) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819325103) (lf 9371954882630858309662) (lf 12819325103) (lf 12819325103)) (node (lf 123709957996704) (lf 7674476113383164837896) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1155085) (lf 3162439) (lf 129753110380576) (lf 1155085)) (node (lf 101716705222821) (lf 125357412712548) (lf 101716705222821) (lf 101716705222821)) (node (lf 13490512069) (lf 9127780360) (lf 13490512069) (lf 13490512069)) (node (lf 8255283307) (lf 129751499767816) (lf 8255283307) (lf 8255283307))) (node (node (lf 10671546503) (lf 3449251) (lf 8781713125362212110384) (lf 10671546503)) (node (lf 62125695688745) (lf 11275206696) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040714383) (lf 891811142442729492) (lf 16040714383) (lf 16040714383)) (node (lf 811059) (lf 8781442889593360089100) (lf 811059) (lf 811059))) (node (node (lf 88521223348365) (lf 1116976279800709144) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362543129) (lf 6641539521041959993372) (lf 4362543129) (lf 4362543129)) (node (lf 15101239449) (lf 11812134960) (lf 15101239449) (lf 15101239449)) (node (lf 17114816747) (lf 7305757407988951777294) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 10000343173) (lf 3326223) (lf 8707745992987516633114) (lf 10000343173)) (node (lf 2751766563) (lf 963875882702389312) (lf 2751766563) (lf 2751766563)) (node (lf 106115691421857) (lf 900815590502498350) (lf 106115691421857) (lf 106115691421857)) (node (lf 13134604257418382426148) (lf 7674539163777948139528) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 7600842271574514024582) (lf 3391829) (lf 7305793448880598712356) (lf 7600842271574514024582)) (node (lf 499761) (lf 139651063988336) (lf 499761) (lf 499761)) (node (lf 14027399305) (lf 792710508217499660) (lf 14027399305) (lf 14027399305)) (node (lf 8389501029) (lf 8781289767206029213708) (lf 8389501029) (lf 8389501029))) (node (node (lf 88520954929289) (lf 10470121500) (lf 8781541999571487998020) (lf 88520954929289)) (node (lf 417827) (lf 109963645616186) (lf 417827) (lf 417827)) (node (lf 6107603027) (lf 999897533902471194) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 8191246158425383026700) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52228882915343) (lf 963877533110681628) (lf 52228882915343) (lf 52228882915343)) (node (lf 4094124059) (lf 7379481341585722294300) (lf 4094124059) (lf 4094124059)) (node (lf 8255168603) (lf 16577495108) (lf 8255168603) (lf 8255168603)) (node (lf 139105000063164) (lf 129751902421006) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 2617368583) (lf 3211553) (lf 6936714450018637217824) (lf 2617368583)) (node (lf 1026919682362613892) (lf 1117002668079775816) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1728707) (lf 963880278936961096) (lf 1728707) (lf 1728707)) (node (lf 134705543946405) (lf 7305649318299359805448) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 46732801122323) (lf 3490145) (lf 936838891037130788) (lf 46732801122323)) (node (lf 7315365925) (lf 95667980976156) (lf 7315365925) (lf 7315365925)) (node (lf 1925315) (lf 999897532962947084) (lf 1925315) (lf 1925315)) (node (lf 110621361578709332567834702) (lf 7674539165976971395084) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 32437673631771) (lf 13423370312) (lf 8781587036667273412678) (lf 32437673631771)) (node (lf 134702322458773) (lf 13422690376) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916741) (lf 12013797408) (lf 14295916741) (lf 14295916741)) (node (lf 16980549813) (lf 8781713105571002810380) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014032031887) (lf 86870747643934) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860061) (lf 8265096193911231774748) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001951) (lf 13960110160) (lf 53332690001951) (lf 53332690001951)) (node (lf 1148553160883421374) (lf 6936696429023057936404) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1106053) (lf 70926620958785) (lf 7674737328758622568468) (lf 1106053)) (node (lf 10625756967207516225564) (lf 1144009972192886830) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592303) (lf 1144000075715706908) (lf 4362592303) (lf 4362592303)) (node (lf 9371950412022486253726) (lf 1062971569863491678) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 110511187370119) (lf 3440955) (lf 8781532972581023940640) (lf 110511187370119)) (node (lf 26940786647049) (lf 1144031962425442390) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486466157489772093634) (lf 806229004821676040) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16711983305) (lf 882780302345797640) (lf 16711983305) (lf 16711983305))) (node (node (lf 7822230220957885309060) (lf 3441009) (lf 8781541988576371720240) (lf 7822230220957885309060)) (node (lf 131403384938639) (lf 123155906297886) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449862223) (lf 12013649934) (lf 7449862223) (lf 7449862223)) (node (lf 70926084186193) (lf 90169349013516) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 33537051025429) (lf 878287699444989976) (lf 130856782774366) (lf 33537051025429)) (node (lf 1564823) (lf 15301738596) (lf 1564823) (lf 1564823)) (node (lf 15101255893) (lf 16577232932) (lf 15101255893) (lf 15101255893)) (node (lf 2056315) (lf 87970459942926) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 3326217) (lf 7231844337501482516506) (lf 1089541)) (node (lf 1008911880453079192) (lf 1144021519816441908) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114325167) (lf 1144001175227334686) (lf 17114325167) (lf 17114325167)) (node (lf 15504023779) (lf 630578723212591112) (lf 15504023779) (lf 15504023779))) (node (node (lf 112159649513604) (lf 3162443) (lf 8781713116566119088160) (lf 112159649513604)) (node (lf 12416524453) (lf 1144039662764933220) (lf 12416524453) (lf 12416524453)) (node (lf 114912455614601) (lf 1071955126732570632) (lf 114912455614601) (lf 114912455614601)) (node (lf 909419) (lf 999873892657643528) (lf 909419) (lf 909419))) (node (node (lf 13745439023113) (lf 3219847) (lf 8781532987974186729532) (lf 13745439023113)) (node (lf 7583834161) (lf 105564793733166) (lf 7583834161) (lf 7583834161)) (node (lf 1513262256791076936) (lf 16577101844) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007267) (lf 103363488743436) (lf 2007267) (lf 2007267))) (node (node (lf 6936696433977169445004) (lf 711654512359882780) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8120639513) (lf 8412426952121298173980) (lf 8120639513) (lf 8120639513)) (node (lf 16711950537) (lf 891816092325429308) (lf 16711950537) (lf 16711950537)) (node (lf 9372081034554964132026) (lf 7305793436785970806798) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 11074117765) (lf 3227925) (lf 8191246166121964421146) (lf 11074117765)) (node (lf 3557105701) (lf 1035933476740448320) (lf 3557105701) (lf 3557105701)) (node (lf 106115557105825) (lf 1135006070466281524) (lf 106115557105825) (lf 106115557105825)) (node (lf 130307497681093) (lf 6051252706886319079432) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 82814444134824463330082835) (lf 3424599) (lf 8707745998485074772004) (lf 82814444134824463330082835)) (node (lf 303117) (lf 1144050657881211000) (lf 303117) (lf 303117)) (node (lf 876635) (lf 1112496869495832588) (lf 876635) (lf 876635)) (node (lf 130307833233612) (lf 6493920523659648335884) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 101715631349909) (lf 11275427880) (lf 8781587035567761784900) (lf 101715631349909)) (node (lf 1466531) (lf 12483166266) (lf 1466531) (lf 1466531)) (node (lf 14430150867) (lf 738678303241830432) (lf 14430150867) (lf 14430150867)) (node (lf 8121131093) (lf 114358605185036) (lf 8121131093) (lf 8121131093))) (node (node (lf 86441664369572614550798358) (lf 107212853608476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 138001528610971) (lf 8486285986010308657180) (lf 138001528610971) (lf 138001528610971)) (node (lf 12765696389844703002650) (lf 936857586157355078) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 70927023726687) (lf 8781650056275731136526) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 11208302727) (lf 3408169) (lf 8707601881097975398432) (lf 11208302727)) (node (lf 3154436131) (lf 963886877818667092) (lf 3154436131) (lf 3154436131)) (node (lf 11953940565910847266882) (lf 1135017065582559304) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 61029808136231) (lf 8707601867903835865096) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 46732801187861) (lf 3424613) (lf 11006902308) (lf 46732801187861)) (node (lf 3288719375) (lf 109961632350236) (lf 3288719375) (lf 3288719375)) (node (lf 8634058124478226382986) (lf 1071933684510515212) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 110621361574202983892762670) (lf 8781343810401557757964) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10404368998033204142098) (lf 14362894422) (lf 130855172161606) (lf 10404368998033204142098)) (node (lf 9002839869819446395028) (lf 123159530176596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416725) (lf 1062937480976498720) (lf 16443416725) (lf 16443416725)) (node (lf 9298276040562678857908) (lf 5903624714399380570126) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122608365592719) (lf 837761898996252712) (lf 122608365592719) (lf 122608365592719)) (node (lf 8389107765) (lf 8265105201110486532124) (lf 8389107765) (lf 8389107765)) (node (lf 69825364451359) (lf 1071971072536854608) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023841377) (lf 6936714443421567451156) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 8191291198819703324692) (lf 1597573)) (node (lf 106113677910173) (lf 900818890849321012) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228341791) (lf 756691606333358110) (lf 4228341791) (lf 4228341791)) (node (lf 70925010329633) (lf 130850474614894) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 900803497552822404) (lf 3473729) (lf 8707755003485306273824) (lf 900803497552822404)) (node (lf 10920724719606218145828) (lf 123158389456992) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8486466157489704943750) (lf 846775145363636232) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136354878750920) (lf 8707754990291166740488) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 5838675991) (lf 3391859) (lf 8781587024572645507120) (lf 5838675991)) (node (lf 1071953480082833550) (lf 138549069316126) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14966989007) (lf 1062947927880466446) (lf 14966989007) (lf 14966989007)) (node (lf 13577380161132323242032) (lf 738667313292935180) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 33537319477261) (lf 864774700667502616) (lf 15972958318) (lf 33537319477261)) (node (lf 2023575) (lf 15435956326) (lf 2023575) (lf 2023575)) (node (lf 15101255881) (lf 1062939679999754276) (lf 15101255881) (lf 15101255881)) (node (lf 8523833403) (lf 90169483231246) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630585349) (lf 3260685) (lf 7231916395095520575514) (lf 4630585349)) (node (lf 303139) (lf 102263910432826) (lf 303139) (lf 303139)) (node (lf 70922862567473) (lf 837761897184313384) (lf 70922862567473) (lf 70922862567473)) (node (lf 8634112179769926238370) (lf 8190993954647226564616) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1216014782356905990) (lf 3342667) (lf 7674638258362913259556) (lf 1216014782356905990)) (node (lf 11879653513) (lf 1135033563021803622) (lf 11879653513) (lf 11879653513)) (node (lf 14027399365) (lf 806225706555179020) (lf 14027399365) (lf 14027399365)) (node (lf 15906726115) (lf 6051171644292049518604) (lf 15906726115) (lf 15906726115))) (node (node (lf 31337759285257) (lf 3416479) (lf 122058407919676) (lf 31337759285257)) (node (lf 105564995961000) (lf 102266661453876) (lf 105564995961000) (lf 105564995961000)) (node (lf 1008921229322191048) (lf 1062930883906732052) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023651) (lf 7674728317161321299980) (lf 2023651) (lf 2023651))) (node (node (lf 846763051944411276) (lf 810733704162213916) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16711622837) (lf 9371657643955939688476) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867253227720) (lf 16577429564) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 114852675792889672658419772) (lf 882783600880680974) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13221798021) (lf 3490073) (lf 8707800036183045177370) (lf 13221798021)) (node (lf 125906229436579) (lf 1116999922857476160) (lf 125906229436579) (lf 125906229436579)) (node (lf 869299194305118368) (lf 9150593972437638709312) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906676933) (lf 7305631303900850290696) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403111059) (lf 3490139) (lf 108862657576996) (lf 10403111059)) (node (lf 892941) (lf 98966247473176) (lf 892941) (lf 892941)) (node (lf 1794253) (lf 936847138179645452) (lf 1794253) (lf 1794253)) (node (lf 1957999) (lf 8191020978444014092300) (lf 1957999) (lf 1957999))) (node (node (lf 12416393365) (lf 12080734260) (lf 13154385988) (lf 12416393365)) (node (lf 93091568025198314593337380) (lf 123158187999296) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 846764694902824992) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 936825696897597452) (lf 7852564565) (lf 7852564565))) (node (node (lf 122606352326811) (lf 1144000076588236828) (lf 122606352326811) (lf 122606352326811)) (node (lf 1126004372998078618) (lf 7379508363183486566428) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14698569883) (lf 13288529990) (lf 14698569883) (lf 14698569883)) (node (lf 115457138711704186634747966) (lf 5903651739295679725588) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13355835527) (lf 3244331) (lf 7674638256163890004000) (lf 13355835527)) (node (lf 11745435815) (lf 116561319690324) (lf 11745435815) (lf 11745435815)) (node (lf 8412670172896167502018) (lf 1144037459111051360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007367) (lf 7305703361494888349704) (lf 15504007367) (lf 15504007367))) (node (node (lf 83418980840616371656237060) (lf 3408231) (lf 8781713118765142343716) (lf 83418980840616371656237060)) (node (lf 61027123601455) (lf 125354795368476) (lf 61027123601455) (lf 61027123601455)) (node (lf 15906480325) (lf 76974404296716) (lf 15906480325) (lf 15906480325)) (node (lf 1144045712696983758) (lf 7231844329804901122060) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 102815008792731) (lf 15302418532) (lf 8781713137456840015942) (lf 102815008792731)) (node (lf 417831) (lf 123159664394326) (lf 417831) (lf 417831)) (node (lf 52232641372183) (lf 806241101328810020) (lf 52232641372183) (lf 52232641372183)) (node (lf 974935) (lf 8707529813608332689422) (lf 974935) (lf 974935))) (node (node (lf 8191210140627843104910) (lf 1008898684836642856) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103916399665309) (lf 9371909845535072895004) (lf 103916399665309) (lf 103916399665309)) (node (lf 105784551419033653416149022) (lf 14899634270) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023808577) (lf 8191093040436098662420) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 130851816718356) (lf 1597575)) (node (lf 106113677893785) (lf 1026919680415924276) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575611) (lf 9298023791147809767454) (lf 12953575611) (lf 12953575611)) (node (lf 15101321425) (lf 6051162634893771505672) (lf 15101321425) (lf 15101321425))) (node (node (lf 900812294652502148) (lf 3227973) (lf 8707800039481580060704) (lf 900812294652502148)) (node (lf 11342766245) (lf 1135030264486920288) (lf 11342766245) (lf 11342766245)) (node (lf 44535120453641) (lf 936847137911209992) (lf 44535120453641) (lf 44535120453641)) (node (lf 136354878521512) (lf 8191291192222633558024) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 10671562903) (lf 3252619) (lf 11812208688) (lf 10671562903)) (node (lf 1450033) (lf 105564391079976) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 806234503185203220) (lf 16040714439) (lf 16040714439)) (node (lf 958515) (lf 7674638245168773726220) (lf 958515) (lf 958515))) (node (node (lf 103914654638235) (lf 1008889885857701912) (lf 1071986462277091436) (lf 103914654638235)) (node (lf 3825639465) (lf 139654620758136) (lf 3825639465) (lf 3825639465)) (node (lf 14430052505) (lf 891811144321777712) (lf 14430052505) (lf 14430052505)) (node (lf 17114833147) (lf 7674638246268285353998) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2483200005) (lf 3211535) (lf 8781442897289941483546) (lf 2483200005)) (node (lf 11208532131) (lf 1144016569262653498) (lf 11208532131) (lf 11208532131)) (node (lf 96716463925156082222497824) (lf 1134999473396514856) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 64328745918533) (lf 7231790284410349322248) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 783713206178758790) (lf 3260753) (lf 7305757420083579682852) (lf 783713206178758790)) (node (lf 483375) (lf 136352529055856) (lf 483375) (lf 483375)) (node (lf 13490495625) (lf 806234502648332300) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 7674485122781442850828) (lf 1941613) (lf 1941613))) (node (node (lf 10330428900450345598984) (lf 3309953) (lf 7674737355146901635140) (lf 10330428900450345598984)) (node (lf 12886352040) (lf 12080513076) (lf 12886352040) (lf 12886352040)) (node (lf 123159329751240) (lf 891811142845382682) (lf 123159329751240) (lf 123159329751240)) (node (lf 2056371) (lf 8781532961585907662860) (lf 2056371) (lf 2056371))) (node (node (lf 52229017165851) (lf 900805696709787676) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416524441) (lf 8264898035527627112476) (lf 12416524441) (lf 12416524441)) (node (lf 1117015867253129368) (lf 1112518862949941308) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 139104664527037) (lf 8781541969884674048014) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1543577607) (lf 3277083) (lf 129752707727386) (lf 1543577607)) (node (lf 1026919682362613922) (lf 954873081494143048) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 565315) (lf 1144019866925006912) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 720650715760164872) (lf 15369543845) (lf 15369543845))) (node (node (lf 1220629) (lf 3318163) (lf 114360215797796) (lf 1220629)) (node (lf 4094042125) (lf 10201464856) (lf 4094042125) (lf 4094042125)) (node (lf 1794255) (lf 12013633548) (lf 1794255) (lf 1794255)) (node (lf 62129856897071) (lf 5903651734897633214476) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12416393353) (lf 12886040640) (lf 1062957272789778500) (lf 12416393353)) (node (lf 101716973625493) (lf 139650862661696) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 882803943993278496) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114389) (lf 9396289548) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606352326799) (lf 864777999202385950) (lf 122606352326799) (lf 122606352326799)) (node (lf 4094124085) (lf 9150422815860589019164) (lf 4094124085) (lf 4094124085)) (node (lf 53332690034775) (lf 1112518863621029958) (lf 53332690034775) (lf 53332690034775)) (node (lf 140203773386943) (lf 8191048004439824875540) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1122313) (lf 3506485) (lf 7231970441589584003104) (lf 1122313)) (node (lf 15503515811) (lf 1144030862913814612) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172895966150788) (lf 1144050653250650224) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143297191) (lf 8707655911099364409352) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 99516071190661) (lf 3539303) (lf 107763951239216) (lf 99516071190661)) (node (lf 7449468943) (lf 138548935098396) (lf 7449468943) (lf 7449468943)) (node (lf 1695823) (lf 806225706689396750) (lf 1695823) (lf 1695823)) (node (lf 1144045712428351662) (lf 8191075021639542636556) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 8043618172539944263818) (lf 1597552) (lf 129756331606096) (lf 8043618172539944263818)) (node (lf 1564857) (lf 138552827412566) (lf 1564857) (lf 1564857)) (node (lf 14967038163) (lf 1112496871106445348) (lf 14967038163) (lf 14967038163)) (node (lf 2023639) (lf 7231817309306648477710) (lf 2023639) (lf 2023639))) (node (node (lf 18144022470681) (lf 1135014319756378152) (lf 18144022470681) (lf 18144022470681)) (node (lf 139101174472885) (lf 9371954881531346681884) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862815) (lf 15838666860) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889590897) (lf 7674638249566820237332) (lf 70926889590897) (lf 70926889590897)))))))
set_option maxRecDepth 524288 in
private def p41409 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x278a93dc93d1241497e1d6877124bd49e64c2880312bd21c64898870a4db49b4198527781d648c293ac0a5014617fc0f95273814a0f5e1a687ab07ad26ee0ff924a936b0ebc3b883430ea249c44da89bb135e09ac20a811506f6220441289210f0d49c60749230a4df045c08a89e2a4db26143ff897c9583059c7ee49f7866227dc5608a49101a2a52934c895124b249c4924ac18662202c54ec80f14a1288e218857f0c0d27de19889f714462a544008ac094471ffc4058a9c93ef0cc493483d907fe27dc92c8a1d1016288a4fbc33113ee202c4fc526992e2202c40087f524d149ae01080110f3e1f143b28767021549a627684db158a2b043e3879f0d9e499e3b187c4a4cb1d9c92d5263a44e24aa1b8c34b06e1498605283d1869a0f4292fc2990f0e497643889131251496e1a583b106d9281615f8a04a4b30eb43b883430ea2093c92bc78706ae490449141f7884607c20f9c1f3071e07da92ac0a5014206c44e880ef2461494e2a288231192158a928c20d10cf20cc4978866a49f1d9c3e2524d8f3e1f12918c0a5014248c2925c0a501423bf47f5818d2065491e212845a87a3107c1e852458eda0ffc3e248d191a223ee48988fa922b209448a8728a487480c4295241926e21f291ec38306fe029405181f10c4207ea919c7ab0fc948be412888106f5486649e88f49c7704ec1bd91cf10a50cc6198894e9223244c4884c9fa45e3f82198c97d0662260464f8e3aa41720443fc8a5a9c77257c3fd8988993f327c2d989890ff225c264fd20b193d38e650782bf147d327e05280a1128226243fc87ed12e226142d285af12c6020464f82231c6310040da4c9f92d225040108011128e041c71d80eb0c420874718894a866325f427684db1c720cc44c089710f161a3c40289850f3e2b2636787c092f31cfc1cc4331a47a38e4198923312fa2b244b8880512f21e7c4c24979900a1e3490584250ef61f943f19241248e13b427186fb003200948fa8c9f24320c1c1cc85871282258c0408e9112f2120c4b652198046004422a8941130a258c1ff808112ae09741278e68993f486464f52418032138c012877b084a1f948fa87e30f161e3490584db00221a0c33a86f30cf611ec9209243248a491c6e78dc3249312744b152478a56258a922c4db0022009423d8c991936327c24d8962a487008400c8747073215fc0ed812aa4830ce422d4ac9a4161dec54c85bf134e170434f86a114ce20143b4854f0c5e14ac0408ac9193e1e7c3a3520b80320044905523fa4761bea91ec3311c7210943bd897d1302168408e87e50f3e25c44028984823b13ac27180a50146009401180190022181c08e821b03e138e691b8e38a47719ec1cc520d8ed60dba71cc0190022482c19889811c72109401080110f1a16942d784571c86041c4a0920d12d238ec4a34e43814a0284010801107fa042c0d84e398c4208741118981004200442d285af020e25044b189691296251c04080eb1c6302940518e311c86071c71c52398ef610bc3f287e70e7e0c1c1cc52378b66260290ec4c9242f056c04d4e758936326a198c97d246e48cc4be833f1302138c26d8025003200442d985a50b3248742d7895f08f212444b18331242e39e473b849b1ce948de4af881112e148d652a8811153148ce27184db245138ee0758e3aa4633f74917ced5245706247f54e3b814a028471c922b1c7548b62419012a457062470d5229898614ea913c82310ad48961a6877b0f561d1a911c0a11e6e0b5c8a651458142128424f8f3505ae4512910c3870e8d487e1a5836a86df0d2c1b7521d80320044907521b8f3e1f0290cc963242f02044a04a85950a11b4537521582aa026a909c2cf05a23c92908d0bd05ae3c1a907c4c9013148360408962a417132404d4e8789063a1a904c251052d481e47a893d10d948163fe8a50a40724f446552018f3e1f8a18cc0a123fe0b3c18c51ff9c4e388c24d8e248633028470f82d71cdd0c5e18b838d063131f611f828690a3242442847cb83aa07440c0834d07a61cd41cc436986960da23e3c7cb0e5a1f1a1eac34d0f4a0f52449c34d07a111761bd91cf1125116622e837f08b1316e62d8c7d0fe231fa8fec4250fc947ee02791b2a3f3069c8fbc0a1009a02b28fac585092147ce05084fb009e02ba44fc91f113d47c61c68454a35301448d4449388ca124a8f7c0a100a213e405751ed87720efc117411d823e047430384eb005947ae05180c2a3d3028c06080c30132025c094842d077e09ea8d9c0a12365479e1d8845690f3117c320804308e5207640e8878a3cb1ad427751e38ba21d1a8f0c5190a360c728efc6b50d9d21d64978874a3bb0be405c51db8a3614ea8ecc5d509dd475e021828f093a47560318086a3a7007400a91d1856e0262453c92d114d21ee1bd887b239f24f444051cd88420c728e5c2ed067147261548098a38f04cc10651c580d202e28e1c2b10131470627991bf8a3214ea8d7c4310f3e46ba8dec831237724b441e51b9828e0e628dbc92d10b146d642d892f107d46ce27a80ae8a83146c061453f8a7e134c2a048e791d2239a8d8c5450af546be3bd85ff0fc909ee3be827b073146b63ab86c3234946ae29380c6a35313e423d51a785061a028d2c62b0c8d0e761ce834304aa0fa41ab51a3856a0a8c1cc51a18c5619c23c1c7710f05) (q (ReplayFast.packedGroup 6 0x138c54a8abd101e0cc4528877b0f3e27361dc84250fc6115419989bd8d0e1bea4ddc9bd1376202c40789cd14a20ee422a8425066126ee26d84ed0d9e28ec5138aa913762af24e6c9bd136e202c51b8a5106663dba4dec4db09da1b3c51a8a1d152a2a4c4ddc25507be1b0c86149b7901a203c54a499b936e29244cd8aa0936f482c9028ac4936725c44c487f912f926be34886ce93371fec54a496d8df625a634386ce929f1dc43a791b10f0e49ec465492b8802115a440c29706f6473c43648578ece0dba38eca2d01de29fa198c9710fea2622088c11113ed07de26d8025002216542cf8478827f07dc918411182220cc405280a1027e08840d882210b4e037c07e871d0e9e1d4450c471d8e3a255c1a18771014a02843c38923104221f41ac83d903691c761d683a313d915e61a18358827f0cc408885a7027e27043a7859b138a151438e89b3075a1dc44cd42019042220209fc111066204fc1128fd712bd04fe38e81110b3616c42d38331027e15e442b820091eb1dec3cf87e090af136c271853a840308044b6801109b6009423c896912c6046c3b880a501461d3c2a28563118a2094465857d10ae24ac817849b20610806100895e8af3044419885a70b62166c91881550022136c012847911ea187c4a7894b0bfe26bc2bc8a470fee2a3a4d7ca7f0fee290a4a7c9d913e217fc3fb8a008af317742718019004a12444a585ff0af229ac3fb8a408af30eb42a2874f0ee2029405087871242248c41288211196231c2bc8565093a126c8ff8e470312396247ac0a5014607cc519413f8e3a04fc9184881918e158a429c0a5014223d44298ed703123f7a429c0a5014607140df8f6c827f04441dd813f0b4e004426d80250b6211e42cd84e30032124427580a50042055408683ff24c2115c21284230c1e214c4f989f513de28044ec81670be64114827849d1c95214e01080110222169c08683bb0ece0ffc22b8421084610941c8838d24c200942d8859b09c600642488331075a138c27687c50e7638e437e87f30d0229d450589e7146e2a1c558874f0dca046c2f98345110104fe38e81110b4e25a4198927906620444918894f0b36214c09f874f075a1dc4547854513371e1c2b18923131b24dc46348538222169c0aa801109b600942d884790b36138c00c8491084a49cc93a80a51296256c0b388531c911c76088871d128d24ae08d81c72361215e7c6849b1f151c760fb85a70022136c01285b108f2166c2718019092202840ad871d10a6063479c92491e89214e05290432492413238ec0a5014238a40c68e4883ef037c92580a5014226da088c98d13120cc4088813f8fd62612088c94113ee26ec0a083310ee20ebc09f8a63022207f410e89570ea2251c4a580e9022a26f409d411193ee26ec0a08947027e298c088927124ed04464dd813f14c604444fb81410b4627e40408a1724e226fa0a0c22310a504fe08889bb131a27dc198802100220504111813e828304444dd898d13ee0cc4010801110a604fe08385a313f20204502411186620ebc4dd89f70042004438e814110a6044406f8105020e04f41ff83b10b1e115c211926e822327dc4dd8331075e1c740a08853014a028c531813f027a044408a923103ee26ba09fc9f713760cc41d7871d0282214c05280a30142215c91e842303e2115c08883d9133604fc49589b78326061c774492ba4b226da42bc3af128e03a44ed811503fe04fa0a0c1fd044608740a0813f01be045453189af01d2276a38ec331075e1dc442b882312561c743a787868e3b26ec4e6871d10a6008400881071382298c9388a1894c70d2c1ff83b10ece0db238ec9cd10ae208c4958331075e26ec4c689f70f021dc43b285a30e3a1fcc3c387510d4228b41a583ff07620dac32c87c68e3b2b142c7871c90a702940508e308e3b215c411892b10a6209446583af0ee202940518a870f0e045c38e857b0bba17cc0f989e693f326341988a010fe627e24e6c9f7137608744c68331139a29fc3f98a74939b215c411892b10a6209446583af0ee2163c93787870e3a28c45628a87139a279a518c7f31311281653587f314c527362f9857a937b215c411892b0f0d26ee4af898d06621fdc4c44991814a02840108011020e042c20181b4931b0cc44fb926d014a028450286211fae26344c889f1084a266c9358457036a0ec44d9927113d9266e4c88021002210041ff89b313da0414938498d866227dc9368a050c4217fc2ee85fd1fae26345198997136a266c93549b5814a02840d889bb1379266e4cb80a50142266c509840307f20d844de8a3103fe059c76f82cf2059266e1ec9258931b1e7c4c6926f136926363cf8425014a02844e6926b08ae06d43e283b1131a1d944c9923101de266a4e6c3d907fe49644c949b5936a1d9492287c507b249644ab49b58f3e1dec21287e30dae49cc1d68021002249f420083ff020e49dc4da83430ea249c43798881139949f6212879f0ee20294050926b08ae06d43e283b10e921e1c4908825119649dc93889c1236227124dac0a1014a06c41ff89b524ef286493b89b69faf20344be4a058f3e1dec8fe87e5085610bc502880d146e3dbe15f8a0a940b28145184a3393be20344f348f5814a028c7b78fed038e3f5a440c77104da1e1c49088251102232c47a837b0ce21c942bd8a33082e) (ReplayFast.packedGroup 6 0x2244452471d9156247c42046e191b224b445c4561a37a02da2a1c94b040a250200cc01100320f860aa809686d724f444543318ee21e2218cc11b129d00962a28200804325f418c811109da138c26d80a3066200842d28765004a0daa0a0c421136500963bd879f084a1f044d9896d24010086088833107720c640a08021002200943bd879f084a47f4310845707fe043409f8946804b0444012869106d728c44c043598c1e189a012c11106620ee418c814109b60094010801108fe150c3f989d714fe2ab41ac85b1044a281423683e1021a0d2c3b383ff06d60aac22c43e1814a0284531871d07ab3fa476881891fb10d6653f874f13ae1dc405280210022041c4d58a63075e03ac51687870686248c410887d06b20f641f083d5147d150e0a084ed09d6138c05180210022208c0dd88250dee21fc2b0810714c61b8434a85990c1e231c4298a7114fe297c2a18a6e918f138c27686f70282272c4df89d70a862712429c0a51196214c3128957118e3f6c3848fe0918f071c4634957a04a1c2480b48cb81d603bc4c948c781463dd2370c0210022041c05280a3159a29e44e889a712ae1b840758fe11ef2071c8124825804a136c008847f0282029405180210d161a3453c8aa913a2299c2368825020e269c4ab80eb20163f640e38f72904b2b340dd84eb09c60294050859b044a2a2c30785f3208a3cec0c4908a9047029405188230d1627a410e842303e607c408f89569047009426d801108fe050427684e30146008437b856110fe041c53188c7141e26ac5168a7f155a2ae436f80ed10462092463c1410042004443f810714c6138c00c86e1104a126424986970b32231c2a18a1f154a29c44d080ed2459231e0108011020e009426d847f133a27145378a8501d64032370c6e10dba281a43fc5b30b621a5a412c141014a028c0108011020e298c41285af13d2255c10e81f2904b00840088107014a028450b8a5f137e27844cc80ed043a327a2a1c4e3004a00642b9849709b6004423f81410042126434b85b3020e298c41284830dba150a412ca07144229cc4d186e101da208e236900c8ac30ccc18b4543814a02847a5914720a2404c236818d13810cc61988319022213b427184db004a0064008854313be46bc52d87f314aa1a5434585a50b321a44520849108f2293c37b8a43148e293424186dd08da451a2a1c3310632044427684eb09c6136c0128019002206ec2a18a550d2a1a2c2d285990d2229042488479149e290c5238825149a120c52d860f08da17cc8a1454386620c6408884ed09b61fcc52d877b0f3e150c3b287c10ac218844b488228ac3163c52384e3003200942d184911482169c4cb87650f8213b426d89b50ad21b3c34386590c92293c3a3848310fd150e3cf877b09da13ac26d80250042290c2a18a470ab2046c2b085dd129e0e8c50987670f821b3c1a585978c921d1a2b0ca430a86291c2a28025004213ac2ac874f0ee2208c46586870d1a1d9c5268a41142611b41d187870ac2248a2a1c74f0f3e1dec3b885970b3617f452089970fca23d441183af071e19e434387870b1a2934491854308da158641088c70ac10e7608d85450af90cc618c8111101a0e741984957814a0284310899112ad0e763cf877b09d6138c05280a1004a008400c839d0ec61a44343869314ce2ad424988230c4217f43e08a8b0cb21924241887f0e8e15642b48957827e26ba43fc0a11b020b3c668439d8f3e0294050839d0b5e168c2d8868d14f2269c411862112ae26440d8876724aa49da411c79f0ef613b427189d8873b13b427184db004a0064412868b14ce0e748fa867911e90e76554879f13361cc43a487650ece29e4513846d073a1dec2fe87e5071e16321ceca79151615141ce887f104623242b049af836227424cdc79f12af13b426d8ac891971e7c3bd87e511ea0e1c33a8746904b1e7c34b875b135e1f02198c7fb101a0c6408884ed09c6136c012801900222b3434a868b0b6616942cc869108f629ac24986f7157226ac53f8a8f155a1dd431587570a8a120c08b846d0afa451c4658703104a23ac32243198662266c00c84e302220cc44db87790eb61a543458493004a13b401186910c6e136c008847b1402028c4ed86fb085e09dc18982ab056e1b3c4be83191482204453043198632451491189f9093a0b4486a43318222255c34889ef157a26f419849ef8222255c34889bd066227ca4dec4ed09c6028c3bd8425240226f44d9c27706660c4a4abc97d13660ffc1fa83d912ae26044058a35143a2a4c1a2875113dd280627184db098614da4fcc0a11ea627de16790e292af04444d984db09da1b3c1ff84e30d2a14dc4ab49758e2a1c44385918a92af0044011826512ae25d44b182550d8625c429590e293eb056c04b49f3959a1fe454c49ed86861d444f649f18b0a181a4f7c25513db1dc41d1925693cf054408249db8f3e1f8c910879f09d6138c47a8a230fc526ee39e87c4936704444d9834b07661d9c1b5825909da136c36787c69367044427684db137626cc3ad879f135e1f0a4ecc7e511ea273621786fa937726044ec80230022273413289ba93b3008c00889bb13b209924dbc9b7152a2a7455e49b7a46a26dc4058a48937702941ea8111137627644c089cd822213b42718331136e202c3bd879f139a29224ecc11109da))) (q (ReplayFast.packedGroup 6 0xd5e230848886870d0c1ab448788c2121a489c34d1395242647789de91e3149451d48ef8a02276a474c51f12d1206e493881a9123249c477481f9122207a423c891108d221e4978886902f24bc40b45cf91d2173a469c8e911a5232647488c891db244c47848df926e245a46cc9371269235e49b88ec911b24dc44640cf927a033a45ac8df127d1e76484879c9033247c40c48ab923e22aa441c92d110520564968814916724b446c479d92621e72394c91d0e5122c648d8728915f246439445cf91ae173a268c8b309a1221e45884d0910b22d42684883915e13421bdc88706f52126442837a9037220c1bd40cf9092033a006c81b0019205e40b800c903f207c00648199032003240ac81500193f5e0ce80ad09ae05f27c6c50d23893df6025847a928f118c4a34f798ef64802306c4630c193dce3bd91fc82ff02940bf417b814a05ea0c0c0a50301060e0528182892f119424b448f88ca123a05fc0a3017d3dbe05191aa818f028c06347e18ef61f823f4c77b0fd11f8e3bd87e282fb02940be455988ce1562055c0a1015511e623184788fcf1dec3f340dd86a203721b6c34b06d93db63be91a68d031df4340449588ca1252248c465092118de234863688ef118c23b447f88c611fa23ec46308f911ee231847a84870d3c12140c1814603022a0c0a30a8102be05080ae815b0284056458d8efe1632061c52701853b7e28d89b69c97118c8d44907920e237648488dc9c870e640a7835f020938e643e88289c630aac1304db78a3e13ba64fc51d13e12b361828c7c95930c141cc490b91be242a562c64b0cb61d1a55ec7cf0dd52ae62938ab5861a1bea53fc14d14fd2ac62288a9294c313245304aad80a60982554c06908c220a441f88a9010a021c05b80b9090e045c20d826b150d2a96414883f010a02dc09681bb04512a4e0368a92953b1124185833c953318e41448a958cd61a6a549c06f073129fe53f810695171a943754a8793320214542c3ab110129fe00d809494f3481c14b4a75893600f4537853094e700c4539482f912220ba539ca6f14cd29c62b9812d0b7129be45d8a6b906602a2533c49f0a6129860ad809f856e027604e800f013d297e031899884cf0abc1cc425f84ce005412f40c3814601d418780c294b7078c1cc49df93be142428591869133132404b42b985720e62444c37b1132222242dc92f10b52956492878294a31a8434f862f0d01293e02482b104cd293623184f108f128ee05185d503d228ea524cf2f148f42040c49040948720a4419c92f106529066d98db7073128fe231805708f526ce05289b2947705f400d80c0946f1ea43f24a35898e14fa519c10b036d28c627a80b1814202c2516ca2d032e062c7744a2d9dfa06448194a2789ea14f2511cb5f16ae1fd45ad4a218f6a3f2a42cc85901e624b44254a1f8cbe098a47cc92711f128762a78746943304b40784917922e1ca250bc04d0342034c0864a13823e10b40f8484d886e428a046c1bb0189022e497884c80030234000808a941f130c29f484f923e213a505c0cb02e5281e49288e4919f249c46743d3869a0f4a432c859125a2192502c06b23d528060358045013121ae448886a93f313bc4f9c6bd0d761d1a062c0a3018927be21a820e93d3003c00e826093c3118c02584bf08f5277e4ed91670a1e458a4edc5050a0645d24ecc02909dd275e096810693a31d943a349cb8f4a0f4a4e2c4690e8d27061af810a8997132c44e483b912220ea4dfc12d010921a64848868936b02844da49bd88c613e4028865f08f526de05189b580d603024d9c0d30baa05f24d7c77f0ef6183a4d5c4d709a6269e3bf877b0c09268e26c84d3134319e437d499d831a22724cdc2d71e8926660188086932f136c26980c090bf242442f499385060c524c4c56d020d261626a84db12db0d441a7802c92d319e42538492904300f441049638072064c054495f83b207741cc495b84da4682481c8df1205183602b847c8c13183426f860892a71384274860692971dec21592328fcb1dec3f24947809612fc23e4941869603f41da836c9203021441ec83d125a209a45bc1510461214e45b84d0905721f445d45438a5e07de41d88911185044648f882a804324bc4804019a23e00640108984803300640888a00803304440fe80a5014625c42a1885300322504103894b12da108c22981f107e60e4c4ad8313057e254a00cc94710a6150c08880a103fa029408e859f03ee258c0d88019222243fc4abc4a11cf5047627584e3023a1094302494783fa029405181f312ae252a429c969128d150e088897112be202488f41118a86257c4c4895710a607f427584e30222116c212860f132625a422c89470b1e390a4c9c85309d626244ab84e303fa044422d84251323166c3074111a23e0ee4088498990a6252a4c0c2b104b925a605280a112d240ea1e4c34502ce0f224bec3450791214e0fe854310a6257a4b6c0a501460e0c1bf81f090a7029405188528a8707f488f87f10a8649d44c445438a86252a4b4c1891e4124ee49e893a8a87447c40181bb246e150a4abc0a50146255c81e81bd1f45255e05280a3037e07147be48cb8b92071c0b748c7871e116a44ec0cb02dd222e001816e90ff20fc43ec92f1139214e211845b070607c2412c8310151208e8db8830904302a423887899076) (q (ReplayFast.packedGroup 6 0x4de244cc15511314e061448338a6ff18e48ef52b38a164aca9becac926f707b40605379a3ae190471c537790fa11ca9bac62f0e8d193e2e985d10c9d4dce02684f926094dc62e984eea6df01a428680b6a6db162424849d7806e11c4042855b13ad4dae264809ca50313049405305897a4c129a4c56d269126d64da842d140927e628f89f8a6d30be405d52e383024b8c0be492f896614840388493125e12429b3c07108ca12cc48c534380e24d0a8eec51323b94d968dd9360a6c70e8c3c2536185fe3e329afc00f11d94d7611b8816a6b712c4159535980ee23b623288eca6af032c991442b8f5610ac3f153558852060222ec45d0881193e32786610e8d4d4e4858844a6a30174265534f8066017496e8829104e216c8dd84caa69b14349a5c1bd20194d262528478a3d3118403481bd102e47a2006c85f00194d1e0418353051209729a2c27f0c6a090a9a1c4b505654d060dd902e85730a9415c533f82be052c1cc533d9066258a564c0c1159247aa99dc3b506d94ce621383d2a66f1abc4295335818e4cce0f681ef07312b262168ac8a663012403591c8a65f034c0c047ad89de06043d683d2a65b20a4419902c8c9711e423d864b24954cae1cc878d0d414ca612b802ca64f197c306532586fe07d2991c1bf264317240b7531f88660cda948c19325224b724e0c15713814c7618880c4a63701cc03a8398a5c313dc970531980ae135c2ec85d70ca611fa52dc1e714b54c5e0c081e712254c562e585cd0ac6232646488b0a6274b0c277531184da29e448f48cd8a8a15ec2b1898d11994c3e27b91b0a61b1d843c6921ea617277c307530980aa4c1e27b93058ada11e2432c86504194c0e0a98a92a60300741314299a45e21b414c51c593e6471297fc157028a0e6297ec88911a936de2328db6a5f706ec05b52f9a5e24bde10692f590d2210a90ac04724294bce03d8398a5e3144497844cb837a132c05b52f1838a02da977c57f0ab14bb6034850d037a0624975c0b7237a02a2974c2ff01754b9e35a91c5814a4712972c18125c710a448952e18cca477a96fc05d01091e263c480a8a5bb04cc04242b38a3e0aca96dc6571c954b6602280aca5af19e434d52d589f64b4e02780ac9b6f1ad46db52d189f602c2967c851106d4b3633e8494a50313dc940520b8092482a965cb3b049e2c82964c511038e02ea963c1050eda041a4dbc1df0a4a26da962c5270186257c4db50258a4e40923c4c78908e54b0e35c92c18d6e1d1a95fc0cb031a232a95ec35725770bb433586faa57318e423952b7910e236a95ac46309ee13ba959c6af110d4ac61288086a55f0a24043498980aa2622950c4f725414ab617692ab8d6a2682954d147107a020a946c51125194a9e12086770c6d4a9606a8558a547009c13052a18cca28fa556caad06d94a7e1ab810f8e3a3e32084c10f0026042294ec1d3018d4a6e2eb8746a5333f7c18680c303ba07644af91a308a20cf294bc62b04da19c43ab88f711ae191a8a1c1d322854a56155929380a60984013810693a3109c48945518aa22742947d28f01514a4652180a8a51f20d40888084a51b071c05b528b90624a268dd9276a50f15442e98746a50b46f47c652078096481a941c2a101294a0632b8f7ca4ff195c25e8e4a93a31e8c4e8527d894e11ea32ac0570cca11fa2cbc6550b2d49ee21787e291db12c448c48af8c8e23b445752798b92214a93bc5131fb149d626988fb89c21b3a424c8fb109149ce02a865724d949c61848398a4df03040398398a4db15b423f526b897a11ea8a3c513228d134642f84d0a4c314943055257a456495635c86b72497159c2b58746956301241548339153a0cfc1838ab1237305648dc5249914a20ec0545245893227d291ec03d093a297c91bc25108e548d632c8260a467196436751b1809615b48d852318eca1f12916c12d0ab603ca915c4f70cae1b3a911c04d0219488602780aaa4170ac404a45538aa60372903c4a900e2025a902c3992403048c093802ca3fb46ec05b51f585120cf28f4c83f016d476600d8096a39f19e424751c58a4647628d8c4bf08f146ae038802ca353161424751a78d52221a71cce3908e546860ad809ca2eb13e402880aca28f01748ee500b8482402a8a2c8df11ed450e0cd902ea187188430344898ae61222845c23f0059414633d86fa94cf066c53346538ca6199c3a3504f83962222721c0531c85411648586e8a06301241548094a05f034c0be502d806202a2812c30d23d5404e35488829343147c4d0500d80ba02da558cab10129053e0a1814f0731402e3268fe98cea18da7efc30d1fb7149c0624fd980ba0bfc05c4a8780ba02e2539c52100ee031a533c0d3020d28ee17780ba93bf1eac21583d293b70be47c649cb838e232c00280b692d3009c082495b8d4a0be4375493f8962124a159c67909250a8615082b3073124f62908077018124de1778f8c926b0bbc05c493180622a1a3e5c0a50f9524be03591e8925b140453949278a02299a1cec7770739247e3ba895a923b0b14909491b831a48aa48cc51d23e9245e3ba91a08ce71dd433946718eea19c2238c45f08e111d622f847488df117c237447388be11ca2bdc7770af51f663bb91b08f0b1dc43c247878ee21e1a2bec7770af91f5e3b987d889171dcc3eb448988c2122a242c4610909) (ReplayFast.packedGroup 6 0xefc1cc5519808a5392a8bc29f0cfa31f2a8ac0770059544e1ad82af04b954460d091f6aa1f24d4a24d1bb289151a62889468aa1b13d48fc54f180c6127ca78550b8c4a14e2a78d4f1124d0da61da8368a96b04cca5a54dd80ee2304a6e890b099e1b9a8d4c51d235153e6a7c80b8aa1301c404c5365a6ca22e2a83c52115915416273802caa070c349f2539da73a14b2a80c065038202daa7fc155013947f68fe8084a9fb1f1c5b5512d9e7a0b4c896538f81864e3aa7dc7cf16d953e6422890b0dd553de28a84af00e2124aa7ac1dd234553ce283805d0a6253c69cc8086a9df127c493939914bd53b60358540a9d701148d954e981ae07440be54e787660da2a72c1ab0155538e1b0825ca9c301dc15954df8d5e526a331c6630ca21d1aa6ec521118222e448588b30bf217d40dd8573018e125c176866b0dd9536e0ef8585018e125c30482ed0cd61f3437654d98a0614caa6bc2ff28994566282850322b14efe28093bea777135c9dd54d5809611f2339c62b0ce5534e0e2945a8387070c80654d18a0a1c1429949d9814a17641e689d8a99f1434a6054cd89e614ea538c835022220c445380630a1602145388486947f13c451f54cb8a0a14c2a64c6a50d5a22baa63c65909f6477a95ec0692376229c95e80b8a98b098412f824106c61d1aa3cc61f28f1530e01b84a108e126d650289b5281d451601e84708d4f18ac3539145122d530645391bb00d2501405b94bf8ae65072a5ec05d27fe09444cc54bb80c60d5aa5cc6590d9952de06d8558a96b0a3c00054b383be24f248cc465094a2462a58c823015152be03b94ad88ca2462a55c44b066d52a622582a7067d529e2538a3ea94b129c95054a3874a0842a50c11b0fb14b3603d92cca5e701e4979549f89f211e2a4ec4310305526e3e786e6a933084c4338962a92f017428393b3a7660212a44c4ab29115256031849d0109524e2858486a9230aac12f548f804e0054085548d852e522e92e8786a91316142db54878a8a158a2a1c5430151521638a8534a9070174283900d107a5142a40c18927f151fe03b85210921473e28f91cea8fb0eec22b48d78f0e235c49149d993b20602a3dc4a10a5d4c060079300a8f3145c29c54778a0a1c34298547580a6042ca39c02704c551c622c83c2a8df0f7459c546d8a1a5012a35c5070a5d51a60e3900ca8cf2bbc578846d15ed51965b18b6f08da2e0aa31c74f0f0951862ff945f88621f9a23fc65308fd517659f8b5907b62d3a23fc05708fd516e02e91fd010d516633c86fb0626515e03b893ea8ab047c0fd5453806e38e4a2854478202511aa28c4a1006e0212a27c50701715136283890180ba240405c544b9a0a0174649522386960d449115449917214c24e5d1b7237614444e5485f90be22fa3c4c03d0f11511e3b6836ea88b017405a54439276238aa20c507017550fe034850d017950f62838530a87720ac2985439808211c29b1c75126c50dae1b58932a86f1404298543589d2137ca19c77d0ef61bdaa18c05d010d50be03c8492a85b014c082542b8e264f7aa14d1bb1f19509e9649425a36a232a822c0530212041c1a59044a8472a4c04d54218d4a1414441456180ba1582a0fc1bb0ae617eaa0ec1bb0c0d506e0228096a833164c248541780d20d5aa0ac42d0629504e27a80aca69f061c9a7541189ea14eaa07c097013209dc99f540d808a4fd2a05c51b0a7150263e785f8a80f113c19d540580d2121a941d1b92505500e27d91f6a80307dc29953ff8062017454380b71332021420d8115064209ac498435d86ba04129fec063090d4fee4158470a7f300f405453518266061c06580f3109646ec8db9350a7ef0a244cc53f589f602ba36ac4b30136168424846cd8d9a136436a53f38f3e17f47b953f18baa05fa13ec02d12da09f41cc47a38f421e8c277530780aa129498353ef801e007413253ed8622077406253eb893614ba9f4c7510f0d4f9e11183fd08ad4f9603b852123d54f8e2788f7c9283100c4a053e18e26249a9efc5070a624e7c05c53dd8d6a1b429edc79f0fc94f662798536a707071c2e49383016d4f5e9c98926a7ab1f3c63b53d38ab24b029e8c61922794f3e2ac92c2a79b013c05753cb8e2e243c47c88cf0ce21c942bd495389c2254c30284310fc54f2609888cca78f205c9e2c237047b08f411d93b8a7874ebc13053c1a28a247a9aad355205d4ee614b93b90c8d4efe0319291006e117c41488a911760214243852f0262185410480a9104220d4466889f0eae11ca9dec1df045d4eee27486cea773235c43752dd80664b729dbc5d5276b068481753b3a73214ba0a4c15d02920e628fed1fd104d4a5632c9294a7631de434c53af8466205a960c6d50d9e1e8496046b18d6219c29d6ca6304bd4eae155833ea753206441a53a78cae477a9d2c52503be03029d1c2ed01894e868fe88b8a73f211c461539d910622e28f4c0cb23d14e6e0de80b6a73320bc4614fef859e3fba9cbc063252300c494853959226060a9c9c8ab11794e460ef8fdea4c3077c930538f9fbe0c344af8451054e0cd297ed2fd0af54e3628881c5017527e623289f8a71746ec05d53898baa07e29c3c87d08e14e1635a86fca707211c429487f806e143424e900d10fe11ca4d9c1e9136541160688398910b4114442417389a205ca9bcc49d006e)))) (q (q (ReplayFast.packedGroup 6 0xce403994f4824f0c34adb92ef0d6a149c37e81270e7e1f92068c07303da161c06881450255582e3be8496903b134c40e56098a164ff2b03c2d31d054c5e0699317205d5816aec9560ac07140cb00c5c9110557fe09992dd000a03c2afec2a724dd57ee282850122dd57e6292806b26f957de2e481bf02e157d603591d1808e4742af9c351069a0602af8c6150c324642af7c0c103c62b22af6c53f0b660272af5c49b0a6150de24d9436abd314940f480c0abcf006c06055e5855a0252a05c6252815573606981a300a60d84086529b8bb24a6aa6cc61529b120ae2388373905614d20b6d5cd02da0dcc6865401a80202a2af1c5810e8d56de29281df01894ec600b802b04b949be1ad825e9af3034c0c146d389a613843694b1d8ed6487a393c95f24dd1c7e3bf812907310dde3be93b086e756dc18f837306ee1c7c39383450d7e2c74adb82d31af12c76122865905561b3419c830912262c749dc8b4cab6f574cadb55d78e1253c2ae9c65927560aac36683ff04bd049e18685270d6a50cc81286fd067203140938431234535e61678d78aba319e455c4abd8a1e2af2ae2c44b067d54de28d9521898e5332a6fc7cf17392d0e01e849b2bb250da372cb2b0dca2d0aa69c36104bd4e0e2889382a3d314348f4464b897a192a265c18709951bd647a86f4a93f1444a6954898a1e537aa29c4a128a5256e383895aa88f131c8e854058a1a5012a0bc61f29114d460199350a7cf0ec49f340cf8692033a9f6c4c723a5128e27884a28dff108c37f53e98a1a505a9a4c4192a414c1602a9304a6830e8c9f452ef8a4e4fb2805c5d125dd382602a934882070ff40814df587fe54da6f2c051293d35961da944692831d9c4a048778d76402a40ec4e10da105b6ae695d302da574401e845f06920d1c651805d102a20649d48827113621dcae282cf09e636246f282ab04be530ca28836101d634a20b6d5cd1c121ad4701851309d21a8cae882b72bbe00f422f8345068e359417f816d2bae0b0c6a08069103a374c41c8845096a4fe405d93411be9382670495d38cb256de1678d889c13574415b95df1aca1b3c2798de51c121864ae98507007a117c1a4834700d256dc9f555e1abb214c2aefc44f067d05b61a48345031205b2aeec815104e021a556caad04bd576e03884af239157664158472abaf0d241a38819108202e2aeac4ad2b911b5634d86a10daa1a02ae9cdd300e212d490a8df4a68306149a055d185a636c2ae7c42128f957161a283470d9e477c35195c51c05572e08f81f8ab7b145c311959282db06f49fc882302d937d669495cb2b9e141c6b293670326258c6fa8831106e20cc30a81c5237621a445d85330176083c1768433065256f46d155cf94c257361648da2ab973794ae4c51529990c6e210831aab8f0ac404e55c585fe0b0aae1c819108157060aa809e9133011c44c435d82ae0d729d4c349068e00f49d493f8939b273437b552d809254b2a95c4c7013e0adca95853eab7f226c23955bd856e0cdaa71c05329c556ee22f8820ab73141c22f8349068e017425080370a6256de40f88c2ab6b04cc0784f7d89523df29f1c4bb27c54b3e96780f0ab67018ca2855b18a02127ca5d55af905614b20eac19f079607540bd55ad83ae17540cf817cab571ad437d51c980924722244c66b0912181aad4c6810d354ba628391bb25d1569e99f809a93eb01ac4fa55a583ba0ae2ad1c04b09824742ad0c8bb0a59567e28a8490ab3b1474277559b893621e2accc17d09be0302acbc4c3299956561768a86ab2713cc29e4aa580ba2a92ac8c0f90059563e8d1833eab1b016c476558b8b0a12c48e7558980ee4d6aab0c5032ac1561e02e92f0ab0b40bc21487ac938b119c4e255838a3214daac0c1bb01814d5e0c39356aaff12f44de557d834226caabdc06325b955e614794f089471454251853aaaef3f5c413557580ee2462ab9c5050e0a14c251fc4b9147d4e061769380947f197c51f55718b1e123a936c05524d955be02884f7097255aaab6c62527b155ae32b847aaad313dc25295678cae11da32ac4f70ca9559602584a908f1558e44d88a5113e46ec41788bd0172021c1938530aac318542975405893a501299bc45f266d557e2c285b8aabb144405b555b8a2e14f2aacc6250a7d555e25d955589e246faaa9c06b2049554609692f9838a4be276fc06b1dbe503ca7646ff843651f237cc6ff09c21be2aa7c4fb015905ce1e386af02e55536069817aa117119403d908aaa97161c30346f58fce252c21284088de31bc437a84ee8f731e4c3dc5549831a3d6a524ca2d1491551e2f394a0aa8b1db4080933aaa870eb43c25541885a0c7252aca55127154fe49287849267480c499553d8c4a14f2a9dc5ad020954e63aa8578aa6f0ec4a9ac767243d54ce07e81aeaa630b447804a13814a028c509552f85ae41ba011c023002254b61548260aa57089419f55299ed20b4478b5527885e1f9a3ebc7910fad549628385618ac240b2a91c8d9124553e628994f8aa431e5c3eb532d806201749968086aa3f0ecc3b5825906dd547625682b290370194033881aa57b108c22b525b876e0db27ebc50d2579040e3b6810324b5278e2f285e913c525c64b989710059265e0e9819d1fae02b400d8996aa3712ac29f540f885a503a1f0c04707c1238642388e0877f) (q (ReplayFast.packedGroup 6 0x12c48b64ecf917621f4a61803708e61d5c45e81111172229c36b8245198656248bc4e21917621f4a61803708e618e42ad882b2039332e45d887d298600dc2398757117a044445c88a70dae09146618cc9ab1645b2663c8bd022204cc96e95b300b64d6c8b64cc38a02018ca5d8087051a37b265ec04f2ccd23262a288c9290d32e6ac48e9299130b2c75348bf90ee1d1a415c04f035a0d843e9c10d004e09923d9c0e310291e760d0932e873724bc64e839b1b42322465e8ced1992334c01b871327c2018c9bc94f1117622f4660828910fa0444a6184732b664b742ad8639025a32e4a3a836105c2332a1cdcf5b2ca20e6c20ac2d11e0d0e6e49796511c4200dc7798cc719863d6c64e845f048a0e6c27f85210a4a149c78e8f231e4e018c30a95612c0a1c14352882b118222e445e88bf0c7e18eca7896010ab6242c45381111dc652ec9fe95b325ba09b43e98545022e04e476786eb052e57344368f19245e245420a87b30b8e1e721cdc245125e594471080371de6331c6618f5b193a117c1cd8f270e0a141435285311176230445c88bd10fa242c4538111298611cc2ad86390c763ca402d807500ee514404392dd1e3a04b41448ecf29761f4ca3a86eb06be0bb4b2f80c49e53141429888c11216331c66191eb05da1ba4375866b0fa624fc78e47d3806e141429888bb10fa11cca618757117a044445c88a729e24ff4ad9866f0a8a045c09c829710da48bc3e98914873724bc06196511c4233147ad8c9d0d524c44007801d00e601dc78e85010736031418882672cee3ca42985677806e59dc45d5311818603041cd935b1e390e6e36b82451e52140401b845f29e2249c45d88b910fa229cb2f847329760e6c98854578a42515ab3cc521282a0a0c49f567790fa11cc31c8260aca30b2c7ad51a58eae37b68d28917243223aa497c92f1b520b2c700492f925e44444978ded2ca259c416e90de913301ac44c5651925e3d3a6f6c92f1ea601146f684c92ca159d6293966aace717240b9567189920ac4500566fa4ba1e12b36c34b069e098ab32c5010a06442ab27c4c9140124be64e892f008a1324b279664acd713244da56698a0a14048bb5667835a02aab32c04500d6028c4da896712d924be4978f5aac7719ac6ef42ad855a0a741cc492f925e32741658f1d2c763c1c43c889f117a1404af58f298e1e3ca2b31c3c5058548562649214acbf331452d8ee32c024ccc791564983460602b1ec8d30fb158ee158804900d6483ab1ac6190c2a3d92ad3c4c92b4d3086b0188b882f3048c0bc492f80d6028c2328c21008a25b44974c218a4201ac64e8c211e4a4d0c25a8f670926141438694770cd65876460890b1bbd30866108c9d05963c1c43c934326ce597a610c52108ca58d461084b31369328609481f498433284610961c88df156c2374c2199423c949a18f27193a117c35285051de61c1498e88b92c023b8c30a84652c6a0124290806b096a0ac42488493013619ac33e815f0b36537452d8c210bde5082b0ed3671e454c7628186150a5932861658f010a4201ac64e84b326ce12442498f610ae619ac28186152ac2230445c890b116659247768ca11ece1c346efc6af2c753286290806b0966124c33f84910b121194b1a8049263a026c156827b14b632826c1c02704b932861888a72993b58f46c18da1193a328424e8dd0993b128424d8c9c9b431484b0e4d83ac7a37a43bf877d093201ac24a849b19a6377c6d08a0105620b746c155e78a4a07a4af38182913b061c44e565f913e22f4b2f8f271de63c8c38294d8acbf227c45e87132c9a5364b2cc2dd1de1593616e8f10ac7b58f46f384990146128424d964d195a32546438c9b08ca01dc4b6804f05ba324ab26c7430e6611ac051806b2c9a33446ee8045140225b41588d810cd219044bb564d80d6028c232963512da01146758cc505ba32fab1ed63d2c9a5964b2f5661893a4582b2fd1612cbb127474e5659893259640229650acb710f430b820eacb359347a75657854a19ec34f5655a84222e2133c29f04cd035e06b8182ac9b126c250963d2c9a3a4ab29c6a92c015936b268045093259464da964f89a602bab26c49b2c7a3d241658f1cac9719ec63e531d82be4cfc52d931c90b304cc9ab818701962162b24c1bf0b9217dab23c5c909a24d5ab22c5c920a5590e3e78c5eac83034c0d08106ac7f034c0d1942cac7b148424c8077092619f4a7094149af317546bc5415927a50549f2563b85e21ba20bcc42902f207d24dac06b008a26d2b1cc197041d574635a95d0ac6f10e41075635814601ac024896cac6745f484d905326ae4052b18c309018a108c19d491b923658c40c99032ac63246c7ee532984b64ca2b17c25f14c60cfa951c013254558b6153835f04bd4b0e02d92af13d1291eaf9818101b64b0a516c0a7145a291ab15c197213558a60dc8d7903694dee039937a9b0b0b3c6c25627832e5852b12c77b0efe077c307562389ae13a4368562180ea2b22b0fc077127a0764564561d8efa1dfc03b8496ac37074c0bf5619a276064483041ed8cb20aac1bb825f069607b2b0bc185032e064c52391371366401ab0ad08103323faa862c2cf05a64312b09c30903ba02fab08c5050a06463ab07c44f227958361678d9883db49d40f6830506121c9ca7ac451056a0cfa0f6d1eb018a) (ReplayFast.packedGroup 6 0x209c11691bb01691bbe3e686eead774a6c0c153fba7f614c2a84c4b52a115ae6b5a87630d415ade32e876704bd4e1e2ad9386ad6b1a8434f862f0cd15ace0dd822a9263045420d830112611bbe33586ee816b06ec05a56b189ba135429e56af80ee1242b56c7730eea1b9ab55c433042558fe0238ede8edf0d84b1f43678f160d9c2b7876ead5336846ec56a7831a02a2962c4d90df90566035815925895a9614496a386a6097ab50c15524155a7e35e87e490ab107c1fa8912840304ec1008854ad3b1e341e1569b893a297a3d9c7b30109270602989c0ad331424b0052538c561d5c479c64724a623cab46ca5b14e552c60c494b12d195a5e234824100595a5630b843d04215a4e1a5810a8d5b1ab42e38882ad1b0624991568ba6ce4462a21d4430c3532e62508e928b9f141465c40cd819a032c2e75687ab12435a8cfc3b107310e6e1cd919f2d0b0b5c88d567b80d63a02accc4c91d014c4638a91c38c3214d28cfc2c907353a0602491c29cff1e342df4e7d809e5392722c04913e9265eacc8996937f143cb00439b937e0e6c7224e6782a2069c0824e45859644424dfc39b22fd264e29281df018d1f56379869887370e6c22f94a30faa1264250849b1326399c00780452b324e9473b8e7f1c8a39f449f958927ca140c2e4866b1d020bb44df4e6793ea39ea4dfc7050d4a22124c9c9bf0936128424c919f001e0114027931113260b74733531189423a9a8cfc9bf0936128424c89f51d2601dc4c9c521127a4f9424981dd132532e635286e8937f128424d89bf093232e4022804f05ba56247334cb993ea32e24dfc4992d0a01144fa47d58736528cb3d89bf2622467c007804f2b324e9435491190a06117c3ea90b9113621e28cfd311137e467cb4386a90a0617744cb845f223a1f5438288b92d195a1e98889bf233e44640ef8621274a56dc03a8315084208b40d5966985aa43ea988c2cb137f446c8cf8ccb137e56648cf800f274a4c448c65599801e004c0e9819d2b3126fe8cf8997137e332c988c50308be14c445c91932622417a4dfd19f006e463466581df296618849d295b72cd2016c03a83150a62108445e822f022226fa8cfd19f2d0e5a2c027968f85a242e2b45d19f2d0e5a2cb4796918e1e447ab47c9970a06117c81d85c9234e22ecb46c52d0c26447ab45d119132e030c97781df0c4236a46d2903b029208a488f81ab112643ec3e383c70f6a2d4ab43c2cb233f446c66386d7233e5a1ab44c35f02115a1eac4916ca33f00dca788927051e467aad0d1a72b4159ee1cd94a32cf639ec1cd9665294559e603b967927c95a16ac48e96acf70b2cb3d56838c263aaab40c77f0ef61822b3fc0c325de149c1a583b10e4d59ee7539665808a13244fa42b9857246e404e55e58a4201dc249867d282953264438904a947594479054a182a251d60d4836102113c6603180371e32021aa1dc5c9234d24fe290893e9e334ff41ab95b3022e3c62355c6ab29914c46357960082b301240ac95e4a4471de42df508b80d6056c905439b8736422c88851258bde220a891c2e12269422e165917e9e530d84a7180272859330e352850b1105327646994a0942f10943f3492f89622d9a415c085010e04b4144947481ab15a406a47298f1a1a621cdc92f193a0e6c6618f290e521414280910f00ee140c47691228e53330c9888f290e5220aa458d43b10f120ae89288bb10fa21e485c4729998641e466193111e5222c40278e7b006e117c05196651176230445c88bd118621f4485811110d6530c239855b0c72447439494a3200220ac06981a1142e275c911835f00c650842e193b50302079c1e9873514b6422c88454a38d4a1f5688c960120751ca63528705006e11cc31d863f2986117c099855d2cf64b7488c8da31b4e000403b85210962017c03086150926508433585c70dce1ca43ea85ef29462222b32d5610a621c1489148b1916241e2b2fc57327f922c673d88b1224b14c4382911c916300dc45d88bd10fa0444239863f0c7622c4800957d117621f4a61845f234e368c6d39315207522c69ac967a8b9f173c4584f29acbe330c9888f292b1241e4b3286d72d02449445d887d10f259fc85a56818dae0914b40956122315a06b3291092cff00dc45d887d08e622f408888b9114e018ca5d95b3010e29e648f826d027229e2892d47b2ac21864892567d85da1be2794d58b2cbe4c4466190791e5214048844f298dae59dca3d85dd221200dc45d887d08e61b0c794567b826656cc88456778c32447ab2fccc31cf5521e2bf8746a623330c88d52978f9e06fc2e485f88317062c1e395f6a33f018c2808037117622e445e887d114e0444a61847329764a5c0434cc38596330c85340d581aa402a661ccc305963c1a794c037117621f423994c3117a044445c88a70a0253c4ad993fd297604c478cc7d911a2247a783c2c521d53b8e14494f09d9f4d648b74e21848218da661c2cb1912330c71094772325388671082c72271388601b88bb10fa11cc31c88bd02224b0c71088bd022223044858133232656cc282870d22da14842588ddf0cd6124a665c7150e1a467a661cc891986331e38a91949987330cab0892722da562c8c64cc3998e22ec43e94c3006e11cc3ab86390ab622f408888b9114e1b5c1228ccb1d9e10f430c8627203a20ac22c8cc318a6))) (q (ReplayFast.packedGroup 6 0x51acaf886110c325304bafd36722e15d5601e8507056e29ac02381892eba5d7c44d889f237622f4a3582032eaa02dabafc0d308e611c431c855b27761b340c083f902195d761679034aeb718648ca5759856e0b5cbac87890c72534cba4575985ae062482f82cf21d605543b7414d9b7a053405a571bae2a5cd253fc36129c6009c0aa8104829b0adcb8d91350a0e4204023803d029a0ce404a82ed00b602e441f883310fa02a423881850ab629fab8dc2b72e365d5eaef8a6b2ea55d5602d9214aea70b3c836571b856e5c6c15b95df2ea30b5c7d5c2cf20dd36f605a82d7056e36f47d596b31d0b19644f496a09b7b0adcba18db9ae8e29ae32c94d286e70dcc23944438f1202a4996883304a25b4205ac0b503fa0b5c22191352ea2091415597552ea6141c01e8dbd1d0a36e47598a6b2da15d5615581fd1f565d4e32c93ab067258b42108456aea302d42219135007a5accba893d1815220cc45d93d128d55d46ba78eb38a0e00f4b7a8dbf28f5110e16b803d08860aaca6986390cb211cc44f88bd2ea21e240c297011d423acc30c946aaea30aaca6986592e870b5c7e34443ae8e364c2218e6f26ed4e0630c8eaaa6ef0b3c7354e6f82da141c01e96f52ea651ac2398dbf01524cb441982512e85110e16b8e6f0a0e0b5c01e96f528d65d4c2398dbf01524cb44198251088536fe101820923f9053e9dd85d70b2d050e45d825126ed02d605a913505ae00f4ba882450556050c7c490831ca6355c6ad85072da20ce4ba9883305da11c4054944d0ab60614096929482873ea474182ab00a644d40a1865904c208fc1bb85072e3e00f40a78dbf030a02a4721c831106a46ec08893809b7f05b41229135007a36fc949414f829e112419f4dbf8a0e21f46da96d08287141c02982ab2e3e091416b803d1b7e36f47428db92da220cc43e80a908e6061431c929304c24a8c0968143047e513472182ed08920cda833c2cf20cd5d4e44d88a5237620bc9c05751816a5d32ba7c2cf1cc55d3616790c0ad670b3c7c940b5816a0d8412282d7007a0aac12f86390cb211cc44d88a5237620bcb59974b1ade397484f8d6b0a0e4ffaba5c2ab2bbd5ace15582d72bbe3e423c2d2df0a0e51ac05b812d0c225aca05ac0b50f09511634886cca70350c49c08a86a4d30174a188507270202e2737c2cf1cdd361e1678f868f0b00f423997470f0a05b46c38d93859e437a6c3c87d0a0e0b3cba1478590fa0b5c1678443a1c6141c6c943a99f925d047e540b5ae8e02d46c382510c864cb472d831f0352113c5778afb15ca2bb434a8afd075220343c292690885361e83681a9089e511205ad7470c72365c93a82cf20da061422794f52d9a0cfc19d82891cd60bb401e805d016a021c3088827022246ec45e8a871f1a51ac28985111b0e435487290e10cf20c2c2c597189b2f0b5cba44d939b2e364cb688e6ea88b39ac01e80a9106622ec41a8111106246ec96f9445025a06ec115861128d6437aa22c05d288a021c17691f4ae930b3c8755747859e3e5aba2c2cf1f355d0e7358d8d2da15d0638494caa813144c2e481c728115cfe0e2936ea607011c04c930301395cf6263809d0672573c19f573ba7d25ce6335973789921a6ab3ec66b2cf95cd69f4946d26de3e34139891711a2551a64ec917193a23f2b99c5b314a15cc621286fcae5f0adca7fc4c929fd5cb61cc97190dfa0cf43ef87dd1ee54a4e23984710c72156c949572b860a0c2499f572980e24852b8cc3072e315a4e1a89692ae4f068c8175725888a2a4ab91c77d0ef21a7ab90c4c926615c7e1a5834f04b9570626395c0ae3b2d9c3628b6aae37538c00e96a0ae330c2c1cc571788621812b8acf8d0dbe4fa2b89c1931c815c460cb8e82ae1f468c19c570d8a3648a2995d1a326555c2e25685150a755c162619704ae13045c466570783263fd2b82c61f0a7d5c0e308853ea33f0d2c8cf5701807a534c1b094e30c72009c239942d114a04b441792deadff12b429b56a5aa260e62affd00d040e51aa000c03d032604cc4b18789106a18e4088884f00025a94aff52cf832604cc9488963000a4b3ab7ec20d10ce02a2b25c0752c955bee411902cadf30ef422b56f7a9a621f495c56f58a0e22ec45c88bd106646ec088902d201a07fc96f51c38e1e470a8b4c7cd14461fdc3fe8b889d475bd48b4849d1d455bd624d84a11d35089e0cf8226ade726fc45c56f18fde14b29ded5b7061218840ef9681274a01d429293bca91b0eb4a4653bd82921c9c22893bcaddf173cb76c90b118255cab75c6130a59075e0eb8c9eadd319e49ad851f239e4b5c34f85810cba1e344f989cd25e55b9e3819182adcb19a434e533b8ed64ceab71c5c909a24afab70c07109295b7e4f488ecadbb078430356db8e7a1f022c5d2f30b16125a45bc625116d5b6635287030d9147f602e91fcadaf1dec37c5655acaa55cab6ac3f9030152f643e88b9117a11cc8dd811129795b4e013801502195b46414883f27fd5b3e308946aac7b58f447e56cd86960d3420256cb89be135c29d56c98f6a2e6ab63c6230a7d5b162619558a5af12c496b41fb885a07eab61c70f0a595b067d481991ee95afe1768334a343126415491a0816b0cfc19d828905da02d2498c51300ba20c441a91bb022202dc05c893101095af697994ac816b01749968999030a) (q (ReplayFast.packedGroup 6 0x1efc4808ff50556097c1bb840307f2291c48d80a9106246ec93b901e9203577c1558ff48f0b0b4c7f7424f847a0dd405a8e350f0a18e432c8789049e064cb628f8e8f0b00f47ba82d3059e3ea47cb82ab04be577c1a992cf1f1d0ea6ac58ea886eb1e14aaf8785047a0dd41d482d7063e3a747b88185031a414c2218d928f0b0dd405a823d075224043c28d3521e54eb602e8f7125225852879d0f3265b0b4cba750f385ae0c7c02e8f71252206648334785847a02d4b0382d7063e1e147b88199059e43041558659275a52e27b8c03d08be4fb2737c2ab04be298c390836c92030dd405a823d075234d49bb8d35120239bcba94901807a113c3c282cf1cd60aac32c94b904be4a8c4f483372776100c1fc82ed030239240c680cb284e02a47528831237623b47c68e928f0b00f422f805d265a06143c289009a6b0aac32c962f29710ea67e083a916430b4c7d443a99c6a117c590902d10421e2441888351066229c08888bb1f960ea469a85030a0234b47e24d35ae8214bc3098fc51e3234b6ac58fb8964306140c68f83059e110c7cb4721866e0de61c090f286eb2c8411e80b506ea4054720816d0a0e34b47f58eb306f10dd61ba901488870aac7b84379807a110a1bad3a91c82113c283816d05ae00f418f932d030a1e14b66847308e218e43ab855b0d9a1efc3de837528d634bc81097410c260b3c80f901b1fea21dc15593d286eb00f445e8d3502221c841ba8379059e4ee4a18532d8a0e4cb4816828910620cdc8dd9594a7530b4c8034f718cb252e412f92a327765b5269ac03d297a22ea590c0b51ee9093e1678f70847b02d411e93a9056e0ce419f8421098e02741dd84330a7e1844096972305ae2c841278d350326526269ad52b214d093e69a8a9323923fe4128824f16ca483459d53a985ae4ea48bf555f85a644d29d4c0b5047a5d0c9d48d3705ae117c853819312c620843c48831106646ec45388bb28d650f4ab0971b231a4d9c8b653d38e8e4a8c80553a994c208f616b8ea7016a08f4ba1805d05ae34dc94890a69a6f0b5c80e490188e203ac07292df27a6513211ed6c5016a5d0c16b8ea722fe017416b803d08be0c7c28389010f122084054932d275208f441982511a6e5b42480c2d71202113ca60d01d033244e2480c1850a0e00f422f805d0f0a11c4480901ca7db1e24410823d815220d408888310eae017499692df0f66094409b823c920303ac07292df12024f4e41482bd102d1e1602e889b114a227c8dd882f117a1e12972c62514694a4e28a96fea1e70dfc18e414d8756017454380b704d60532862c75b0f89066e069819b0301394e2588e52a10b5a0c75247cb8f9605f27e7c2b72bbd3eb636687bf25813e9e26185170c3e4f627c4c62716c5394e310955e9c9b14147e74e3b8c722a52719c2b72e5136f68dd88a72e35342616b8ea693e3272c72641ff8c3e14544f8414d822a106c71d40b585a602d40ff814d03fa342415b973c9a1336f405a84f303fe053401e8e531a121e2405486391062477c36686cf23761ae471982ab2d6e1f12719d0c524ee5d3a684ce5309e600f422f8e331a12341c41087890152156c31c883123be1b3436788a71f5a5acc35b86b905564a8cb5b874725ca15ccb0485811f4d394e27981fd030a5d341558659297248cc951927527760ddcb5b84ed09ce28b4ac28a469b7b07fc16b91389b7314448fe4d57a8665cb20ffc1ff2b8202d20ffc14d016a07fc14482ab05460ad46ab8db926ee13cc01e9431265a20a44138185031221f48dd847308e218e42ad91df27761b343df975d01a657ccb24902f079606ec38f900d25ca144c7034db985565d1a6abcdbd03ff355c5358db926ee053453580b509e600f402e81ff0f1202a49968639106209441bb91df0d9a46ec93b960d0f7e4bc496080d521e507fe01e805d14d606140c484c32eba034c6ac863908e6226c45291bb105e4bc496f81ff201a13fc9ec861f1ab70b3c8744d5989865c8c279927527761b3435093d92be61efc2cc85a525c9355e16b97431b2e534c31c8789030a5c0475349318312417a0a6c0b5029a24c4a958d5d1ab20adc2638339067e10849814931829a24c49e982ab20cd24c60a680b505ae00f418f93d31ca63e248418d571ab613cc94981850f124cb4054863904a224c48ef9084a52702d416b814d210613cc7c48d5b1aae00f483382450cb2477c842851305fe2404b68812d10fa4a4a9e9d6c50169053605a814d008e0adca9584c727da511c19f972329c611142258a9327a30b3c6a8414d816a053415596c52ea50536bab814c9b0f0b3c6aa414d829a0b5c6c38185035239749968789051218e412894d320dd361e6c38dbd8556365a6c3c14d05ae577c72e97011f55053616b814d1b7a0aacb628d86a5cb4eec9e94dbd94d6577c6c3414d9f225d2cba240b5816a36f40a682d7007a530489a913925ca06149e852e5807a5d6405488351066227c45d92e52ac2410489b92ed2ea95d660fe803d145a4b9444d889f237622f4ab0946b226e080c9b79755a6ce44c2972c0d308e618e49dd86cd25ca40baa60c2b7008e117cbac94c1030a20843c4855b0c721b3420181552eaa042abb0c50728d602ec30c81bd20c5530615b8a6b2982364abaac01b2429530601e85072eaa1e240548639106220cc93a93bb1176) (ReplayFast.packedGroup 6 0x4cc0428111117a3d0472ac6190e1214d271fc50b140a3a2472a8e3f1c46258c41988bb1d1e5d0e30c87090a655cf624f9396ae5b1c1496e939929955c8624e9396ab0b3d043e78f3a84a756148a5970104a601349fa917e84a7426caa9917f09f602c40c29721034a414c031849d08c240540218133019608dc40a88271096226c04480f104a611cab95d1a32b895c861669134ae03364c7a75697893a4e5c80a5683902a209c96e564f83d235e2b17c0d32c91589e5ce9461162557e65028e5aab0b561428d82d1297a568e16b8f0eab3f2814735558585a2437aaa9ca051d3952f627a9228a9630694518537b85a2432a776c3ad052d2816b90806b2b46281404f937b1dda333a9bdca05013e0b3c6bf4a05940a028c035937b08c6012c4b6537b813e371236dc5c9037e062428794b10152002c41888331166580c45d85f90db65362998c4bf07c13b7e2628edea63b18642994ee185a20b5c7844cc192c620cc45d853329b218648ad4a05856e567c264809d267e0c1419c483b90763b4401f8f08907700ec01c8ff0850f028c184827c813f2264b909553140a027c143883b1dda3c5204fc09f09320adc500409f88d652f424c9331107632fc660968327ca5cac04f428794c256147768a0510760a1cb908f0c850f589c143806b056e483a143ca05107600540248ef1198232fc766828705da0c247708f110a4a4decafc82a12c5d3b8638286a5263a23044858abd1e2d0a1e41d8cbf19823bc438285050d4a117c03591eb27ca02fc2928f0b1e22591c98e8ee1118222e40f381e31216229c15084c9013a4cfc143866b0dce12142f59420ac4f5a5c41d8f5aaa0f032c0b952718a4a4dea8e9c1a5226928165028eed856e593a502ca052aa620ecb4b82d11ecd3b663878f6a940b298423594bd056e20ec7a78a050936126404e815f02960914b4b846b29320b44b4b883b00d633aca838f48940b5a5c41d8ed90a4a28141828309048a11ac2649499013a4cfc1688cea9db35a5c41d8ed905a23d4a76cc2452d2e11ac2649499013a474c0a5815f2d2e20ec03582d119d62b242908ed92aa620ecb13969708be33ac7808f611e92185435796471dda5c041829270ae035a5c41d845f00d602fc52d82870cd65bfc29688bb118222e4443890b114e1b9c2f58484adff1c243828f68adcb0124b8f56d5859a3cb246dc85b11b617e2b68c50f2c8d5ace26785f8ad2f0adc19c83052b3e20ec15b940d09925c8c04e8cdf267d5a0e786849b1e1558fe3848f5eac5f057c9b553d58e124f52b13c5050a063d8aafac2b726d557261b4809cab3f01ac18480bf08460cf2acac4c52c7d561623594bd898e52f2113c1d3044d26ee39889baaa5b1dfc2dd552ba00e06447ee4d71859e36526b6cd6d1ae20e62a76c1892eb94fb60c98197200d4fae58e95350d994b2e85296eb215520ee2648a61056e0274afa933127d600f4aa993ed060a0c24b91933f06961d0c6b394ed0c7211cc452883b12c64b2c68f54ed8d421a6c2d0947f1ed94fae235849927d652f6a7683050a3653349989553056e0274a4c853f0b6629442cd96aea7d7126415b809d266201ac0af814b27d636842908ac9059e362a9f5c499056e02740a5815f27d60ce2a4cc7790efa1cac39b96e4a7db0adc19c49f785ae27da4bcc73512f14fae24c9723060a0c241cc8dd50936379a9e9cf8f032e3ea26aec2d31ab91f4e1b087d2a75b396c0c48e48a7532bec57687fb16011f4e02987d2a71744e40c8905ea677017496e52cfa95a07ac97950f3a712060286ed33b04b9420e12f92a32da9419e153829b07313fbe1699082916f44e40cb90a68fa711cc23886390ab61f4a3c2d2a313ad0dd60d4844f116d091e25795c8847b01c4257959e804708f412382b7004613cc263970b299a470429f809d067249d432485b31eda1a7a011c247047a02d43c2837500453dc6ba090aa80470adc7b880232136064c4b18789106218e445386cd09921a6c8c1866b27d245849a193672302189c8be88f50c2e1f3c635402388be008c0c989630f12208441888332376229c45d946b287a5c6c30c975f2be1008e15b8d671ad25d4c32c80232972012412f952d254627a493a969714c608fc19b84c92b4e0c2c36a4f71a02a0adc73786592972097c95193bb14c60cdc17693a9007a100c1fc8181123602a44188833237622ecbb08fea9cdf0b3c7fa4d59a6ce4372523c2d320cd1e1612380b514c23dd43c28f8f1f8220cc45d95611f8a4d9c7e58fb91203186442bc50127d51e164b18f8e86eb2984123424f84fa0a041cc424786ea08f41278785048e215c32c937690af13cc6549607059e4eec36691df0d9e1efc7358ea90556097c28982ff2d8a100c1fc8e5b148e258c7248831037a4e2a123c23d05ae00f422f831f00ba4a447b88857033218e432c8473114a20bca1892df0512038440f82472182577c836485780ba4a4411e80b505ae0c7c7b89275031a215c9d686252b25215e0c284f323be1b3442b975312360aac9518d5890af577ca7a844f05560a8c42b833b080a5d741e5831c8f0b02d4720824f047a0dd405a803d0f0a18e432c84730f122294417943105122404aef82cf2e0e3f8a480d6c52c4e401a3c2c23d09e602d436691df059e24043c282ab2d6e39ba480c4f30d9e477c36693bb007a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6c34c8f5f0f8a16d42d485af0c321c2421c87a5252a315495e96288f373cbc16a8f5a89a3091424e802501be142c23091351e9e0b5cb1584d08db30aacb8f42878a4a014cb16826113d24a8c11f828726690226a61808908e5134641093f90f1220c43ab88a72976582433688f2819b172426895f6811318fc31d9314804b28140448e5b01123fac41d8025011203348368063006a142c23086af046e1e6c45190a727ea4b440078d671ad240cc36c80cb214a207c93c48a3834a4b44853479b8112009483682cd2101050e38490b0819b022401282d120d9022601280891076228c06681431c391b6629292710a5b57a49be9631234657140d94143a192127c031846100664b744148143046e205c16680cb23de44ac8219153049b06949684143a3de432a066ca05019a390441d8089004a228c24d80cd2b3e01042858a051952329475386af09f602bc007824d0c321c2429688bb118221f448584730c7249d4b1891eb05da2af475282cd24e24df4b958e82819b022424d8025006e03347fa86d9124e050ca7846d98112009406687092041033601b80630936142c96e8829104e044443e88a7117a530cad895eb1caa55842af87750cda1b6436f90ef10ea118411b92b3058620541a2879b0199228e41d802501122814451905b093e387282dca0510760224012905b114643268f79008a0b728144518705057a387650291ef1d15228e451890385a23fd2451c49b0e0a0af4437c2d11cd50af6031892727324b72012c0251fd600945028e5b107600948f990a701121c143528033093e018c41d804f05565c7c012957f2442142c23090891ad221bc81981b3019642ac82d8e1d0c7211cc451889b113e240c48588150d920af454588bd2de1416e38286a50a16118485296f3259521be91081a510a30b548404025940a21447208851107647cc80e8089093e214441d957f048a1c14ab988bb117222f445381112b625824337900910fa127c031831f006e530ca28847329e204e431f8297004a21ba428c83b2afe47cc0448a0510a2416c24d8e8aa0b720ec04491f310a22814753883b011247cc9e6804f0556214426a84d32afe48842858a050e0a416c0d993810a5a22ec43e8e8b23a649c486451d380824ae450289e9254657f48f58ca9050d4326352850b08c23a94b238e48a0b7488450281a511430b54741485180c6127c96e8111117a55cc3aace5523290226044883b0eaa47bc07947598ab637923aac089068711ac129c25321bd03ce12990c88113405484d883b2afe02248a58a052cb902265028e9d107647cc8bf883b2afe452c099803300c6554c31c883b279a135c2699221030a0914285831f08e6228c44d88a1114a240c4538851105e52ecb0480890cde15cc8e9930b03660f64b19839f052e21bc92083430eb21d5407996d90196416ab19c0f10196414a985c1a503d24c2caf351d388e6226c8db963305aa474aaa9d015213620ec155804f13d25c7c41d91f322fe20ec28584610d4a48846f495532bd24df4afe81b2aaa745f416a9647226a06948294d2194c60cda41dcd211e9e3484aa9883b1a425a5c84d483b9a42554c69090152e8a064c099974b1a4220ec4b18835109e5a8c32f914aad471264018914b0556015c23e855b2d4603daba5cd21202a4e5cba2cd2121353876afe89e926f934866908e1d2bad3dc62e3857a9c3b348470e8f711daa018c24d974f25b94df6292937c9ee33bf4690ce1d140a20ec7b88e410a1657e40c98d2114e93dc624d82d700c63dc49488d3520393dc67f58f712a5f22ec45e883310fa044481694c301d656ca7b8c49b1ee1387670e952f2baf2814714552faa5e3874ba5552f9c3a3bf27f8c8bd124d387641d8e1d2a5e2814720850b140a3fc44b1552f893e4e5ca97849f272e34daa97c2ab0cb2097c1bb834b24ae402270ece1d247b0b5c8534ecd8cd65d6270ecd351077281441d8e1d1d9a3fcc8358e692e423c32766c50b140a126c91e8e1f1d9a3bc403192dd022222f4ba18f16a47b2814ba9952f247a38f2a97d7211fe9387641d846b04a63874167883b140a38a424d80432a5e3b74ba081432bad54be03180430266514c996c2512bae3d7a765c063093622ec45c88bd10fa229c08884732b62021c31c866b05121a6270ec2cf1076126c11b8a051c3a018c765804308c23c14ba088bb117222f443e81110f66530a91ec50b032629d43848eaa9a431c24126ca051d55046624d804308c2018c9cb93bf10fa48f4a618473104e0444321824d114e22f440a96092ac20464466483b90764cb486f8a051a42142c7278e1f1c7a00e40c980a9106622ecba18e729a43127c0318d211d9a3bc409980332eaa0212690c49f2a5e4e5c6908d1f24ae0b5c7fc552f9aaa3544a979257a4ae38fa996d32d2e8a5d5c1678efcaeb312f434d5757859e5d2e24f80632e965d5624f974f822222f4ba6ce551ebd5d2e96e8ed4ae8b0b3c7a748db837e4d5c2e488daa65b20ecaa995f92e8a2814714850b140a00ecb8980a9106622ecba1932d09ee195c71f8567196632c47d6532d940a4cb236dc6150db55d165028e29140a559e1748ea69fe320cc45d97431d553a2627b86571c7e159c7d64e3f89ee12f4ab3483b940a20ec73290c91fe241a4b9e8f08907720ec71f806304a6127c1678ed11dee) (q (ReplayFast.packedGroup 6 0x7d47ef893d1daf3814768c0891ba93abe2948cd119d60224ad88cf10cd62e8618685272b55150e01c8542933f3694502899f1742337c7578d2b034247dc26b95f29d5f329430a85dd0a520df41c580df026605843138adc9743281465286150a060d341a58351006214bc45d88c3106621ac4b180a91a5606140cb954d1b6606ecb66843304220b3c096942d1b15267e5028ca50c2a140c2ee80a30a521cfc1c3837d0716126424f84a11baa3714232947f00ee53844b687e91c0a0154028802102c234ac66f8dfd0266258c0c98e3f106220dc2c788690d5e2e844cf912504193a6e1a7835108ca46aa538c465069e0d4402391aa927f1754af348398baa060a364c04702aa5a4a32dc2ab0cb252e4201825e88530aac32c94b904be1a84b5b834b0f1a1d1c3de836c80430094010899a82f30624826400b8312002a010c07711da20e4538893f05ae58d403b8521094e124c33596af08ca028c02a896d1b421c1428286a529a222ec46080211216173c37382ed0f9a29cc094867d0cee015438286a51c1215b46da858109ae136431c865b0d0e1b243a387b10f5e0cdc0bc8429233e07d40bb810c927f01dc47682d7140a38a441c8a7105ae24fc74d4ce58012508249fcf3919be22ec43e80df08be128401b94c308e6156c31d863f19ca3ba429084b12d5e162403b893f0cfa368442881570a4212c4b57858900ee24fc33e8da110a21e3431385c099cb141438286a51182242cb5688b92c06508467293149d371c14a6c957309423cea715c03d1d15002e8db89bf00164c8a660c0d3079a592241cccc1004a20e47a290110a0a258c41988bb2e8645c2660c077198224647158839198201dc29087050a0a1294249866b05ae3b5c30a94d929ba1f3c76e4e2b80ee330448c8cc1107238ac03b85210e0a141435284a7092619acb1a94d11182242c7984e2b80ee258c41988bb29a22464af84839940a3a7480a8f4f107200948b04839998220e42878077123245f241cc0770a42330425384930cd6258c41b88691072242c0c981330d4a5b9c37386e905da29cc0dd820d04161ff48c14e1b886229ca660ca71004a33045028e2b05ae386a715c505140a38ac7128963106622ecba18e9a9c573abc7688a0500ee1c1428286a50a622304485893f26b219ac715949b1c5d3b4650287050a0a12649ac8e2b0c2a536450293591c5601dc29084930cd653743e78e2e9d5f1c142828a0512c620cc45d94d92e864d647574cc194e200944cd8fef19820b5c7684cc18e0a14143528cc124da14c4460890b0a0a01dc49f93590cd65614373526d80ee14842828499092619ac9ac8f3b0c2a5364ac294dc99831c14282935919813fbe25087050a0a14c4460890b05ae1a9403b893f26b219ac798cf590dce35763e78f5e94e30b5c7a74a47837624f2428ca5b07320c240634025948e009402693f50112429c5238025009a599c0448850948f02240128a71148e3bf485384d12ea5291e5388089004a120436b8f31148e357402982ab2e3e3fbc32c94b927760984b1696b7048208fc340869b0d321f142d485b50f4a4a54b148a5b03693cc60448efc94e30224535c2d71df902265358025011201349fa8a051d4e0134b338a051141204e21c881294d700940448a6b140a4ddc04495d694d72814aeb82d71d4e1344b03446f8c7211ba079c87d0fa50226079802526e603cc0128089009a4fd4b339153050f0b5489540f3804a29ac4fb80f31e6229ac0128a71050e365a8e9c2e92e9129c62b684bd1b6a197c8e98a71117620cc81682e9116d29c6018849f0a1655cc29788b70c2229c481651d3a1820bac8754f3194d600944fb802514d63cc4143882aa1930b44787508181a606d282dc65f1b693cc66da865f1e1e0b441668f309b6b01542b684bd08f929ae012808914d63ce46da84d11c3b0b3c8654db581123ce46d8c2d3225529ae4d98f389487062482149b385ae454a479c05305560d84479411989324c22079c025011204644d980f313ef13dc93949b393660b4c268913493673cdc4b4c66509ee49b208cc089004a04644b489f71e9d25a6143914a91e7043401394e2907700c41b0805300c6297c0428289025a25a4a7142878556197ca694119a26a0b4c7a74089804a022408c8253809a599a08cc089006e127401286d704a60a1c41d8119277e20cc054818529da26cc87486f50c4e57c49ea90ee907700dc24e8f0f107611cc44f88bd11475d047af483b806e4cb2415cf0f06870b447ad428789a20d0c01b849d050d0d0e24e8063277e21f41a142879eb655cc15596f71175094e044846b004a094c14384d1855629aa1a1c361006e11cc23887d30c72156c0c2882b14864fe2143cf4f05ae45fa044c02509a201349fa834301120a1c89c82d121810a1e16a80cd859a43aa044c04d27ea127406f850b08c248849e681850342135406686af006e36d46d89139208255cc45d887d0112221a066c6af006e1274285846105aa37f4700905f078e0aac066918d24e20a1c8ca86392bb239521a1c4d1226a0d0c8f982d522fd134626897011042046416990c090433cbc1668f0e89a31abc01b849d004a142c23084d110420b5c9df82d31066221c89c80a90b8652e40c2931714592086240879b1e5e014c36b82ab297219649dd96b72c5a0984120823f0d02) (ReplayFast.packedGroup 6 0x26060008c9b07b627b44c28c99130235f46c08d951a0a1f2624d80690f912606022834f069626024c2c04500d62612595c4c912cd27b6162800087b700041ed8b388f931c4c17793de87c710f489e43db80020c7c1c3837d13da114c64d873f0e6647cc1ed8d5f07c636b21edd1f300020c7c2948389070e0e6c18980a1009e34c44b68001063e47cc294839b00b60e1c1be89ed08a60f6c2508c91192e322c21a87c887b7000418f852907360e1c1be84531a960d341a58b2b165a2cbc1ed8dbb2856341a6a5c31f070e0df4229873f0e660bbc68183e31a0d34c600f804f130b261405749ed809e0d2c1a7825d04ca000432c869107b209141a589ed0e2637f24f6cb9913da2cfa64dc34f0696014464d865f04c932c60d28ad6857b127c15e4c9b80022ce61628d8a9073127c96e47c985de2cba1f1c4350f920d341a58b39168a0f8c5ae40b599360a3c6c040019b4a00046b380b5107132660508cb0907320e46874b078ada379241ccb07107206f40c49525193133fe8de93f8995b37349a18dc0933f126c011483990722c1c4cf8c9985ae32b40738d70933f141c018849f2dea267c2978dbf205920e66a18c99160e2b5c0c28cff106246ec652805d1072549267fc18512c640b46468cad03460bac64b4c99960e32644188cff014a2b5c0c280a9005e00ec74d80e71b0133fe6a582e901ce34ea64cd1bb0a0e326441c80b6993346ec6988dfd0012141c1c3838b069a0d446a1936703f2060c2e19012960f2c1c66f8c9919fe46ec05080451d3634c66ea806910724dba67fcc9923762c1c2838ca500ba20e48064c9999be2c1c413884b193230940c28d43194a06840d2805d1a5636cc96e8133006612642508dc51bca26f42ad8d8b06aa03da64cc89b19be028458380451d36350c56b81a123de0d3c1a58dfd1baa34ac6e28041093611cc43c8639056e098c6c54b0799be0e1c1c5816303e237f458380a1037a141c64c91bb26964dbc6528dd51963011474d4c998142209c44d8c99194a011474d8dd523de039c6e2959b1b15326602e8133269e4d44a2884990ab637946e24b079bfa06f439f8733069a0d2c658804516122c1c69596670f9232646d94cb19a5632940de8507201a46ec45c8cb12386382a658c4a126e6371264cc3e3162d1b6602786d8984f22e4a6840b59ace000464c80b519be062468781bd2a4a32c46138ca4996300bc01e803b1b8a32c46c54c2783124bb40548831139637dc9b38dd4816b32646d28d67000202d46a181bb069a0d440c185d50233343c0e28df6816b337c05a8119184b350c56bc38707160d341a8817b271257ca08cc963106e21a40c980df07120e1c1a68351036206e408c818309ae175456b831d2c46100419d4ad78a520e1c9ee93db2be2189c1078c25184e1fec705411992c620cc45d883123760e1c1c581f90232343c4b188312376141c9b780b700b64d6c6ea411995ae141c05d936f02320bfc6f04ad79a321414ba18d1a8233141cac680b6816b02d46958ad70232371256bc4a1194a126c56b8e331a7d2b5e24d80a514e2375205ac0b515ae32946e2930f1a5532c61a7834b0cca099256bc02319bd02d605a8d0f00ba337c6e28ad71a5502d66588cff016a32d2658c03719be3acc4cf80a8993300046b3940d196234c46528e0919324d3c6874c99a81a329435f8133006e343c283805d193220e48fe4e099c12553c7218d2b0342350a721ce092a9e00dc1a7834b1a5606b46878db30a0e06f4a2d8289059a09746c54e09809a34aa698ccb1281a12846524cb19962126496d8dc49963371465885070a0a346467cc6b5245532c6a068ca51a1e503402880a108c625b402d84fb196240349a58839a5e206ec1a683511a8620e46fb4cb187120e2c02880a108c625b403e805b1082044496e8e091a55326601b84a108be017441f884110fa0444a61847328a250c42af80e3026e4f1a647c4b100f9287e1a7834b143d267e01885071c851d16250802281cf0aa4b7240019ace36944cf80e7000237dcaba8745191e127c6ea4c8f940a32923a2ca05194a1d1423180a300aa25b402d8cdf15af01541a58351006215b4085810d025a061494747459baa2b5c5028c87191a326c0c985010a861864658400181ce267c6d28a05191e00043a28dd5194a2b5e0318ad7196e4b744138111114e22f475789270e1e33e256bd3971a551d162148c99093e3702214c4a11ce90006502846501460d3c1a88077005a016421488ed19563724698800119cd10a6502846501460d3c1a88077005a01643a187450e7212649ac842915ae383a647c0e7133e323c6d241f783ee51ea69ec8ed1955323e66f8ad9140a3294294834d1bee37f4b278d43031240b441888a7191e4d6476b4c8f8d6a2ae433595b12ba2375256cc2d719bd2b5e16b8ce681cf267c6d28ed1204a003c0738d2b27ea599c6d982d51bf9039e6d2899f23de039a56ac34d0696323c6498c9712870d541e38b3681cf28141c5837d01be0584768902500b60c349f2834d1bee24fc652834d006604cc4a18ad915aa039c69e8dc10196127c160968281cf0d340998ad912860d2c56b803309425144414887d2872039c16088169da30d34768893f1bed3b461c3838b1da207d49ac85291dad3b46702893d0a523b424cfcda50a520e1c1c585dd133e))) (q (ReplayFast.packedGroup 6 0x4b5a935c4d70c0d155e3118556a493030c977872690cb4d5c30a8187026621922e7c7050b9d330e2308cc2a46f12aca5751d9ac760d028d5c12d241544960388e80a06f056c7ecc4c92b8d3f3e8f98cb69edb00d414780869e6301445964ee38e0a128417f93de9daf14c49cc92de9da31af43254ecb834e4882759d02500e60c34b18970e9d5f00dc088889f246e50c274dc9990cd60a24bac4e7591d2399e0078b2c9c87140424f93b29c67131c8df4e09939a0c4a6e6c6f7139a28da6e1c4c3237d370624e8fd69a6301546984d3b89e234ea6ddc4b92b0536ce25695829b5f144c9b44dad8026476238ec71d28d936ae26b84d3287e52fca364d9fa06e44040e38f9c9b333db41418743073135f6009801b013135ee21694549aef0b6c17190ea9ae31084216822e9907352c62d8c619a96320a62ecc6118b6352c62e4c618fe61fec3f68c609907201c6414d4b901a1fdc6a54c5d8fe61fac62e4d4b9006320269fc03d249211d269ec4fb192134c625b8d309a7712dca854d318ada2932693d33d107d330630b87cf161e517c5c649078bf6241c373499d8bb23302411c039133a208cb534d25832649444b145bb8b1a16ea3d9c0330f65341e2ea80a508ca5672668c07109261a1c04c4cc5907e22a445d9715287923c60d288f0995f06b48fb4cab83d2182a64ac621299d323601b847299171c342828532990f06949694c0b837a4dba5fcc7750c564f0259cc81d0df92c7e6078c0b0fea2fe2090c05306c2099208fc11f0242030231bd1691719154e35b863682eb16a4a0c40fb824605d407d855295ab47ac21680c0949f1484b0f455789ea556a092c557024a037229ec51b0a79287e02e955c86532c9c58f83291635264e0008dc292874f5cad848ef829207849438c9e910b109420f87ae8bc3015c1558a1e868301dc290849282df216c0b74059868201646e240b58a0e2a1a02cc3411bfa02d402c85e1069610a416982cf1af5027e04f802280b3178401e8001080a06140548835022206a41a5844f014e10a47e78059194a12840118d4b067e0a2452f8dd48bc317844428cdf00024b440d381ab128522160008cdf033a4b42372c4a12bb251ea2f0c34b08530aac32c825e816b10a405a434f89620d3a214ca4f1b490d3e33c869e816b37f405a84290cb20d3c1a5842900a60992214c5e1085234ea2f0c429167234fa214c00106960d440268e6687b713ec8fc40b59a6202d41ed84291a4e34c46fe80b507b632342f086e511de196444248ef87120e1c18a842908be00041a7834b19e2321c6628cd10a0a532c32c82f10d5e53c445d88c11172221c144890b114e098c3759609001e17ac4c98ce6910b32346b846e5991a2ce46cc45e1871202d41c383151a6237f41ed8429191a000439f834b132e47ccadb87e911de14c445d88b9117a21f4453811108e2325c56a8d071b3e56c4ad985e101da1b922f0cd1f059a34921edc389282a117c6938499094232546578c8b07b614143578d7d0a6617844438885107e241433580bb0dd646a42f48caa8bc31abc69e88451216377c375866b0bc235da69ec0b90176016c2f18d3c9afb1abc45d88c11172221c48591bb1bbe1bac05d866b0bde35de8d48caa9a4f32946bb8d191a4e36aa6bbc505299622e48dd8fd91a1d357e2509477273e451a05acd31191a37f46af80b49a4f141c02e950e991b00dc0208c8c816b34c46fe8d77000235f46cc80b5192f06ac96840b59a6235f41be8389057610a41a58c971b02349c05a8daf06aa30c264bc6d71a620d2c6cf8c8d1926325c1aa8b3e9b3f1404af588bb10fa11c42398757117a044445c88a708be00040fe806329e256c49fe95b307563c6448f826d0aee23f46f6922704921ecc09d4d99990e33146689579197d35f66988dfd1aee35f26cac55f1bd935f61a58659298e097c6438ee319a135de01e8b391abe19646b8c34b04be0a241648c9529e2367a6afc51f0d6a0e241c394589a97028c1a7835108ca545269dcb39197d34c66fe940d1a6234ec65f8d3f858a331269dcb391a630d2c4c049439b16350c6d989431a55341e6d78d811a4e250c69f4ceb94c2000265bca05073510161a6834b080932460ce92d8965b13dc59640b5816a367a642c4bd25412b5656a8c8c86830d046fe84f70cae49aa596c65724f90d0659683411a1d1016227840486830d046428c9100ae35c2648c4f7274e015c025802f00022ce41a6834b089e10140c280a9059e5834418928919250d061a08c8580a2337a1a0cc91165a015402b802f06820b3c6828c851a3e35ec2838199205a20c441991bb150e0bbc17f8d99196e127c5544cb780ae003c4748d809923015c0258051190e324c1728c96965b2cb4025805700a232446434c9b869a0d440e9819f02f532461678c92965b015402b8051165a32dc1678d1e965b2cb40288c9119bd250e1a6834b1285324602b800f00024e94648893d0376074c1678d911a7617240c696fb13393246000800f00ae4e9432b922b24ea030435181d3059e36046c88d3b08c2580c0c6883120592ce616482cf1aed2cbe2c986a0965b015c0288d7119d50f6e17883da949f1c5470549ed806e3b2a4c2c4f70cae1b2a1edc2ef1a31000600083db19bd000616480009303196452743db87b627b44c08d8b008a0d3c1a5865904c9) (q (ReplayFast.packedGroup 6 0x2ef6b12874901fa0ed4b0f82ab27d612f426184fc81bb0ed407c80dc963f086cae247818c122eacaee8bf68e931d243c08df5261a03f48fb938b2c4a1bfc2d8859f02a251f42128b1f17561824afb8f6505ca43d25dbcbfd0ffe1fac6074bb39dd60f1c5ed8f648f030aac3a481512b9e55149c580fd048a2ecc3c0831f29152ece3a480fd2716589444981510b6a2ecca3e48f991f219c25d9cbdf08420afc5e8493382a251f23ddc38d28f91d2607e938b2c4a0c7c4499545076a0d2c1b4836d14c6091439587490ec21dacb5785b102c2112410d859f0292419c1348bb7177a30445d98bf318062fec5ef86c70f26551c1f289330f752ef6a468bbb17862efc1f2880122792ede5f38beb177a2fb44008bb6ad5f1324b1240fdad4e087c07e81b2ad4f224cb5380fd0dfe5532b53d625076a5a5c1da836d0ed61cac1b488930696112410d821f20ce592eaa6817b25460da2b0fd221015603fc1b4552b847e09829c5d52b030a224c1da964b0ed62c7432c836d2c3e1bfcaa6922119c60b5c9c5561f876a54acb25876b06da2c7407c818511260ed41a583390842467c0a8961eaa57061444983b506960aac1b4921f01fe1cac055952b2345592eb12964b0b6a1a62b51c6ff018d5a667a78f5d1eb23d7c7ad870f29bd47de91091f706d15a5e2648160ad2716c4b12502fa05e401c820818d1e5d5a0e829913503223d3ab37c26b2919522e5728af115ce2bf4776c26b1dda0eb43a7948a9df33c0c0128ef8acdb1de4b33c77d0d395836aa6818104365834ae2565fa3461a82b12d6250ed65514b2f836901fe11f407e87610ece1cac449834b0d42468c36680ab084a54aca33963aacbf58943b0965ea3930aa44f491c8ac4b0ed41b681512c49597e155869f2c97576419c4b77971a2ddc2f98b0eac931964350563b8f8e455c5fe9635a2561ed48a94bfd981a30443f98c14963f2c7c5fe88050fda2ffa5fecc1110162ff2b12d47d0842589419c56339d4a45ac24e9150ac4b0ed4155921eac3f4884524818117de583626f9620a79f1b44b1193ceab8b108cae255f78c122eac89b4359949a11e426984d706b1579e3bd8425233d57764009190852b0eb4b378294abb310843be8283233d57165f781f0aa57108c224954d14915166395815106d949764a38160a1e70b54795502fa05e3b540c78ee8a05f0664a954bf78c122eac5ef83e5226d03761b6873101b92f6e5ed8bdf0fea2f8a5f7d0f302f50a1613f828504f1224e20f889328f92ede776874b24ba1e0a449c21b043e571420f8bb7205e224a5dbc4df09ca51625d5cbab175a2fbc2f98bfe975b17a42f38bf697572eb45d585e5176d575e03a8305017d57161da841f06da1cb41e947078e0e441438290fc8e0f1c4c383914eab3b01d405f559396e22c9c5898b7b1732564608d894f875a253aac6d329163909e607f959084eb09e413a558591b21d2c3c9957985a21eda3acc4990eb14dae0ad936aaadb0284768541b82b601c4259941aaabb00c4b7a55558d5e4e0aa2cc4d728b1554e43e937f08e550768dd8883016e170ca0e4db9838a36e28ded1bd25e154564e693daa4e701a42869272aa17146cac943bf838a36ba08fc52700d6030c04b809915aa047c1df54ff85fe53e2a70c5071136227c8dd88a7117a53769b7946d0bce14ba13ac2750059536e3d387e0a98b0ac4a7f51e58146149c8f254bf89ea5c32a4dc4b92aa9048e4a5843103e607e451b8123030130760df8b108c6718cc1214c1b8e5a1cec3344c1985fe307460c86dd18352d063ad87671681518602691b2a8bf130c5b54e9989063a62a01c1ad2805516644983d301a617643d642bb871a0dfc15d545589ea4c4e26194788c9f118c3279312a857161428e81510c42035425888ed1ca646a42df856f0cee1e343a392f30ba65b72a0cc607114e597a6ded5bb0f1229d44198dbd283150869b7939f10ad506645d8856a82b1454256956ca7af06249eb4c27a842309a9ebc9cb10625202928c1bf03124944a4052bf898647028dad2bf236a51a29eac5d5193d075e31085d503ad4dc62789370a783399ca565371896e51e2768c051154213e42918ed09c87018c721533fa99e484e2748fd69677539c59d52118a0e010405495bb0f12150c53a8dbd9b7a20c2904c09d013201bc99f4ed188c64dc43254aa189b23b42547c3111edd2a0e1358321241127ae1d9953493cb108c10e81f893c7278c5508a830be627924f1c9e3151e179c4f54d4ba426484262dcc5d18b6352c62f53b380e212a402592070132165434396e0a74f55849cf92f0a7431184031849f2bb94e5e9789389a73e53629b4c70d29e1475601a828f23a94d560c9900690cb06fc4324c5d8f9a317299ec0392d4d02260fe8088959b0a6c5665335853e592a1b3c65d06cd4cb6230969890b300cc42c4a4f9b42293a959c4612565256e289895a880b06ac202532389ea46fa98bc0d326a94c3e0c98d66a6171494b124d638002358a554c50d15514c2628e94da8d4f18fc35347ad814a1eb2977c50f29b94b6eb3694c4a5af1e9c27752cba8c2549c062529f90ce4fe2947c449045d4a260e9893c94cf01540a8856d14cd4a1e02e82ff289d49f68dd88a72e6928ee0e28a3a87c312cc1f052798a0e01749d0947aa4e71bf437b82ed0cd64a7a936c6390512) (ReplayFast.packedGroup 6 0x2445f380fd05ae17968a9860d2e9103f62f2809117ce023c1fe83ff28ca519c5b980fd04362d3616b836b97ce023c8538193203a0d84ba440fd87fa0fc41ec80fd0d8e0dacaa6817f27e2407426f84d7231a064c29c90a722fe113c30986f58592447a1b5c0a707fa0fc482f8df903122ff41b090a7100235dc227912881fb2e445a68b1110021d2c3c983c906d603f22f2c0a701222f9c04783fd07e20ffc1da87790ec217942d086f502c20dbc227821b088e18348cf829f259a4a8c0bd8c7d28ce2dcc6fc82e30d8e39ec884849d16c937e680e954920bd31f68a9897585c643fa37ac5e5011e0d8407f80a717ce4a74ba482e90de9179604883958ec20e52156c2ad1c250e561da815521ea0dba048c5b501210d0e1ca960d0dfe575a048c08f0bca113c04884c90dea023c22783b502c20d841fe8be70156474c1a146ff963e07d42928c8e8deb023c22783b502c20d841fe80ab17ce568c87545e58b3e16c404785e52bce1bd410d84470c120a6c6fc919e8deb023c1fe938b17ce0ed404880ab27d635da2f2c3b5071a116c26183b5011e0ff45f385b10b3e4e2c1c6821b02a217946bb808f07fa16c42cf938b0436056c0a883b517ce0e342f28c7d053e25d437a86ff2b3925d62ee85232b2625d48ca82d71ebd31f61da808f07fa2f9c2d8859f27160e3410d81510bca056c1ca8b810dea182430387a90ba21f8c1a58d7706c622fa37ac38d09320ed4096945905361f9437a872d06de0a7c33d87d513d231f2a2ccea51eb245f48c88fc500621c5476b45e59cfa02c41b784d309ae1cb430387e505361794874538b97ce4e2c85c82d122354e2e9c5808f076a4fae1b0969681230ed407f809102c14e2e24c8be7025a056c0a8911f0986446c73d9001222200cc38784bd21fe0e6c7d08ed78a0e3b5a6bbcd771eb64d2616e8f0ea43f13b4a8244eb89d613940164b93a43e1a825bacb9516ea11b45b64b7396e62e4c2368b6aa633023c1b08285233e11146a549e5aa623bc213cc42304f2279294ec2c91a95487e13d8696a3ef0aec22d429d853a54aa13cca0508b5090e1b0824304f1456e28896e2a1eb0ac4709c9e91d0135263bc877f053635247098c0f981e2ff2775c2c9223126464c88626991f0e54b104a4394864222609c07517e530467af818d2041303e6018b5302ce2bd44008afe96a72d4c4008b4a98072c3c4008b1697fb2bf45a8816716292fee57a880115f92fde1288af697e70e341ca8bf297eb42947ac818920b92fce051827d23d52f9e04783ff0d992e0603a80c096ef43a488c82db1eb125064a090b9140f0b3c790494185920b14787493989b6135413a47d789da139c13a43c9882e0f2220ed53f12710f9e2f4841d0fad03f61f387b881271e0c503861a811f023c04983b523e1024e047809316ee298a06ecaf10e9e2bf205fc06b017d024e04980dd128203f4af3808f17022f9c1698f2097cf03f404980dd1282023caf382c717032e0489e8aff16021fac57e4bcd97aa2f443fa8bcc97670c845724b81876a1d841b68b7782a2116258cc74f0ea63042586c93b2691250610f95328f030c84b374369875a518a06ec3b501ba2504a9a92d50f8d037607e80dd0846579c0478459043e08941da815106d20db40278761015a114c57a8aff0f0220043f78c128f031e048c8489398222ed45e18bf52b222fb2049c0dd0846023c449809309ae2c340bf4093811e024c586c21f08b1024e0478b0d01ba108c07e95e701261e0657a8ae30bd22c02049c09311260374211817f02f60ed4aa6836d0ed61d84aa280db0bb20e441a5836908fe298c9f880fd28ce2bf457a8aff1002456a049c89301ba108c2cf83b52a9a0db43b08a6301fa579c049878102c1024e1da954d06da1dac049964a8f03108c1128af50f022bfa07ec08f01fa2c361128458926713ec36540fd811e03f422c45e585ba463207ec18501ba108c1c880fd2bce023c4499545076a0d2c0a8836906da1dac499817b02fe4c649f880130036137c26b929d015a179458685390b3e0a6c89b8f590332406a586cb19202a406c7ba8b0d20412c665bb96c103322c625bbcf591ebe3ce47a7829b0c26167ca324b19a27a44dc89a8b0d8c260bbc5994933830a0da4910902e8e9343ec0cc90008bcb43ec80081991e41114e26984d70c150a6e5bb829b16321794586429b8bce17a45c040dd876a023c06e40fd811e0ed421080dd88a651648cf408f876a5894b53874909b6135406e85b5011e56345f380fd071a0a6c4998368853703f414d833881fb03f4b4988932d4e03745f98b1f2c4a167c9c595e72bee2eac3a484d709a6181c2da8499076a2fdcb0f82ab17664fac01184bd2c752fdeaf3874909b2134c37e96a701ba589426a84db076a023cac685b506ee467c2248bf70c6a1a625fbc3b504f200b41b4804902c118d631a84b10d012fce3a4808f09a65a8c3a484d509b60ed4b5380dd011e5634b1285b517cf0ccc37fd5d90d31023eb1285b50b3e5a4c3a484d709a603f4b53938b1126023c91086ff00ea579c3028bbd175657dc1698bb2977b086c3ddc42303e91bfe3a484d909a61bfc2108281177e50cc18e46ffac4a03f40478245177a16d49c5831f2a8a522a047c36902a21eec1da921f0e562efcb12808f0e92134c37f80c5191d2efe2108281233d)))) (q (q (ReplayFast.packedGroup 6 0xd2c2b288610c661b449e78681091a487a142c08f07e20ff407c831f06960ffc048876b0b4e0d84222859b0c522c7c051919f10c60a12314c0ff044a169c04783fd0c52118c8ba847906b2136c3bd839d09ee4c62314c08f06c203e42d3811d01221dac1ff834b2d6a1594b9193ce8acb023c1ff9623103a089426d84d509e62644af38285850a0e7220cc17b0e450e7608e869e86330c6404783fd023a2bf218cc11d011e0ff42d383f107fe0f64467831917862eec5e087ff14aa1e0a18cc08f07fe0ff408e85a7119e0ed41ce83f106322f846068565176e3054aa1841912411596112842108b6166c3c892390bba224a18cc3ad011e0ffc1fe811d044a169c46783b50842116c18f95d907e20f641a585650ef6579c2cd879124725c6413485dd0fc61e3c31487ff17d22fc418c8bb08c530eb418f83d92a8624a4491887111b255e414b4565875a233c5db95430ea624a4491887111b21e0c603826d2b0a0a5a1cec08f07fa20ac5dc839d0b622f1a1cec08f07fe0ff45e983f1178a1e4c08e8bd10e9608941ec83b50f2e248c46c839d063e116c2128bd505961fac3db439d844a169c04783fd179204745e883ff17a61d2c3cb892311b2263449488711242480c1d6877107e22f143c9834501221dac1ec83b51236497c14b807f048a05842cd80df1796151448a85650c5211ac24e8669073a1afc5d287b70f221fac5ea491b87fe0ff45e9826904da579c5e78bd50efa1fac8cf8445223d20ae04783fd07e220aa467cb190e962fb2415c2bf15d51e5e1d687868f23109411285ff04f21f945de899d02c1122e04881552a3d10663cb841912760afc2458bd30dba576460447838f261b143db8b190e962faa3a9cbdd17c22f8c5ec8bdf0d8a1e4458c8a550f6d10763a5841d0f711b7e3a78782823b16cc08e434385920a8616790b884fb1c3c9cb411d8696023c3bc82a101f20ff407f83f1076a0d0c08e4179a12a05e47a2427594863ce208ec11d0dbe0d2c04783ff01221dac3bc82a1020203e41b085a110c605441fe80ff07e20ed4aa6827d09a6136c26b86070ea60a6caf3924704ea0ce23a9c0ab17e909f61fe83ff0ed61de41a580ad279e365c415411d8dbe0d2c04783ff01221dac3bc82a1020203e41b085a110c6054407f85b5076a108413e80a1014a136c08e8a1317ea4f3c23c89e318361f9236fc08f054204042d086df01be0ff41ff8ae315e22bfc5798af50236179c3a988cc84fb10845df827c90c7118c23484d5279e19a236fc34b011e0fc41fe82a101f203fc3bc83b50687108c8cf8b1f00ea108c2d081510ef22c441a18bbd248e149430284e517e50a8604885b5011e0ed490685b30b420a8436f81608417082c4318193111b0b2483c48638cb24004171901c84174fe44188837237621a41058f8f20f242a44ed90948417084c10581bb175a18247e29119231e276c8b548618d6a2ce2425cb4d1e711c8e48d8ee91daa061c77e46df87fa096ca8f877907e20d2c91092091afa108c212844502f6196436f891b29451b7e3048bab231a0b5ca5142a18b4216cc048951f076a48342da876b0ef2023c1fe83f107fe04b41a5844f0436111c73e815b233e09a43418659259a197c32682a10bba18249f887231096181c291831710c22b9457f8ae315e62bd457d8af915ce0cb408d88050dbe1b149e548618a7e37e4b8e82d723fe3d3c2508f3890971ea48f147238a4a2e02150c53f088e113c1fe83f105421c8c14d8a3702fe37e4430884b1822418a430cb13170e179c5bd484b8e221c3c8884723a2a20e6c88c963328b10a861fe82a12c662bba150cae315e6179c57a4091812216b404881011aca023c1da82a1089e11140b0829d055216acb33919e839f046c2f381cf10c62184467888d0af61c8c1e4429d80920a72150cbe7054217ce16496848543023c1fe80911aca48847908be72ca1080e8dd884a81fb108c21289908123024415080ff08fa023c07c80fd07fa0fc41da834b0be602ac79c81511dfa2bdc0558ce304062c46aa6962f163e296c26f84e51825080e0558ce308fa3ce47748203177a2c7c99994790a2e01d426a8bf28407080ca32861f183a3d6257bcf4f02aa38a42508b648be7024415080ff08fa023c1b080fd17ce0ff405582ac872b141c25091fc855b3d6c79c86411e1d0a8607e8091011e0ff41da8bfd1722058492e91291e724e2c150808f07fa0ed45c88161225203f476a925d1e723bf4048839517fa0fc41ff820328ca166c15685f3180a1b1460045f3830e2de4774817f27e217647b98f590be62dd2156cc29175e30ac0c38ee902fe4fc42ec8f731ebe1fac61642039622080c57b42a1811e0ff41da8b9102c244a407e8ce301222f9c1a5842305423c841568d76a717190487a8f0e8543023c1fe83f1076a0a845028013163d352e1658d4a9723023c2278bfd01fa472473e8b90a3930b2c7904bfd81fa2f9c04791c9089e3d6c73e8bfca3a7445416290e2a39303f45f3808f07fa0ed40b08f5b225301140554bfd9e0e446a5c8c2cb2d1d2dce4c88452969b40240c99088926340740c990a68bcb24c4853436b8846108405f42a1869611148e4836f0e560a8490440fd81fa089404783fd06d62d3457b436b811e0ffc1b586c70d862e6a1b5c09101fa08940478be707fa17941b5946681fb) (q (ReplayFast.packedGroup 6 0x36946b18d611932576c9e88cba84f7359c1c58da5140a0e1c0fc800100fa0d341a8827b1b9237ac68a94eb19ce00f49768d4703061314b65427b800209ec6f38331898a0cc4a758cf086634c8c66f427b9b4a2814687807d06960d4403492f1107e20cc13d804702aa04140c293f91b8909ee4b18d2a80fb369403e827b1a620cc213dc27b066329841da427b940a0dac0538743071213c4aab84bb094614ecb65853f0d0213fc28b861125ca0d6456b87231c1634ac1c38389063a2b5c1c581f904f6346468a8d0306d2340213dc73f070e1fa46fb81191a7235cc0e38c1882330714571407d9b4a0dac13d84f100fa04642f084b9073a347c8ed944b06d613c48ed8d0506624c3c6a880a9106246ec97894791b210466698827a80fb329413d83311ace0dac13d8373083a4dc403e8118883b06140c48c2480fb09ec25c84f10c2214dc271846306e60e241c5851500fa25b402a8351069a0e1c1b5937103f2137c0c18df71a1e34ac8da8d42823300ec08c81331a6234aa08cc1192df9106e27894788833188caad437389e20dca13dcda51bce01641b580a70bc20ba413d43c98d5219ac28287050dd10ed60008de6875b06240de8ae2873b00c401d8c9286e712dc8ed436ba3de337a1b4c7cf11b50d661c3838b069a0d443128d3103f2060c0d843318c4a12dc29f4319a69e1d649a84315838a3062160cc5d1906319214ac2c919ad09ee16b8cbe84f309e41738d8a84f30e241c3837d0716290212dc3152b6d090e25583408437165423c41cf894253ca09fc5030c2614cc37085f6823b23a400784a7239e136435e847908f6153c56240ff894200dc02e85070d8614c49ef8ed729e622e413583ab237603fc5414101a7be3b5ca7888b904d60eac8dd829701ff02dc43680fd8836045491740f98cc2193a06ec4a11dad024602e9452811f04fc07e811d011e0ff41f883ff076a0d2c048816101fe03e405581cf088a283c0808b11233e037437f8ee9181e3d7a080c77b1ad238346f4861917122e2c3f58b8c81bb0d2c1da808f07e20ff408e80fd012204fc0b080ff01f2073c080836116220374a76975281bb11141fe83f107fe0f641a591a301b9073e04783fd027e0ed4048816101fe02ac1b089408123024404783fd076a073c73e80ab01fe48320e7c08f043603f408e8091076a054490681cf0efe113c1fe83f107fe090c60783f107fa113c1a5825b1e423ba40bd817f01b6176416586631eb5096e164903b02f605fc06d82d70bb2198c88d4243a23e0b247af40dd81ba2fec57f41cf81220ed40a8920d048a547c047821b03fa03f408e83fd07e20ffc1ec81cf15fe2bf45758ae515e62b8c3a58771075a0d1408d84170f0e1e044908ae7245e57641368af8839f073c5a58b5116922c245a985e71822418c9f89190839f073c5818b15162e300c1d6841c839f059c20b825b039e090c5c5425b96fe090e3c981670792223c492824317122e2c59283ad0e961e1a121c417039e2c8c5be8b7f075a2004198413f82b604fa06ecaf115ca2bfc06e8afd15d61ee4a91836884170b2c16b8f1a827f09ec1da808f04f20d8424580fd01220ff41f883ff0866488414a82c10722108c2128421088a04fc00d8418827f488412d812d0696026425f859f098a12cc342813f10961824391824301b605fc26f84e90bb21c04331820b2d310b061da8295011e0ff413c922104f60d841f8872317de006cacc427b876a023c13c83610122096c24580fd023a0ff41f883ff069609ec2ca85ab052a02646be8b1f00de01c40bd95e70c122eac16084451a924822160d22108b6108418c911f207a442c79190031f4641ec5ed8bcd00720b048f4431997662b9a12bc46708c615c2121c25b04ae1dac1a59329243e13ac121427b84f2024412d848b01fa04741a5827b084213242db877f241109ee0478279048a122c03f80fd023a0ff41ff827a852b28141b5845a84f72b9c5728aff01ba2bf457a832104d6200414a427981220ed40aa920c84871ebc4e240fd812209e4a8f8155012209e41da8259044a47dc15183b504f20d2c047809104b208948fb844504f60ccca8f80ff0b360fc42d8824301fa169c3b595e7233e1be439b866908f20d6452684d303e2123c18c4243ac5e0a14b65862681fb024413c951f011e0fc41ff96232c5e023c1ff8225076a024413c9623103a547c07c80ff0b620d2c12184d909e624e407e86272bce467c22d827b0b3646a437b860f03e20c6618c8d688487023c1ff8225076a024413c82592c462074a8f80f901fe500c2d886d127ba14ec07e862709da139c31887d70d0e116c0aa91a90486467c03e8ce31b0e0c6670380891bb10a162ea962e84f30ed404783fd044a0c64142816122521c8c1b985d504f212321b9c3b5011e0ff411282850122483412d816122520c6439183ff07e2169c32c85b10c221dac31c834b02fe06043c8827901b64d9c30f837305ae24c21b9c39d0efa18bc3a387af09b227cc23c884b1daa3d747a78f5f1eb63d14020870309360dca246c5b101221dac04783fd07e20d2c0bf85d70bb20e743be9374850b16c4047836101fe08942d380910ed60ed4b91828508b6108c212839d0c5e1234334859b06b1123604883b5044a023c1ff876b0b4e0d84b91828508b610841ce862f084a108c1c680f901fe) (ReplayFast.packedGroup 6 0x2ebc5db4693975a118c2328b2b17621a4c5dbcea32292127c7474693976e259c349897f065a25425dbcbb112fe1c4c27384d50d9e46525d9d4331c312ec65d6918296572cac5d7c017003e49125d6c4d509ba54f25d5c46322ad03e627b80f8918f0e0c4634ba58c2a2e46a688b7fa5d222e25bec2ff28812de63878709224d2dd62848069038a02dc4f7d2f513dd07460e880d696cb140cb754b17831a402257ccb1715f2065c0ca8ed496a7174c3314b51a20a0bbc7da410f9d923d34717810f28092d2689e82df223d1a7e15b869e967346f44b14271894e473a137c27104de2062591c18d1e412b060768ac0963f1e7c200923096333c1416b90b0962f585477e4b1185924002586c2d720312c2616b909e96070dfc1c0837d070a0e0c9414af995f24d547974af9ac2a3bd257bc5d50a4a32aa57ac42308420312579d2b70bf12bc61688ea695cf3f740c68ee895c724949a04ad9a636031a560c3a12a712a0e0758ac087ab0f540c68ef7030e3b92538d34124c604ea52ac04327f5199637b82830df90a6627b86650d9d09ae207826b074a0a62520c6b50ded284e2e085b90f16521a4f2d595196d278e096969491c72c34471491d9a964a7448e8f12936b1afc6a54991859243fa4c6c04b149925b63bf92229277137c29cc4d70a7124e601184992ab124c60ef822a92530d84b698120923731cc63a880318a923be384911e845b4dac0ec95a4831b063411688ef207508b60c68193206608b45308e4891df06340c99033014e037c1168e49099223bc16d903500920ac432c89e9242d00268dd86a5110600248ee48d98efe1df424742a38a2a12b49ec422d831a08b41519053032640cc48d8f8311b2417c27984c32815246e0c6822d2076037c05388ef05460634829822d2076064c819862509864f64270891b051e40d432c887092370634116903b00ba0a8c8298039032640cc31284c309e6560c83091dd1082044441f9293209a1184b4d8083208603843998817046e40d2477c2e31bf108b605380df205e064c0c69033089e0a8c829818505ae417cade833b0c4a08c4116950b1af50a8e0c68193206623bc48d82a3209a350c49490430942008c495d4f5149d0a8e47780a701be40bc48d8193031a40cc2278d451a86061424f8929208654bc42b861100460cfca7a822d0546257a494cd451a86495a490c71520c5246e0c682c9207523be05380df05ae37e246cc2e32075233e335945691270c8ca26487189e61b3a431c38306fe07e22bcc0ef0af121860d692d290a7139c26a86d110571ef43df89c486db1d9c1b6462f851e00d431747d789f654423dcc1a522e91ede30b94088f2f108c0fc47938f9e2af437684cf0cd617d42b996e08f232294417889b237649a23c3c8ef0b7d1e0e2ea817c8f03148c44d92130e951dc615b8a9d05491d6603884b50135180617f86fe8bb7017428380370942558a2aac5550c02176a3a9d75113c91d3ea1294688c1b197c25e860c82df51a40e385c9019605bc41f474b8936226c44f94cf117a184442b40db81b65aea3a1c5170ba213ba39cd5e328fd1cce25b92a08dff128402e8eaf1082513a370cad503e919fe27991de8cc300dc71c94308c9f01ec33f84928c6714944da4631a8ee37b4ad8462f80ba50c441e91dc8c53560c33c95708bc3131c99145658a4e3aca2a7c0632aee021a29bd40f0181142e3de874689db47ac03983392c62419a275c457257a107c0bf44e38e9e151446f44db885a481225cc403249d128e3b0925a891b1d841db836e827b045c2a280ed0afa490c09e448ba9b623d4368441d856e542215cc10702160d840da42a5854a01bc03682b8854b025c04c82a52371101628385051d8d0ed603e839d84f237121b4c4010f890d6624e802286a31274a5d43158d5e142c4294279862a09e402c8de6862b5b1413c84c3062a146c1ac431589860d4413c8da507120e1c1be838b06d2145c28a81f9062a377468b8d6d1c1e12742024315870e145c28c851509a6130c1c4837d069610a48f0839d062a32d4058833b1256207218ac73f070e1fa41c487430d020e2c0fc8315093a0ed47088d73080b071458543b585fe312462386dd18890c5639f83870fd20e243a186811bb6358418a8de0873b008c24e82cf1b010da6261827906b353346fe43518232329213cc27915b213d408c970b06a209e439986bf0e7e130c3e0971c86a3375424e8ca4869b1a94289885284f3379c13c8ad8866301749c142799b4a000436c840504f104666d280e702320d3416b8330869b04641a680591b0a335a08cc1190dae369403e87430e660e24073940d193219a434082b72e6d0cc61a6833119ad0d361a88da502321b5c1c48739098e0adc1a6853f299a027428a973286a3369408c86d707121ce4aed82a9098e57b4528434d80fa1ccc6d284c7056e57b4b5a427b86aa313a08cc1192e0a09ec1da433199d6369208cc11904f729846d2411984f604646ed93431c210466000827b02320cc466b8c991b9d046613d8001023237bc9a18dce82330d6413d8da500fa32b4262838b140a0e1c0fc834d06a25b2c0c181191a324f5c6a64119a37e136c8e08351069a0e2c502838703f25b2c0c180a71baa576c53883690e4606c408c8d0486d3029c1c5838703f229c439181b102320b4468b435984f6))) (q (ReplayFast.packedGroup 6 0x1354231801700520f541d8853b1392138c22b83f107fa02b40c08123139e28341b08ee10ea6411c0c48f3c824700a41ea83b1021e1ca4231853b1392138c22b83fd09ca0fc40c084dd09ce50cc1a589fd003e1d844e287af0fb640940918949130e25744a686c502ce411a29dc53b0d2527567708bc693270aac9d844e389ce13741f9c4212e610f5608784e307aa14ec3bc8729021e139c272846313262b2c5d986270f16271444283f30f5e1f6c4e4c9c90e1e1c0c8a749c9a29a1c248ae480184aa433a275c1a10346115c95e841f2c510f561ea84eb021e20045e58a0c87ab28240878a11002e00a41ea810d0b5a273c5e6880087ab28240878463141a0f544ea88050b662722508ca09021e118c00b8029020a283427583d513aa26e44c78805139216944e180ed201113ae1de877909ce139426a84dd2be613ac4ec8bbe941b282408784631096273a504c4d5002e02b24fec729021e139c2348463003e137423289fd08b60e34210842508461bf40638b510d0228345088a090dba4414388915c93fb1164394802b002e544c4fe84d5002e1004056891c93fb043c21983bd077227f41d8845907b2118c87f832d144a49641968abe97931ca43448bc9089e118c5e24bc98d121ca42318bc88bff17fc4a54bcd88c62f0c5e5c017005204142d3810c8a77135426e96b10b5e14ea5e4d12d05ae43ca5e3cf3d059e433a5e2c20b22a52f0e58b8f38977f1e2c4e24ad18eca15c246bc02b002e48d2347c6c10d1e2992401c80315a21ff454f480390121fc4551474d9006260a322c74d0c56235c3224b5196a20bfc1788f9c977b43fc1778fb09773108420f8955057e25724fecbb913fa27fa5dcc9fb0772294a4fec7ff13f92ebe1c091f097571dec3cf89c4969316d404a4729821e139c26a846324662d243948dc510a51ca627384d50da2118c3bc877b1afe2eac3948ac7157e1fdc5294bab89aa118c00b8401015a0b3c6674b4996922eac27384d52466118c00b80af059a3c225d5c463002e4fd47954b499692118c8954b4989ce135491982e508c6432a565d14b0c324222442c4e709ca0ef444284568d831b045618abf1006294a4e9c4e312fd20064008a9b153e1ffc54b49cf93aa273c3ff89d290032004561880b159520064028801157d2ad63cf8729158e1fdc55f47298e521fec4068ace93cb27943fd880715a1279656387f115851ca652e87f314ad1bd63fd898a8d831b0452c87ff14ad1b06406880715951a4e08784e393061ffc4c3410f97561b048ca8ab5021e447c27384d50d9e196436882db1b3636744158b48821f139c26a86cf0c721b4455a803d175e043c18f82790d2614a424d878908e6008c44d8025114e138c394882b17711a4e27384d50d9e196455a8baf0dea1a4c24e802323b60b3c8734693863e09e427384d50d9e19643688ab50d2632cc739882b05ca44f237acab509ce13543678659059e130c87346c185ae1b0434484630056005c7a086f50c7219047188f168deb118c3448f41175e1a4c717849d006e11cc452882f175e1a4c3448e2f00c6118c7a0849d006e043c78286bf005654a416a913d25ba021c76e86df8512538a360c2cb223d1a4e23291710d821a4c37a8ab48d831a247af846322ae1b044f2913d032e460c27384d509361e2431c86cf196e008c36f911e93cb043c85586891ebe460c5d5849b007a2efc087800109ce13547068bbd20c6062497687891f9618e436789e4977f118c8ab918309ce135424d8bbf2042064c90887890c721b3c65b80231faa1c4c88f4bbf8a0229d40c99020977b005c01481550346267496389c49773065c89e4bb38056005c00f802912e12ec68dd88a72e292cae4bd86dd13152ad63448f5e8e53043c232909909ce137450280251cbe42ccad8866b15691b7e89e810f063e10d422c89608d83043c8554693802e007ca23468989aa005c05744e389ce13745d942f5851a0a4c01b85db08e211cc03485070e264f84adc894327be22e445e8775123e0bd48dd88a702223c6447f904f20190f0e38695ea81fb03f44368296876f126c286803d08e24fec44d83232851098e24d850d1b7a4fe2087c46322ae1a4c88f810f17622cac1db8023002e4fd47af410f89aa005c0578693223e2ec459583b700460ed47b48a6108ca447c0118f4d1d9201a467e802b002e38bc01b896709c611c4acd8473021e3c5c31c878f0556098c4e283c312a1138e2328f4d09ca1374a70874b1ec9043e88f86411e2e0aac4a8863f0c7633dc232810f13061674344896f12f625fc2a2870517f1043e67b8cfb0dbe3bb449184e3021d0f0e3b3876d0ec2261c4b589830d823bb49ef43b79772007c26e8693223e03040ec83b507860edc3948e1505a23672394c01f09ba47ac182846908ca40943408ad51592468c39443b7803e13748f5830508d2119481286810056005c155837704c61a641db8ac887872ee434983b5223e13542348463078619a49e68bbd19fa0b5c70a4bbd803e13745dbc0c103b22eda5ddc1492d390f0e00f84dd23d60c1406081d915aa1cac3b5875d1592468c228814907852ee6349911f09ce1354919801f09ba03040ec83b5177236745db4bb98d26447c00b93f5003e137406081d9076a0b3c67e8bb7a9ea2b225d7c46522e12eb611b828f27412cae5d6846308ca) (q (ReplayFast.packedGroup 6 0x9a40774107880e169413283bd0ef2059c09180ef020e221422b8387084a27143ae85af065d041e20385af080e1694132812301de041c1f68b6d065e2a0451786910d0616642d98a0315762a444d6839f0279041e0b38265080e0ef4923877901de0c7c13c88530b4a09a42038265084a059c3ae89c927ce0e8c0838948868b1a44134c97712ce11b44b54225838e40ca083c4d5002e00a42d285b3020e17fc391416784ca0fc420385a5081608940b3873f0c423dca112c1231315059e22383d9044600a42d28017044a041c272821d02fa0ef43bc802b003e11942cc812b073209a41eb895d02ce123414f85af11ae0984341897f12de259c4bd86c5090645b20b3c029002e041c272817d02ce27744ca89b91506286a0b3c029002e041c26a80ad09ca05f41a28ae702ce25321a2c345138626c44c789c7082e0e8408a8ac10eee21ea205c2230052005c112810709aa02b4272821d02fa184481783a4880f043c0158017003e00a44bf880512e10ff624e916c84cb09944b043f19306043c3ff897e874b2ecc11189488247048c4c3810f0fd6260a091c7cd021e0e941f885a507fa0fb40918a2b01de16642d785b3151a29a44d4846d07422aac348868313fe04f455b43ed8b4a0d2c1f64123821e1fb41f885a507fa03bc51285990b5e16cc5448a65134a048c1d086910d0627ec559813d8102120c09e43fd94fa1fb453b43f187e21fb43f78a9687e32b0c3fc8a9e87db1de427384e5002e00a42d98761138a1ebc20f83f127ce041c25143a584ca043c52c87ed14a509964c3810f0ea21d342d283a5021e201c077812304c90e960878807086611a423386910eba1a0c2d989e514ee27ec4d28ab30b3248941d2877504da2a2451c8545022e0d14206837b11a615f4241868e865f29b4557846d150109962d78a6482472a9c2368a7681df043c231812304ca0cbc1f683fd080e102c2bc8693201216940774693821e102c3608265080e0ff43f88a2b0d2620044d44693865e043c1f6840b024616cc2bcc80314ba29643f78a4a88170cbc3ad840704ca061439484e709aa118c00b84dd0f8e1f044ec8992880f0ff41978265030a005c014869287fb09940c2872909ca1354231801700520ff43e181810f8e02b42bc8bc287fb043c1f689e5065e1de41a58761138a0fb4132818502461ca408784e709aa118c26e8a5d14b21fbc52583fd22a627643da912a87db0cbc13281850246043c272846908ce00a420583ed14b2101c3b0922503020ff4525880514a5101e1978265030a005c01484070d2754ec08644078246102c1f68a1514b20cbc13281850e52043c234846308ce58d420392250ebe273c522440b865e1ca434943ed87da09940c280170f6200a4197840b0b5a04342318a2b139e29f2205c80907db09941f687b1030a048c231840b2255202613281850f62005c0148105135228ac400c0e913f91ec61978265030a043c272846908ce00a43b0922503020ff43a8c7511586204454f4751900e202454b45ffa5a612321fec32f04ca061426a8017005216cc2d28107091a4b4c1fe432f821e082c19743a389ca00a40c085ff02f9082e10583a30ea209940c284d5002e02b40148265030a139439487c303020ff23a8c72904ca06143e3857989aa118c00b8a0887470e8c1328185002e00a4086876502461ca408787c117961e7c40087b114950e8e13281230e52118c2338a0d142a0e8c3a887c707b24d0449192410af22b445224a0d821e118c23387f715a209940c2872909aa118c00b87c713fa03bc50680ad10952836132818509ca00a450681812b5a252a506c18509aa118c00b8993815a2f0a077ca8101de28ba3e1c7670f4a0fe43e1420b821e09940918a571326061439484d508c6005c23387c704161d942b88bcb14130d8405689d484171ca43e38265030a139c26a8463002e13748a98a0913b202b45e1820b11e62752504ca7b0e5209940c2801700521f043b38a29021a03bc4fec4632011264e4c98a9a939f03bc80449939022203c55f480190022a8c3fb8a9a9003203c3fe8ace8f631fd452e426584ca1b06091896084cb252436082648e9b1d3408746c19002043c40488070f62048c01580171326098434786c108c6007c232868313f62a5c55985b30b3226949058a8901023a1a4c9c463021e1ca4b1a880713261a441558aa721fe2f14363843d035642324c9c10f0f620cbe09186c084cb25240918729021e00ac00b832f130e1f1c201880104ca1d8c55a87c090031ca4231868913a90cbe400872908c600ac00b8993139e2aac13082ab15860cbc3619102939f0914087846908ce1a44341875d13fe2adc4f28ac3074a0cac1368775244a204414b8a3d153e21b41a2840d0b66166491789a9022e2a324c9c9490e5211a423189cf13261d7433449cf88c64c3424681ad13a9264e4008aab132628aa400c9490e52043c3e3875b0806272440087fb154e1fec2018a25080600ac00b875b139209944c9c46304aa432a400c9490e521f1c201802b002e1d6c4e482650f821e7c2318a2f13262abc3618800939311a423186690d224ec24c9c75b0e521f043cf8ac68d271d6c90d41239792048a29dc3a301da29c21fec4631785048e4bf872902461f1c09189fd0e52118c34483ff132627521eac3ff23cd048e394810f09ca) (ReplayFast.packedGroup 6 0x249c4a195e127f653c445d88b9117a18ac31f891f234e229c08888f711fa151c9fe86c111be234c08b8f7090574ccc56c480394d6429a3b6d06d02761db437a831f212a1afc404849f0a52200c85480250e12008c78248038cb249d4a5c82ab0d6a17a40118d3506723ad4268927302061f522f4c42929720aac2f4830d1a41050e0a190ae89db0c3429384ec8277425437a88030276429c408c70f215504ee836831f0556422424f8501124e22e445393fd117a04444a1804f00c6118401b95e127f61b04a7886390756045c1368261052e08cc43992270f6604ea404c501093e57849fd9437128653c43158757117a09b408893b907561b02401c6f520da200696a84fb24660aaca5c86590d721d323f8c7b302cf059c46447ed80c6140424f8461124e53c4af088bb051218e49e147ebabc246949fd46f58dea429c16590788f87229c76695b08deb1bd44468efc8edb00c401b8ef68c630a3431846f58dea42543e1876c8f1f00d4031849f08c222ec45c88bd13da21f440b88a702221e2c23984710a9256c404387c50c861e3c5fc47c3806a41e414794f10f631c54855476da98e41b237ad27f0de91d7e2398bb111351bd684a875f0de91da638688ee8ebf00d48549079051e4da237ac6f521291d3625c825e8e5b592413f86988057140424f94372bc24fec4a188b9117a1d5c315826d114e04443238ded2c121b04475811700551bd635f8501093e42248549079078600dc38689431176230445c88bd2bc24fec31592b31216229c08887570d5e0bc432396090d821bac47581170bd600aa325c35506e22f5a2dfc01700a22a8427c80a1061a149c27784f900a2192c3d486fc89d7170427585be8d1b017428388b9117a46ec08880b9016e50c496f82fd05f6045454246898a52182e01290948bd3149c35a8429061a1bf43cf84d1249d16ae35782f129922af21d9c9971e9d0d1e1a3834910290dbe3b683b306dd153e05285d913f113ae3b48a1c89cf146cacb44e5806e11d2271c74d220e128473b40f78bba071466040f581ee000c07a44dda73e0efa26aca6f04c911a61d9825916390c6e5d7831a88cf005c217824e88cb005c51b92d70fc9118e24f91d4883f41e40c4903a879301dc9f2852105da0f2424b43f5895651fa082c10d0b5604121d2c0310a9d0d2e01d92ea868b140442b939306ad0bd628089ed0a5d09a6ba48f5a81bb00dc06e4257917250da105c2f529e1081601290d68247048c24d84a11d29048e091916282830694aa7410f855619a2014c37d070e00a2083c4a12cc103be077849d09363a82077ce9709424592014c279063e116a00fce570936396200bc10f01de007c08380170052082c4b0897f12b2050440691af130625342d2875b0b6625ac5d5894502160e1c076820527b6188468e420b820e0d2c3b38bab0283043c00f89610dea25fa08dc7792a59040e3cf90c481df043c4b9801f12c220444bf401f81de082c00f83b11772115200fc11b020e007c4b5876502060502105c11b020e007c4b5876502060ffc0a0c463002e119c01489e70ae1046e083810301de135400b80ad08b20fd44ae811b0282116c21082bf12a905061ff8385077220ac9d8891c823703bc1be838708b503be077811b021e05044b940ef863e03bc13c810704161d945d5898a8237007c4b58103020e139c26a846308ce1d942b88bcb07fe37d491987c68207041c00b80290802040c087825702361a2413493e728fa115c08583bd163e262c4c187f312fd095e12b897284d31004272841f084658a212bc2690d12040c0838401041606d43b2825709ca043c27587f5077a260a134c1070802007c4c5879f246225aa105c01f12d5048e24e8e9e8207085c11181070802061400f84e509ba25ac1d2894d2462040c3d2879f12b225744c5860b0bd20f7c89b411b820e10041118689037100ae90187d8803f048c08384690056005c233801f0052043c105877b0f3e046c4b8897f04d2202c3a3875b1305046e4bf8107041646bc4a693f312de046c21293db0bba1e7c3bd812308d2119c13487470eb6253c4c1426981de0cb413c420b81de043c09182890ab6139c26e84651316082c4b9897f0fe6260c2d9872d0b5e16644a2826912ce25bc04086830dee25ec5958e988417043c0a0c7f912fd048e2ad810712a2048c20b898b12fe043c07787f313061a541a2412392a2156c08384e709ba048c37b868b0d0e1a34134820a8247138c09183b9020e139c00f84dd27b603bc22d93a502821bec343868d04d1048e27384dd06661bec343868d02451d7616990fa8e9b12743a647518e0a3c9a3a6c49b1cf11d0e17882ff1f3d14de29b91ea8e5b005c00f8b4901310f5e274895287170e2c1eb472983fa585a362c49d277d1b0601b94948d5b1c545bc46a788ce1d0a18ac46106291a4e5028e828d1f1fec630464f807a11ca1f3c7ef07cd193632692a68c6b197ca53427f84fe18d22ffc51927b1162e026964080eb01d4566430f861e4cd22bcc07b2a2d12ee25d898c891b147c3274417884a3de2206c0311551102e03b9308880f5c8cb7443f18a1e59ca1f6c6a50d4d0f5e1c1858a87475c8c52843a18a0229d21cfc77d1b310cbe01995b484cb1414ba1402183fa00820b3c50f0d59039e0738ab0820f261c087810713a504f639685708247)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c7148f21051e53c43c7c7151ebd18f604f878f0c7a25ac0218e7b200204ccb3b8e4292d7010c27d849b126650dc38a8eab23ae554c4144933808613ec24d9553117518f67358ff5006e04cc31e8e428f1f1e3c01b80431cd51e3e04f896b2172500c73d8da30d6a1b5c3c7967710ad1e3e11b849b11761e3c43e92b9126525ae4b58971286e1c54a0182d9227925c6a0188bd02220b644b8496ba80625aa31ec61921dd18ce31e8977131e18cc1628f208c670b1404f88ef099259dca1b88b9237636a424d863326c23e82319c0010a5218cc7c4498f8c7a2636a068f5c93170b6489d4899893622647e48069274e463c4c394210c32465a4c3c1bb037a4edc8304977a81a3c3a31ec63d006e010c0208e611c7a387ca0182c71cc518f604f89770c79260e754870d1cf525fe790870d1eb925de4bb897b91de44724bbc70d12e71c548cb4961a1da1c3485c463d893650dc45e811112c218f4a0189728c7b50dc45e8111093618f44b9c9670fe225be03191d725ba400231ec96f0fe2037c31e47f1858a39ea31ec49b0a02578431e9437117a044445c88a727f61d5c230806323ae53c49fe86c11b4e368c88e8249022e1fc44664971a1f6475c741496fa17225ae16390c092cf39ac7fa81330d8125867908f0f23ae38a212cc4bf0096096204fc09f21291bd635084c10cbe535415b85ad13d2482a36ec30b0671027e36e82d7013d09662b68155128e02746d682590215040625f81551b5a262204fc09f02021bd472d4017802e480226dc01709b5093e00b824e92bb005c8f24959802e4b9a3d1c0170f451eb600b87ac92ab005c8e244ef802e13ba016c0170059254e260865f21e9254625f92a0929f0aa402495992e5e2536afa801d21ba27a2344c3370616569a04fd0890dba126c4a6809f0d11011e0238a7e929b223436e494990fa193a4a2c65929724a8c9dd92e292470aa4502865927560ce414e91cc923f539cae4491d818a01cc21881f491e7126c04f46dd8dba3bf2442c2c921f5214e38688848f63509494646dda3de42544798689008a1ec49fa86dd00d24224853849b10a641b4154833921560bb438793de90a7126cacd887b10a523ce34486dd212a01149fa90892152235c85347b18f6241e2379c5070de511bea69846f11e5235e24d88ada6c24e7cab9488585f24f7a43dc49b0f02566a439c50109361c5441547b18dba4254844849b0a0e24dc8dd88b90f6214c236ec6dd1f1d20aea2489368de7276c9cf83c28dbb0404afc91ef0a521b7435f839b21111b7637986dd0deb4a0485346f38dba014408093f51cb91b7608085290dba1bcc8f98fcf21191bce83c82c520d91b767288e5d23e60b1472746898202396a2d4c2b529551676a8a8a40882f02840008ed082771df4b6b4103a04a003c2938565015e1364a19410182060b440804103a14e04ec0818cf90dea040484a86890b3a195c00084171aea495a2cec2cf1d69040e37a813b0202425436e8035048a127c41588730f22040c31c84732111040e35a8035048a018c280849f00024eec36692751fae49cc41388b9010e02142978289025a184419c833f060e0c2c37987d51bea1a6c08193db0b3a16a41de84010c0e355c08481e50e462fda415c6b500c6140424f8529061a149c5d09385286619ac33d95b1115222b4455883310fa20bc45e8087010a14bc144812d066e20ac366863908e62b2c848482b884a149c18680010f3e37d43f2882b089621ec57c902d1df921ee3cf9231021206d44ef964e8dbb04ec08086f5212a127c344887310f600d424f8791082e18e423982cf1ded105e01a8063093e1b344428bb1104e021c1448339067e0bb420b944f108222acad886dd04a22e52442c03529e209445c7487b9e06008c84748739d6a008c7c546898dea1a248544803830a05ba3d9c035117622e445e887d022211cc238808704921eca3a9c18f02dd050e2f393fc827704ec43d813b212a1bd4080875324fe050a09dd0950dea040409d90a7006a127c44246f1802e018c24f88b9117a3f5c401811109be148c378879f010e0a24439488589f6477c31c8001211235a423985651f1e1e04429d4e1214904ee84a86f50202422429490a9004a3e3c24f813b1d5e21023a9c0350ea6214c43dccf9214d214e24f850110a521ce7b9833690a7422485395e109f64dfa3a9c927117246ec294813ba15200949b08f8e820304ec42981010ea61bd49709095214e21cc3878b1890e7197c1558ecd12851d4e37a813b0202214c84a849f10e61d4c43d88852ae622e48dd82d726c23ad2442c31f093e3c046b78d6b1f2200c43469741216121ee4b48d348ea71d4c78148738dea14a43448ef90ea71d4c16b90ae8ea735d400092568203214c09d875310a63bc484a8d531a9e1bd418f88731f0e00c409d80630a02127c000887b20de1c14080957290f7355492b487390a604ec37a86890ea741c467c875290a704ecabf906c9007018c8dd88a7289e59f4ad8476d800216fa07ec94304e6127ca788ed7075603f209dc76d1006423409d82d71ded200e09d876d1dee41a437a9095100641a424f8853211e1c2484848538cb249d415594b92d6e1ad42f48f8b1a6a49cc268924c90070aac32c892d1286061433586990d3616d42d4929510951db609d876d1005151e280849f08c2) (q (ReplayFast.packedGroup 6 0x694050804d01a64ed498b80ad06ba079426c824f247d16fe1669138890b0c3409d44638eea1ddc242441781a64c5c3d641c38c86027c23185bf15e201a4000849f082e4e9c0e191c32ae651ac308919722ae46440508ed10af7148ca1a89a68387127c03493a7006a140423088b9117a46ec453834702223e34a8081c32b624ff4a18877504e60a4444488ff11aa15ec392854b198619c220bc035093e454c27c876d0eaa464c20b918d1b7204cc982901c882f380420b4755893e1d524b3c1331b711db603488b9117a46ec08892f118164dbc96e918d20be06ec9db901c8b7f01a405080011cd6432c6c790eb093e4e9c87485bf1da243b22dfc49f1159118e321809f0a52276423185bf195238d474580250eda3aa22dfc0a1000200d42df89671a263ec425e8b071eea04cc15e8e430e0a18547e48ed11f89259e00085290206259a2dfc0010a5238047e389b10b7e454a231c09f0002118c73d82dd1d4d118e050849f13ba118c08888bd27c255ccab08da9223a43fc768911888c7018c24f92dd08c640049b990fe93bb0b1488d49d98a5239ac8658d8f1f2e43ac4ec80250eda43b24ecc4f921721c4c15e93051fe926b60128eb08d671acc44346f18936018c01b8e432b62021c53c84728c87027c378831f135a2774168864292ef21fc10380908c87126c03493a712ee215c30c94370086140475389d9104e226c96e95b308e211cc09882070c864dbc466884113cb22aca0249dd89360c7c73590eb006e27748e190ee93bb36346c4868c938b01a4ab9870511724f7c8dd80fd26dd26b624d8501000226b402189c502063f1c4e9c6412bc2271e3878fca938b14a416889b1a32600947e349ad8a5239ac6c48d8d1f2e43ac01b80250a8e25be38790ee8de3126c37886d712de192c03493a712ee26b48c6911927c23a924d6c8570c96010c36b849b10f61e04753911b132b530c239846324fa209a4b7c5290736126c73590b91f2e43ac01b820b8e26082a378c529073624cc24d864b00d24e9c28086f112ee50dc42b898312de26544148827040e21f48dd88a71762514cb9a94c292ef22ec4e3887d2b363a9a378c49b0c9601a49d3850101be25dca1b88571306265410386f128a619048c64995808621fca2d8641051e446a378c207130e26c4360464b8a520e6c7e382dd1f41094645e811100c600dc957864a8497092c04f8251281a28147878ec1250201a479c849b008626547ae849b140a3b0403482b70a021324ba6864b917622e443e88a708e638ec1ab42518496027c00082511e1e338c714849f00c61bc44ca8f39097a13dc9828e3f1d122be40dc8ed50ad6192c79749958d6a265476089a91172240442b4995974219ac1a289018c323d7a378ce2919c600042948f5d004a3b044808f391d121bc2480cf5d00c6127c9d389c72e991bc61668f2e84a30c7c04f800109f609448ef863902062404000810309f64f7435a80a124fe26548658e8b1f6200d424f86f128d525c629187a312e1240624d86b50d7e14044808069274e26b4a1b88570c323aac4ec80372b7d26b645d88b910fa3f5c2398523008643a2480c49b1c6a3e5c01b9605138e24047e54251813e14a4128896724fe45547458fb1093e4d9472a915692cf00948f7915484a3027c4d6849b063e27144b382512ac2272616690e884a3274c45e81110936027c71a8f971f8a018c01b808704a258124b3c9672be2215a4e2c31f138a27244e988570c320b3487749d9a376229c5d88f8d2a024fa4a3682732795274e35f88b9059a273e24d90ed1cd62ec401b88089393177424d8fc91c6a3e5c4e38e551f95271e01b80630936140445d88b9117a21f44538111298611cc9fe95b325ba190cb8449c58936259ca1b88570c3244f4a0191971d5640847e5806325ba26c65d8882692cf126c45c88bd237604444b389b1280626e4034897725ba270e9b08ea8937338d4abd8f74936344ec9b08fa892cf4304a018966935b126c2308529004a43b475493f50086018c11b800f009a407c96e87b31052558440b918f019657a483045538cea154a4d4c069274e3f5c4d2c5231eb1264e605903a926743b485c86f31f2d18ce24d8fc900d250849d38435930e463a1f1c43507c5092e319824b126524d69cc94848497027c49a928104963ce24c7c71517c925c6291943323c613ba125c00109921ad44b8804509f64a0487f90cb1f6226544c99009049644ac0ca898e849700fc27d954f27ba455c0d2840308021c5421e9043189a092c8f449958c32455a4c9d0ff2196500c16c912a931f2dd48a889592086302c0de89ee926b263c79c8e291e4212f424f8934931f49fc74590ff2196127c2318111117a4c448ab496b8e2a455a499c63312d64a04499496b8c66027c4b58e291e1e3d74790849f2e9e118a4b5d27f126743fc31ec2c5219518ce04f86330c7a24cc264849b1e4224d63c78b66926700044b586b5099225c424d89331f4201a49d391190a463f5c88f88b9120124ce35a84c912e2140449994370e2a3f2c034898f107e24d24c7c04309f6126caa94977893601a49d380430a0222ec45c887d2376229c23984712a0251b432188cc92e3149ca19811e92d7132400086b50936363c85c811f1f2e01a49d390e90a463f5c87788b90e2a50da08fc045023d18f6319863d1e1e) (ReplayFast.packedGroup 6 0x42e682ab08de18cc7458ea51c821e0402084730c724a8c1308eab046618648f482d52842392474181bb034a1e0a319c6d70c661c3c8ab86d713124082319c943057a1dd48048d290a8d11be03493a70c663a2c7528781114206b423746338dae18cc3878069274e1b5c280864320c606f4605883f108246ec43e8111117214bc8ab803710fe530c31f82068c87068406992d309a6135c26c81811fae50cc93989df113611bc32191508c6714042308531128622ec45c8775234e46ec2e18c0b26de06ec9da90431a82151e01b85468b9b1b5c2e682cb21fe39ec4c490008b9b32f41659668860f55fc241804f000217341588633140a235c689830b060e253ca548a932b4d18ce00086331f62371cb3a46338a523f3c1658fa08b9b1b5c2e681031a2234347d88e35006e271c2a345cd8dae173435f8529073634446868e351f4200dc38985468907027c319848291af0ac419c4633aafe18ca44cc5d30d7a13ba319d4c70dae0914bad806922a6126c9d3918d28d650841a288bb117206ec0de887d2376417c7c685d504e64ed480e80412872365423944838002120ca638fc6890755fc29494c71c0215941eac39b22a50f0e08f809f07860f542418ec11eba3d7c9b0939f04c9120e04f957f090618cc46b9361237622e413291568c6701a48aa849b274e463c3198ea90562226480f8041279a134c26b874b08e618e44bf463380d2126c9d3918f131200dc80f8633130e25dc9b7863f107e210443e8111040e530a023c1a1008d11be155846e89073ec47e4849b2ae622ec43e8483136218e423980411eea094c4dcc2d51f5126c6158897f93d25662241c49b2ae622f408888b9114e22ec43e86a50a02118471a89b900c600dca6193fd10725144239855b022e04b431f858b119a26fc7c143d58786047c24183d50e0f32147ad43d5823e0f0c2418f5b023e0f0c2418f5d1d823ce437983d51e41172e14e82410d025cda1eac2ab085252e49d5833908420f52241d57f013e47cc8c98fc722a64d9424143c3823e0f0c2e5809f0a523d747ac80251e4225fc1658f5b0e0e185442b88c112161abc1788abd1ebd269e01b96048de300dc24f850129e209b43f545cbaafe1bc435f809f0a52172c382802513a64544a6c88bb118222e448588a7134e59c474549a7a1fe1c142808461093e4ff43a6c2f1234e17ac54545cb848a14a48c791550c2a3f3c1cd88571d520c7c45d88b90b9622f2378d57f0a5247cc3a691528b9721f445381110de10f0e1e186bf023e172c04f85291eba274c79c89a71c521304b3d49a78a521afc4e98f390cbe1c1415e8db51da90f0e08f85cb000214a47ae8f5b004a3c844bf83c30e0f321479c43c39eb619642ee82450a020f0c45d88c110ea242c0158e2900920ac435782f125661bac2e187cd058e3cbc38382610d721ef43d782332cc51c1e15880490cb2338c2928981053a4b6c1ad93330afe183a2e5c707279a13e42e58529134e00944d6ca051d51269e35f8525000214a41cd89a68e0f4f342e5809f05aa13e429489ad0e0e009480f82bd135f1c3c8cb47078d7e14a41cd8707057a40224d6c529135a0094129913a935b13e435f85290736173616590fe8b97172c2e649a79d16371cb3545cd813e173430c957f22ad17362e685252afe00048f98dcb2cd63a322e6c5cd100313ec27c91528b9b55fc04f9153100217348aa870d21fd1736031849f0a6a22f4088883921fe402443082c72255172e29485cb09f61d322e5c5291f9e027c00085cb0c2218643a68eab0936140401b85cc8e9b02cc4d8839a8b9b018c29292d50cb21b3c9dd86cd0d72269c3a68289055e0a7c04393332832209a2e5c5291f9e091404f8857117623044858487135a20042e685cb190e39ec4c1c2c71d0517363578ea88b97260c43e849b048a14042308e49110e3aa473d8ca7194617342e582c71bbe3a0c33694031c820104a1c84730eae22ba0f8c397072207c44d742078c2a126c4c492df040e04c49b788cd0e392776389969093b30b5489b402b806e00aca7849c58de61a942808705093655cc460890b2d5a0b4401b95b913892626020806909364b740998829104e514ca4b887d24fa50e2468c49b0a022954a1b898924fa22e23afc04309361d7c4c447d984e61f64468867093a700941cd49ad996e26b41cd49898a02126c02195e087c70f8c88f843921f524d629284ee91ab24d47b648b18c3218548ce448780c6127c280803710ae0d1472188bb117204cc43e88a7298611cc92984868ea31c4c3a8475582aa034c0d1898884971aa4b23411f8eaa092c08f90c88f93470c7af47ad8e1e3d7a3aac24b023e3d6a392c1a5225114de7e98cb722b9070e7cd8cb7219d047e0e1809f023e47bc29b872505a21d523b6c501093622c23aad0cb21720adc4b7849b00d2472c9ef472585a21f248654537a1d647bc8a9849b00860b1488d82b7090622ec45c887d114e11cc9f486392e71120e24d85012eb614ba08fc1c3013e047c24191ef023e14dc7d88a05058a43fa29bc5010a52126c65b804313a5120e02285291f2e28140358cb72172432c38984f9098227846f28a01012e1a1c2ca8b9716ce120c5bd411f808a00042948e011f8e28140358cb72236454c260811f1bca14dc04b91930a4a169c386918d0c2a2e1a321c5230baa))) (q (ReplayFast.packedGroup 6 0x6140c7960f04610fc61ca8045140a53944dc439599523aa494c8e3486af000c0498395138a0d5a1cac00301260c7c1ca83f10eda56e46c680fc87e31c3c16890ee872b000c049835785a208ee5308e6a81271afc294839b0476024c3258f9684771afc294839b0dae0b444994093859642e437a911c80070bec23080590006013c04991f329ca48849e6905f1c02407489c818509a6135c065823b1d4e0d5c7e393bd09da46341f8919286af018c02080cb063e11841ca8791231a530c23986210abe533c41388b928a2021c42b8137278e1ec211dc2fb23e6407402080cb279a135c2699221030a013c2948fcf05523f1c1a4918d0e9611cc31c89e9243905ce12286308127000c17d8529012605cc82f839b2236032c11d8fc682e747cc0014093a3e64072001c00320be40d464b82cd2081000e0b9800300c6016417d84610126407487580cb0f66215c0768fc7277a08d6316918c81db118403182fb203a43ac3d98857006e1e44464409382e6000c02c81fd08c24fd49688c97001e061411a80cb012603b47cb90c102064e9487683f121d103b60318235006e325c9fa800f01da095c9d28315859a44da12bc2cd1f5103b60658c9708c21724076810304ae08dc40f831484af240489d40ed92023ea2049c0cb00c64fd400984fb063e00dc03f8059072a1e44a6184730ab6157c31c91df04ae363c4e790e921da209c45c900b2e82514442b86cd2582024c0768b4084af00dc3c884732986018c23087b31142215a11acc9705f63fd4166900682e7000c01b8173207640d4147892129e105ce0018063113207f42948461019605cc1cd911b1f8e43ac1ca87b3046905ce00185db09f6226412b8f972172325c0b985c30b9225744b0802a82e743040c780cb00061404230817311a2081a12bc4fb0196018c0fe84610f66235c11a911904ae3e8211ac857286e00dc031850123ae0a3ca3b8715104e4e8430d88a7047208d447288f906ad235e2308063006e172446b8c9721f624060c780cb046e0f1c40c885d1415235e06580371759176e44c83950bb642e401588d18e2a43ba2edc3950196018c23087b3286e215c465889b0bb62ec488c87812239232e01b806308c22326a61847311434d743d84395819600dc1a494e1038e530c0758394913300dc17d8ff520020a3ca78871520411ec641f88a911765c6ca1b4003800629847358ea7192e1e661668e82869301a43d842a5a03a50347204003800639ec17d9001223642e464b834921f5095e9d2800f015d000e00196650a520e6c64b8e6b05b23a0a001c00304ae0a921a4c35509922cec9b542578c421bcc12b903520c61c544688b8684af095c0228349019608ee02086f300d2118449b883f108221f440b88ab287211cc11b823b1b2a4fa21a4c2fb27ea407212bc6f31d523a9c35a85231d561c547eb82568007000c152ce35008a4fd47e34003800641740018ea5054a13ec8c642a5808a016417d92d9035644dc152806908c2010406590e9126e08dcae142a59a660f1c17784c9168e2cc421382a480070d240e38003284213ec316c61323290d2649b91bb11722484a1b4003a9c201a423081c7251a4e0c2e49421107e210442d88ab27d251b43ba862d210a4b640c288cb02e2000c1a480cb0f3211c42398757119118c601b85db126e530c239884123761d5c08888ab117218c4a1847c98f92215a43dcc891cf520e6b4490448f9300dc2ed89948f8743fc389806901662ef49ef82d10932571c86546f5ab3621eca7091188c87126c24f8e8a8c67148c44c45cd8ba613ba2a8ca611d4d11be16a913a878722b4183c2d11f2d03f601b8063093e140429893df2bc24fec07e88b924fa5082066c0cd22710bee0538481008e0af60d3804d0155081e01b894329e20a3c3784047823e0f0c023809f057a3b041038e2905620c1c7ad82fb117211bc3e4849b0aa111be79089530e2650dc79c42fb9d820c1c7ad82b10dae46ec23782fb0aa33ce4241c65f09821bd217dd1bb2e7e3d646058ee90baa4dbc0dd849b1ebe1c3c16a82fb1e5e5c9c76a446f9d8224dc79043078d6a4a044808f390936215c4d488b8840f047c1e18047057a3b0404f849f040e1f24760849f013e01a49d38f590a46140445c88bd2376229c0888c0b26de4ff441c8ee9037615cc76a8d790baa183cb9389de840f127c03486d7048a3d6c35a8307104e226c41c8ed5040e27dc79c4207890e00dca6189770eae081a183d1bb1fae5cfc4d242bd823e0f0c023809f057a281479096510cb228147908307058e3cba183c2b1130252e49dd836107fe100c8418f5f0e4610f44c742bd823e0f0c0238501013e0004714849f060e0af42378f390906240429744838cbe0aac3e188b888df38a466e8ce10dae1eb42a342bd8d7e38a42948f210e260e6c15e8f3920b63b52183c527014621dc67182451eb61ad41838f390caa4ad42a88984860f38a44808486808f027c24183072afe013c00080470936127c6e38e8b05620b2c87f88d706161732023c04f000211bc158804711ae4f3418584d309b250cc2e6c4c92411011e15886d7008e0b2c87f90012d220bee0208069274e14049ef853127f6578417d88b924fa18ec8dd88a7068a19c4a80963d28d9011e16596910596140429882d5117243ec8dd8047132511be03493a7009e) (q (ReplayFast.packedGroup 6 0xd4031849f0a021184a708473049246ec453834702863e349b794bb27fa215c0e681cb0eea09cc2f688bb117a221c08886e3010e245c14888488493127c01a94e108e6530c3ab806308c2209c45c8201ab66021c42b829104921ec4089c8170226038c2a482008bcf09440c780031eb21ddc0c780030bce224479c800319f23d722f3c2f5000658fa0a1d1bb114e050c9b742f5893e14042308943124e22e48dd88a71f1a4dbc9fe86e30bce17b49ce42518eee12040c7811f0c5a000c3f6885f1112000c7ac849f000614047af86132e821c2417a82510b5e2e1a448c2d10aa1207e67692988fdb1ddc24f8481031e047c31680030fda217c40f8f3b105612f47b2870916cd207e24f80031122207a444c31f076a338c94c8f5c903f222427b8657103e184c71f84bd16ce11ec5b1800f0b4a584c8128b690fce22663f98b6c91130c7c1da8888912300d424f8003112212f4b1f8b6691231b5c0018f410f9e1c245ce94f12a4e285c8fa47ed831e000c7ad8777093e18b418f8481031e047c1da80030fda217c40f870f16ce12f4444cccf25323cfa415c31f076a20aa42fc0031d8120ae67492991ec5207e18f83b51ed633f494c47ed8eee12040c7811f093e1404ab988b9114e4ff40018ec11eb21a94ab988b908c2580c0018f391dd212f40e98b0b0bda59523f5c31f076a4ef23e4c3c502fd1dde3168481031e047c001871394c238a20c7c62d063e1404294871309360b5c01e8023059e1ddc03188090f864fe40c780890d8a121c43e861904124514327871728a2243c4138891114e46b4a5d418f859e1c4c316831f05ae1ddc24d80230902027c01e8809016609e40c7870921dd1f0e24d8501106220d44538111113e52ecb4d95b3228a193c13683ab0c561d5c9dc4777859e18b4389849b2b3e008a3b8cf99140a39b23b6d59f1f2d1d2e018806908c220c441988a7068e52ec3ba840c8e27387431682cf063e0ed416b8d8f24ae43aa244c4890df51bd62df91568db3464c38491948d271c144d746718e123f2a325c31f076a0adc02597230ee1190e186813b253118c60018f5e85e7126c2809437117246ec4538f8d27d20bcc3f5462f96464002316c0031281186e174911a8bb7000c79c45bf8e1e4c722afd381013d15460018f5a8a8f492c71f4535a9de249c45c832128510fc69258a1287ab000c71442fb85c65a42057c3d51f8d000e00180af014e12040239037093226f43214003815e029c2408003008e03b60ce922081c3038440b40af81da127c24d91ef1d1602bc8f780ed0936120424c80a7008e127c745815b008a27d47d88a610f8508ee3ef86fc81db08ec0768003014e12040238997033a4b441688fc6847703b400180a709023e5c4cb8046847306748ba40ed814e12040238003033a4b448ba82fb047603b48c99153203a43ac1f882391d4d0fc6034846107871ecc1abd741232908e639285be81db08ec001819d04724b442a88003033a08e4968823b22ea454c17d901d008243ac36b80690a02118407687b30a5e1844552887d29860d5c239423b816608ec16883c321d908ee1688003033a08e48ba823b0dae36348658d8912de151a11cc3f12d1e08e21f8c2cb0473000c0ce91750a6a0fc411c911d21fe42e43af803705f64004034850108c21ecc2988bb1104e4ac211cc53504721bcc31790ca847308e429ac0030a6a39ec69e911a8a6b0fc4034853510a6464a29ac069000634f44298ea887e30fc429a927f223514d61f8927f1e0d0fc61f886d70472446c1f886d700d2000c17d850108c213ec4ac911921fe42e480080370f66538429794c308e60d5c46542398c7a2264318806908c208e21f8c3f109f6446c1f884fb0a02331c41543f18006324473d85011056000c64883958e2a3aaa1abd27d01c6209c36043459ce20b34349426f8c2a4d5c42f853484731ecc3e44003a3de000a0e4d11b23e642e2001c0a70902000c02340af808a200405740038006072416890cb046339f414341c98006454c097d1f3192e03f686580f1859a44aa049c83f007f00fc9ae4003814e120402380030126013c07e94e5025e07249108185009e1b6417d850108c208c438286a52ae622ec45c808b2c0608e402080cb2bc21fb431c82ab292227a41a980f1025a40c471a93bd1d4908e67ba93bd203508c636c804f05f614041188041019608e4af087ed0c7226c41ca4239a79a136426986d90e1e3f2c8cb943309d908c66978f75271e407a097c09301fa4f3426b84d32442013ca7286d900060bec456812f03930b54820412f80d206142808461025e01040658349039250dc9ef95e127f622e445e826f24fa229ca108345193a51b20e4c70f055653d419c833f232238348cb97190446085caa5412f85aa401a07ec093000603f4165903a81fb1afc294839b009e0bec07e8f751f4201040658713206e1fb443d40fd915a091435f82cb1b4e368c4ee80fd206e21ea049c00301260b4481a409380061184049831f076a0d5c09786a52ae60b4418388b92c064ef4874412f85f6024c481831f076a0fc40c7876d0e1e04ba0c7cf9721da363c94c412f80c6140402080cb03fa1184320959b1136229444f91b7114e20bc45e88570c22514c9fe95b1010e0d1c40a812d026e04bc3bb826d047219c447e88ff11ce222430d81c92642) (ReplayFast.packedGroup 6 0x3960728159851643fa04dc2b12c9221dc32c966d00922604a5c89e925464eec1b187bd01361d1c2d085ad0ab1050e16f912a81cb039488d8047007a126c008824502860bcc1918f8d107e21f4327863902b1050e29480af01cb011c01e849b00220ac402484610cb2050c0348263030a4a8c130823302b203948dd88a7102a3e349b793e905da06ec0b2866b277649d40be95ab207d0396023826300d200f424d801108c2226c45c91450c9e215c3d8881705a6039487d94d316210566023803d09360044158824505e60c8c7c6884111565cea0a1c159223a12040a1809f0022422c7e44143893625cc0a1415980b20a2c0ac90fb05a6011a0acc011056219641bb8481130252e4a6993bb0806447c8418291013e05647d042918936011c28081fd0c32107c2a1900085170b240234143808e00f4008850107422d0c9fd81850326065c31c855b162224a444240758cb20042023c48100ea07f402341278fba1c0208fc5c70d65021e95085a30ca901d61458127000601d43d6892680eb021c08f828b093e049c03a8481013e000c2808461117622e48d38f590b86148c64a4087823e021c03a8481013e000c76086d7272220aa08fc003023e0a44760411f8516127c093850108c2047c0a191a685230a2c24f8127010e01d4240809f000611847ef81d30c621c3c5b288b90d52580c7744143828651ac45c91bb114e4dbc2f6946c8287178c2ef81428517000c240809f0e26021a105c4bd0c95049e0018f5b0522004404380750d6a0a2c105831f006e126c09383b50006196493a86cd28663704939879f104e226ca1894c30512156c951825f1eb2402c3b388be852301d435a828b041600dc24d812700065384239863924ea370445c88570c263d7a145c0031eb6021c03a8481013e00440018e2901cf1ad407382a90e561cd4a1995df0f8a2072105c55100ea004400192e11e71049e0018481013e01d4043820b024e3b02105c087063e0ed403a8481013e000c40f8ec4840f1f6c9394173806e082c24f81730021021e0438003040e3c8479c88731ebd081e0088003190a528a043c08700064722043c08700ea1b5c00880030e0e3c8479c878f040d021e03a8481013e00440018086839718843ed9260822715b4a3a408799c6337c76081591c5101d60018f5d0902027c08981cb063e0ed403a85510902027c0018a61010e0f5476089c51e71021e240809f14c2004415580030516004432f8057097a11ec269860d0d4a1c14001850108c255cc45c88a707aa018c4a193fd0cd615cc34e85a5010e0a44a0e8ec08523000c7ac408780060bd476040758aa21c142808011052255cc45c88a700ea281418f8245000611849de8e2900c6250c9fe866f1eb255cc45e8111117621f445c86a50e0a26fc79c8ee9234e00dca6181d30bda177caf080870eae2c3c585948d0b5e2c52148ca0500060a2e24f8e2880eb1c14008865f00ae28141558003097a183423d966d09a638a44a1866b00ea1a742d2878d0b5a1c9c4af928e8397044c240809f00060a2c24d8f3900063c8400881cb00060a2c24f84990aa20f54158865f1d82276c17c884512162a542e7428b8396000c1458291115a3ae2148d573117246ec00189db1d810a2e0018ec500d23c944298ec48397004400181cb0932127c7228e288397000c294839b1e72004414580031e421544ab988b9114e140400180111c524ff42b9865f00ae0a4429281df03950a4600185510ea211842808e292ae622e445393fd1182242c45d874d1eb10a2e2608e44839712f4310926b08f5044e0018f5d0022072c35f824508c20a2c149849f00c60a4418f82f704a2176c01b95b31012021c1d58bb1113622e4a61847328d61d5c3d893c502250bde0e5885e8523072c1498063093e000c148885e8527000c14580110526248c714429380060a4c24d8f388527000c42f80690523214c790428b990a0042100c65913d1073600994728397000c7ae8481013e072c0e6820084e71ae42e642498d6e3882100c01103da1afc12282010ed200aa100c011190a07b424f80030a023cec78d852503be1884a3b88bb1172229c9fe85730c0e170c95941cd8022120404f81ed03961afc0e68769006e127c0088245000614044938943101253c49fd95e1118222e466e8ce10cda19bc14987571216229c32393fd11d615dc2ba8915245e1aac3e882f70dd507360088c850bb5072e240809f07aa422c008418f9c5a281476341438e3a4dba08fc501107e22a445d94dc802b26b47e44011831e000c78787770902063c08f862d0286004401a80150396018c24f81fd08c218840e6828a802b072c031875f093e00d400a41cd8f020924a618473104e22e43ab8200802b094495840118286063c31681cd04e6176c18f83b50516195c27b84bd08f600540088e3f0ad61ad42a9897113090a2e0018f5c84e7063c44842498a464cfa0e6c1cd02861ddc3168481031e047c12485db097a188401a8063093e0c7c1da8251010a04b44b692568493177401a8063093e000c280846104a20214043829105165bfc4938943117622e43ba91bb114e0d1c7c6936f27fa0c0c37181150492221a128c49f104e04445d88ff08493152c97e41cd828618b4240818f023e072e001831f076a4ef476041438eee12040c7811f03fa000c12885e71eb2)))) (q (q (ReplayFast.packedGroup 6 0x4f7405091df0ec60c7c1da86b50c9225c4a0692d123f206740b9917d202a1d4c829417380063a720a1c0031e9e044c0b995d30285026e264809a82e7000c7a780031b2503ce9b78121000603cc84e416982d2452a0b6c76524961e94b5d4169acba008a0b2c6172c6d05660018fc08287000caaf411782a2045a09ec6330b2e477a090c1c50449045e17b80270241034635a8527286603441cc878d02ae1964133835f29a651c2089c0032222044c00182c92221044e7a794c7058a437a079c06900064bc4605905481cb1cf409e40e181a6068c08640cf9c121bea03ad13507c6213483b404780a6042c840883880231e8c3e2400385ea120400880030a02039424f8047019e03cc816803100ea14bc6df809f01c225a4169811281c305b4240850101ca127c02380cf01e640b401880750a5e36fc04f85310286018c008800300ae09142308dff1bf6407488d94c1089e197c155840d066e0984176823301c25132067c1650022000c32f80cf02b205b40b986d8819f05b400880030cbe0a2c0b99027019e1c2481440cf808e03940188063093e00440018057048a140423094ef125a14c44a18289117622e445e826d04c2229c088823327fa021440b83ab022e153414b886d2432033c0b4888325661ac20b9c0e5008e0044240828b02da4074b9e809f02e640b40cc91392236113c1558337061a3f1a0acc04701ca00c4031849f0022000c02b850108c253bc4968531051222ec45e8261022208cc0ac41738022000c32f804701ca018c24f850102e505960b280028227044c89c4173906220d445381111d3652ea072c2f501c9044e0a8811281cb00440728003190a3a9a0b6c011190a000a0b3c2c90eb90566070808482870cb41918a5f107a3e32079c0470062018c24f8011048a14042308831106a20cc8dd88a7068e044445d8f8d08c626642988327081901d6023803100c6127c00882450a02118445c88bd2376229c1a3811108c64ffa015c6390241000e02380f30286000c4d9801100560c7c07981430006127c02382450a021d2c15594b90cb240b416993bb030a44ac84184d1162d00ae07981430006011c87f896b0a69000e00186f30055000e02380b30006267c24f8011048a369c88d8da3081a03fc4a4402b893e05ca001c49f0166011c011804704c6061424f8069002201d4001802b00a60a2c88e8cc504a221f4b4d89d705124a8a015c003008e05b435f802b12f6011c1318031093e1bcc1db901f01d6224a001c04702da1afc015807504c6061424f80690022000c35a815900a649d41d28fd70512209c44d878482b3059c13181590e91059e35a849f065a49d41d241598d6a098c0c2849f24ea4eec36683a50512420c196862e828703cc05980e5008e3a2c4cf848281e7011c07989b302ce03cc7d881590285059e0798047136603cc29481431f6200948aa85e9002103ce0a1831f076a011c008849b05ae059c17d8209133e380407982f325320d5c8c942f3863e126c02382d705f606140318011117622f4a97887d022240743278053055618e43c240f3830a126c16b803d0902027c45b80e701e61b12104c1430936011c0b3802300221204179831f0936011c16b82fb030a0044b9e86c510fa4514327855b0c72082442b95610c321ca449490208413004412288bd0222121c10495b285f7011c00882450f864fe20b3c49b0286011c16b80e50022120471a8ea702ce22ec419887d27f24514327818505a6156c31c8e8312525c4c179c1ed013d059e00880e5008e0b5c753885703da12042af415983da00420a1c04702b2059c0a190fe82cf011c16b816702b214a40578047090201d414590fb1f4206640cb81912002027c81d93bb2285059e02383a105f60d8a0acc04702b225d4179815982ce0562127c24f15b1059e1ea818501ca011c008849b007a059c3e988a5113e20bc45e883b072a50da260c1510edd059e1ea818500b2011c0088529090202bc03a86cd27760a2c8008fa11b52064c0c6809f210653a4b0d83cb04cd00ae0318047007a126c00882450a02118429893fb1686250c45c952f0eae1dd4378862b114e00ac0b39492890703940238479859239ea1eac36301ca011c87f8e8b12d624b21b1c04701ca0e841b18395872a39ea1b1c04727f220d408883a109360044122806313320cb43e1435ba50a258a17bc361035250b2072c0e505eb0b5c02342f38d7e011c294839b05c63e820b2d05b0021039600881650552120c07242938ace11e2072c04701ca0a4c0b2c0e50516446a072c01102ca0aa474280e482cb039400886590562534c023828b0eb90396240801101ca1b5c17a82f3008e120417b81990326063404f805900220ac432c828b21f636a495181d502c90bde588804685e7039436b82f30902004417ac2a9009219642e5826085e700444a880e5008e264402387690741039e0c9901c81cb039c07280110552120a149ca050525039e02380e5140a01640738293933e454a073c01112a20a4c073915511e6011a16fc193203d039e00881850552011c07382df09a2251451642df8022011c07388f316990a4e1498a05008e3f241319154852700441548e8500220aa40248659085252e41bb829d13d2298c34440e581ca254c0084291832e44ea0b2c2b1009213240ad920b284601bc226835b1775) (q (ReplayFast.packedGroup 6 0xc3c93883f28477149c188823a87e719641cc826724dd0bee2bf85da83b31ad404d852703b20fcc05a85e90cb20bec22a83b907620ef498091eb0faa0bec35a809b0a4e07641f980b50aee007c2f4845908aa0ec432c83b9077a4c048b880c1043a123217dc5770d7e007c2ef80b50cb2076404d85e90d6a149c1f9887728660c3ca5c85530a160ffc22d839912be4fbc06cc0d90292171a0ecc575013615dc00f81d922e2178c1db41d9813602d42bb801f0bd2531c2d185750136149c2ce868b0aee1afc00f85df0d6a50cc05a85e9061e21dc32c864b0a1649bc26b92a313d207641cc83a5151d07662c185590b5a442409581d90a920bea344cea322911236344848d17321fd45ce4689971a2e243f98b868cdf2d9c44c8b688cdb3684b4646618a4e492226fc4df1b99194625089a685230a4485445db8a4a176a325c65923bd072e2e981ca87131284330428187120a021c5c51d071518be9f69614828714040a142498ca20922205c50f0f25046e08d8a128573014c15c43258c42102a135c32504d5101e258840687db1dd41f642818726323a04dc09b190a02d204dc0b50d7e007c2bb85df0c5e026ca6382810b4519268b5904d13963ee2140c6bf003e15dc2ef862f016a196415889e9053a0ddc02492750502569a323c6270a9214d21eac3d516a918be05a801f0aee531c3178633a2120b247a2459d8d6a1672318cf4d00464522317c0b5003e15dca63862da2c2450474987451e89180e7a18023227d17d68b08cb9228117b62b492a48bcf1cbc39d87c48bc74f6c218842f1fb5109e4a584270df1177e02c8dce8bb7077c86145cd813e424a2e5c62124c1171e2c1812a8b47168c87d82c91e59168e16382d31e3915de2ba958b0a3e1ad433c859c8aeb52e405a455f85923d3a2a6c0710966485a2a4c54d065a15248be450b8d6a50cc36687bf0a1515562e88b528aa70ee4937455191b2121a2a6c13d2305152e51191690c6e203c5cf45498c2e426a196c6190c264292194d1190c264442190c32906420cb459a432386462c9c1908b348a8741e430a91188a6b2d5c5c387fb1719123640587f9173d121e979936d07310c8e19683231635120e0098d82876f0edc241880d0ff62e7a0ccc1992269120e5cc87f71739118e48d846318f2203462c4463900e20143ff8c56884b10c4232440d8c263bac7ac41098ade04221f7c1e7151d0cae3bf960a85f7189c17d832b16ad0f861f083df28dd0f8659b83e916890f565b387fb16d90ede5ac8b5b0fe62d7a1d2c431085a1bf20cccf4f033240521d0c217067d05f694d817c872b161430742c198ba0b0462d868f0ffe318a140c30b05010c4e30a8e5a85e72cf41f783df1716244c5a54281a70a109419b413dabe242aa05ac13d003e458405a851f0cf21ad44e694330626028427d8db7072a0bcc03b8280872b028427d8db70baa0e52189c31f076a0a2a0b9c05d0a2250c441e80b8827b007c0b990d7016a1afc02c84fb014236dc09e831282e71afc02c80b5027a05cc00f83a507423a4a1d2c0b509f6007c01a83a122d645c4281861319f2477c8a086390dc90e861ca80b48503028427d8db70a3e1ad414092aa872b028427d8db70627147c35a86791b9907860f087df0c110a0633c82f30502033a17ac4a528fd0bce28f86791482125c3d4855482b310c49ed40b582b202d486f415982b2562428f86b50cf2273495582f3059e02d466b851f0d6a19e44e6943305150bce189807b26b5053e0e2819702c902d60b9814f1cd6053c00f90d71e1e00c41798f9705ea42e49558e7505da432c05a84a1108246ec08888b928620cb4a1e42f5803e435c3a282f4868f562c86b42f59cea432a179c14f003e5a1a0a7c173029e0d1c1798ca90a3e1afc02c86b50cf2273417a8499091a50bc1cc878d069e0ad41ca42f59cea3a2c17a839585b639ea17ad5d100450bce1d08347029e1afc02c82f5072a0e941798e7505b643fa179c51f0932236417943a5872a0f543098e7522ad0e5695582ed0dfd0bd60a783a5068e053c1ca82f505b63e821d0c347029e0e84059958b076d0f56a3588b923764ab405a43b79cea45443a282db22310e96ac48e751f610e860a7958b2b123f121cad5d10e890bce17992aa86c7016c9ad43578c06125a1a3c14f02e638a401a82f51d8201749558e7505da3ce4a2784a1107e210443e811108e649b4a1843278ae617d217dc62716490bd6ac4814e852f268433c935b09620a5a145d35b00f20a2a179c67905660a5e185942f05174bcc8d1878d069d09b637080c084c72814884425180e20f8209ec4fb01421ad4291943309de174409e4225844a42d416390be844b0b3416290fa8413082478582d3217d082616796d482e750349a18159803e435c0a7c01f059e3d120a1c5030a0e3eea091c4d309be4b8c36541138d9a4eec9ca40f38bb2053a00fc01f02260c7c1da81430206056200fc14319f2000c00f9403192e03cc8a5401f99f2000c104914b0286007c3eb80f3828613ec08993dd0142477c3b1831f076a1ad43248971000603cc24e8037213645f44b3901481e7050ca068172803f000c89a814309f6044c9ee80a123be1d8c18f83b50d6a19244b88639281a03cc41f885b10fa007c6468172803f120424e8123003e062c7234209800644d40a184fb0226) (ReplayFast.packedGroup 6 0x72c88e8c97003e113ca03833f060a0c241678cf529ea468c4af872700e6207493a87bd01b2165a0e5c043003e447400f81ca852b07b478a41cb83da43b204dd10503da4342021c0430396026c14a9113058e44da14ac1cb01360a5464b8f50852b072c04d80430592444a04dc1cb0086026c14c82950e161f3c3a1801f192e44d421b829b2a4e0c6c62f429b9896285c62142958396010c888409b83960a6c162809b05923c3204dc29501350a6e02181cb076a026c85b82cf1e3d0a660e58255803e46020e5c1cb1f8a0a6400f80430396463c38482f9062e2cd20e5c25503961afc02c809b05320a6c64b82c7058a3e4a14dc7090a06184c17c8c970a6622e48dd914725920a6c16c8e831a7a410214dc4fb206a3244735429980861afc02c809b039642e464b8283859a43ea12ac1cb0d7e016404d8043003e44748768c971315092663b8a1718a9072e35f80590136010c5bb81cb058a072c0218a0683971afc02c809b1f2e010c35f80590136092438485030c2642e417c85331182242c0e54249803e43b400f8f5d05b644720e5c6af1579010e18f83b50136010c64b81cb047744d410cc2cd21bd072e02184fb003e122c9688c97063e0ed404d81cb04760c5427d801f09164b440ce91f9192e0c7c1da809b03fa184c12487090f9e31dc110822304322e8c19f8c5f185e539c1d3841118a209541f48c7b087e1a4444a8ae318fd09263098fc9281a3aa4281845f0942017493c852f038e1ecc7f0423b862a07ec8aa41cba18243a430990ed0e121f3c63b822318be072c1f58c8083970cfc0e58c5e8087298402141fb8e12537a0ecc513038e502447080bc83970fa44f58c508087010c18f83b501365c020bad46911c25022021c175063e0ed404d81cb03b20b3c71480430a0a1c2400f84a12e82578445e86390d9a23d40fd8eaf1d8507ee2509741117a1c2400187cf18e23abc2588ebc83b33c3c3a28e6a8397007c7ae801f0e8a3aa20bac01f22b20c440e58533117246ec0ba8e231d764a1c79f4175803e0c7c1da809b062245640e58533117246ec16781748397007c0cdc70922a905d68688f9524ee399204dd1f3013505a68c1800322e1034632a82990f4248c204dd037013502d6384911c813705a400f83172972321405a80d1003e321432c93bb11ea07ec42a819b0136123410e81170a16000c0ba85a3096219ba0bac31703b21c5459a82bf169d026e32c93bb03f621540cd801f190a49d447a875b077a045c4dd8455175e1f141c784230e76026c34a868b0ab20c5c0018633091e164c2cc840d16c62e0c5998b6f08da2d4204dc317064627a419481cb0136163434085a30d36000c2d7829b2225026e2588175013651920fdc053003e0c5c642865924ea4eec47a83b70eb6045c3e2873b0f4a066c0fd86950d1615641db80030c66123c2cc840d0a6907ee1db832113d254ac19485350b5e026cad440b582d2007c18b80b501a3447c11d82c91ead02d632c9275277605a400f94b911ea02d41db848d14c62154111821d04be4fbc0bf82af053e03440cc8447205e0ffa068c1fb22220c5c068419989620cac24340b58cb249d40b494b90ef21d6c3c680b514c6215412f93ef053e1a54345849304920a0c4dd84550ae20e3c2c686330006066489a831d0446087c2dc431d95d20f7c5754283803e0c5c3de84470e8e0e6406c821d03f60344194828316c507ee0018632816b52e43ad865924ea07ec25187c504be4fbc3d286950d16124c1f080b5226107ee32c94b90eb61de493a93bb02d2007c18b88f50f7a07ec34a868b07aa09243a3822b0bea000c068828389c643f2115c581091d07ee3ad832104be4a8c4f4832903f6100c0c08535275216bc04d8bc309c60f520b4cc8502d107ee3d283f90f8905a6a5c8659003e0c741418169227a0b4c7af4169803e52e432c831d05060aac19b89e924ea4eec491865b210605a41b681fb096259220b4c00302d23d5a0fdc4b1092208ac2c481fa86db1a24318431d85565adc227845108922ab411f831d06710a0ea5c82ab2d6e196493a93bb0852007c491833706f20a0c4e88aad06da066c39682ab066e0bb42ac83792d6e2ab411f831d085a1f1439d89e90aa5156689a82d31e6e3d547738f511d7e389c198c6af08be0cc22a9c0030aa623d434d8681013608ac0c285590aee15fc3098f588aff31a462987fb18d515de79c84a11c511566b0885590aeb00c47154559815220c48dd8b21150e02ec72481c71d490a0e155865924ea007c491865b0506592424c84b10ab23d3c0b486028ab3000c316428385560cdc4f485591e9e05a414184990962180a2acc2ab00060a0c2a9c4b10c590a0e34d8283063a10b4316822b813612442d0822a82e70a240b9450b891a088c10e817f2d060ffe57e8afb0fe62c021f9cf5d2802063480f43118c264542068c0d10e161d0c59a423ba32e08ec1788b34861f000c884423b8e1a465a0ecc95703970c5c5a88d9f160903461648f54816b000c89a409b8b3216bc248401f816a15dc35f801f0bbe026c2f48311039617341f184590d6a076411d830f298e03440dc8af915d9072e04d81d9016a15dc35f801f0bbe0c4435a823b0a4e50cc32c94b92776077c29386210396552c927826704bd0c4635a809b03b208ec2bb86bf003e177c2939433016a))) (q (ReplayFast.packedGroup 6 0x3d849a1861306de3d9a0e1c31101d205a426483452686115416d81c288ab4d9c38a850708da0b6c29990f108aa43da236c6132319115617c819a86230b8c0ad831100e2482c9a4444985ba3ada1b7c2f906db066c299431185c60c8c074d11122fe0c4489181ab1cfa0db40ad81690e224dac2248adf15f603a40758b3f06de2dc2224c2dd1fe50db6211831082d305a41b6918286cb141c9754311a2fe0c44888410986ca0422223c0031e950c6e2838e4c82d305a488f8f5f00e2056c905831a839736840e5443f80063d3221bc5c9184d103630a8fa1081a39ea216cda71b461a347d04423834e44a2208c327223d10360e29278881706a43e9440180063c721ffc77d09290fe62508aa487e74d0c88e43eb8a4e01dc33c8a73092e1be42188ca0839f00dc0e743798c2a0de21f4c121016d0f860018ebc87ab01241e343d1a62e572c3b743c785621d621d9d61d19150e9e0e28e5c86f31374645436d8006506c8b8435580063cd2190d3431ed500261908008868b000c8b6432b8c2a429a193c2cb23290c864ad85ef1b5d0abe03884a9240e0abc9d9859506423df2191c0031e890c862698490863b185477e431b85b643ba18ad0df06aa4052188c2e31e9d0abeab284d3009612a4668847c853f01a459c429b8df60e9491d40cf89b2033a14ac4b52249087627c821c84ab0124158854c8493000c8b5421d93c24eccab24209894e579206cc6b70d72151a068c001007647bc6429700816b0c7c03e86571d1212f4043c77d0ef21a5a01dc209003e23d405a94df0006000410480d923de189c32b801f11ea02d406886130d7e016404382491c7e12f46da8b2d0b4a1a5c01d80130efa19dc0b6821d076d036605a80d88493436c7a582db221d08260008985016a1afc02c820901b102d6068801f0e2a02d2104c6571c7e12f42d292550efa1a5a068c0010492000c8f7922b0cae1ae4366923101a255a410442498c26007c12a8249052a1f3c313829e852b000400f86bf00b2381c92b424984aa000400f824909ee122ca6f403b9eba140c1f9803b21d90956000801f00061c2435f80592456495c25e84e111b2378a124c00109ee007c24586bf00b20924001922b24ae38fc25e84e10efa55c46f14249889e184c35f80590c6e1de4744423b8a264d2a0fbc03703ed086601e84d483ef1284af04001800245f402186270a92000400f81f7231d063e2b9866b0929000611d86170002010c00f8627049208640c782af230108660008249226a095427d93cd0431095614a823b0002092489a84390086185c12a8f4f032e0a6c012916127f220dc4348a472c710a6e7a781971f824fe4433814e8493000411d80430c4e0a6c00f82550f9e185c1888249087a4442188c255055f1c2c888429f849231dc21988f52a4e118ca228336853708ec30b80010536500c12a87cf0a1e4b440d2901511b6414a14dc0430c4e08ec000801f0536095414f8025055e3d3a15fc4b128fd0abe30b801f22c20abc3f395271c350abe16790df09a2196c80a819317fd0a7e7a78d931f82143c0e282ff017620fc419896309a2405214dc7cf23010a56000914a84770004021909a8337230445c890b1166102a000c0010e2a184c0218627170d00060218627000203620c7c45907c6315206cc613170d0006021862701b2007c384823b0336447438490a9140a02cc00082950536063c27d93cd06890a6e30990a90ca218e47ae84fb24ea122c24696312df214d214ac0b3002a184c32886390d9a23d43df87bd052a4b442008534852b000c67a8f4b28ae12c433b873884771c248aa870921521c2414a85030c2608ea14ac98d1d5108eea3d88b92376561c7e441178a4201dc3e785030c2622e408b92ef11660bb43358a73283e125a116c14f032e4a7a06cc0430c4e036430981f78e122e1a06cc04301b2007c8aa911d0166140c309801f045a0a449fc81f7002908b605985030c26007c854801528f622ec4198963059e407c26890ec81b3010c309801f22aa44743a2802309363aa48b78071056e485428190a905be4fe44188837237621a47e481c50176083c176931e80bf064481640438086017c05f91371eb247cc4e440bf85a644da02fc043192e3d6416480431ab6010c06c9118808708ec05f829500be010c116845f07665914385850f0b550a56164823b817e444405f8043052a0a6c0f6823a8537325c7a74295808602fc0f68d92845b02fc8a541178a4201dc38486130a1e1f3c46088b925de242c459866b157a125c2678326817f08b402f87090086007c08b87e711ea549c05f81dd14e60a5414cc0031d250a5628780370942578431c86cc845b010c00f81170fce549c0ee8a7303f7000c8a0411783f6017a05fc7e72a4e077405f409b8cb2045a02fc2550136010c00f8715045a0a6416d829b0a06184c0fe801f052a0f6c02f96651d51017e122871509420a3c5c388d514aa2d9c59385af00be16c4a738b9915be14ec59f429ba25e3cfc21b899720920f1c5a783d116b10a6616490ed23e63d7214ac2db1eb908b600f809b192e0b247ae409b803e026c8c040d983da010a04dc04301b2026a0e5c22d1279026e00f809b059a44ea04dc01f013644740e5829509f64f3487641cb940a140c3098ea9000651ec45d8833205a586494482d32265036602183b5003e) (q (ReplayFast.packedGroup 6 0x3eba097c0d9076a076c40091ef0a523ec48a9812f211206b43eb9009006604cc1ff850722aa341c35182ff250e535c42288430932242c43491a9295a19ac007842b0dd2553c0dd852b04e906b609790890a0e410c9a5883f10b606b48a888652012500c0c5912a835b141c097908920864d2c4218869037a06b486592d5042e196c0d94217814214741398dc701aa198c2588429055659243b092c0835b422429488ed001e553c0c280f1035a40248ab8133159608320edd1ef1b8e3ec48aa805d0e0a076c844939722a20b44865804f042e12c415588ed085600740f5825d2d7a0ec439042179f6242242839043269646ec45c86f483b7076c82180ed26f5076e02e82bd20121c143528dc701960b4486593cd2442134c26b81850e9e45442c286210c0a327c3e6843103b6085ca7c90672d7d04fe0de92f72695036606c83b5027e000c8a0851f0a52007c33c84b10456236414589cd13e61e2c1a782ab13a904fe09f80d9076a000c294801f09520c4213ac185041904fe06c8275080e036413a8ebb076a000c79a851f0a52007c79e847d0cf2562c2588ee5091e3cec7a085c90ae6071c387813e84eb0ed413a449f8e1e3d3213ac4a9064503661da80d904ea4554294849f211200848a983ff00064d648a0449f800624ac8a0427581b20ed424f915509ee3ce4001803113664224294914107fe12c46e388ed22ae006c00784d5030a212c13a878306ba4b3a27bcf39225600c4844819709aa455a24fc3b501b23ec479c8003228214a44d9849f20120ffc001914122aa075c821928b2679127e6e3942b07ff00048ab41d3896223b43108585235201ec4f486830cba1e1c2db41238c22061410940d9876a036409181d28793000c7a441d383a6000c6ec9256856b000c0f682cf21ad074e1a282d7056a57ec2948f451eba3d64230849f004a1a9438284bd07923c3c02b865f08f63d7c269861316ca1f3c9ce88c10b92242c7748a8b03a64e8a1e4cf5d0e0a14a40128f5907922d947af43c98d4a338c45c932d1dd205241738f2e856b14a4001916f00424ef484a4123824603620ead47f09325bb41e44123876a048c6d0852100ee129ca3f82b503aa162456442b5925655d48c990a7231a15648ca41d5856a14d2091c3b505ae14a47ae802112563bf206cc12301b2075427b83ff2e92129c9e044f785ae0ffe1ff81d521910ffe48c8e671eb5036606c81238646000c091831185ae45b2091c32300060b3c64290d681b30ed406c82d71d823d747ac805d0d4a1c147af87cf29fd036606c831102450dc63bf83fe862302d436c41b79fa61c247ea416dadfe3d9a091c123027b195c252927511b2495a06cc0d9016a464c7e3918d00ba0bfc35794f90f9e465206cc0d9024744e41698f5a81b315c4018831101b204f4a0093070c5d036606c9307036e40bc57d40d989ee02942528a6725422cb4ab48657002615ac1b880d909ba1f142f387350d721e8c3d2816d0246085ca2e40d98cae12944c286d311b203622b8d4a510410cb60908a1e86570cac8c6413d865a04f218ec31d1eb1142ead6850a88ff015c23f86530b2211ea208c7090821157e88f855984ca1c2408b4553a6be4fd21b2c1bb06c9153e38784108a9b1ab4208454785fe2af229dc6530cce153a29ac4a72ad2195c597429395f206e457f4227894a0a4a0eac9190cbe0aac4f44149889e074c11395d70292584c00d81d48a17175449f89df0b9500b6253834100ee028c27c80512afe37940569345005a24f226ec529227a00ec89b442b8a3a10aa267c3b50953147c25288d90cf204744e6828a88fb562c23e42bf89260afa24ac7cf21a5124e29080770b121614136448d89f64fd4058804d036511f628f842708db12c446c44278cf2147c9ad828b00360c2c21389cd0df213a4a4e438b89b2148c155867929ea268c54e943307165c62215c8ed0b0a175400d860f0856060a22ad1bb250d0d5e33c83570df1110e00e88ec82270c240894423855659242518428880f000cac48f3487a3196c221436d8556101a07dc3d12e4d00b607d802c86371ed488d42c789920b1a188c50306350b1e15886591c25087600182c72261070e5108fa882d30b2479c415b8c260db2074c15b250203a20adc15b01d205a49b3804282b7056c187911102b703a494080e9003e05a402189b702b61c540018317166a0bbc1788fbe82b703a40ad91f30abd056e0748169008626dc00f83171f82056c17c870b1669056e16290e481d303a40ad911a81d3070c074815b043a0b247ad40e981d20d140adc1c323de11540e1831108460c3c0ad804b078d115618891108847070c8f789b485c3000c785427b8a0e140c76142558006435a0e1c2552236095487f80e904aa070c13d8e7d0f8e05a43878e7d2d9243ea13dc0e902d209540e1951928361c3c87d87c70f6a1324637842309363ff448f827b2169095612a81c301d2506c1a24255838605a412a8e7d01d2506c170425581d209540e142e180061c543e38b9b0f6a44c212ad41b00060b8416e9519217d070e07481c308aa11b40018255221911b685e82cf1e4911560e189b501d2056c02483c7061d0dbe280849b2b5e566a0e1c311038601240ad80e9078e0d120e1c31103863cf416d90ce83870c4407481690e2a32dc00181c31d8a3d2428393670966) (ReplayFast.packedGroup 6 0x24444d889f00c20a2409691bb117a06140ce8a9d201a513ca35864903760bb4308822f02761144979935a834f000c294801f1992000c01b84a1076a069c1a393cd24421e44239863909ae148c155837729ea0e8419c833f2e32088caa541a7806e12843c8887881cf017400184a1076a039c0d381d383a60c1c14b93a706da45aa14bc05d060e0ed41b6809e83a7141c01b84a10a52007c02e82bd0c82070c40895e0834f013402e80030a52007c25091f91d96069ca7284d309ae136403081d31c020a5c8b641d388be21e486b86790d521bdc11889df265d039e0018529003e33240e983b501ce095c00182b52b16413215ac507006e12849a5883f237621f445c84730d8614c212bd58b013d074e283803709424edc0dd9483201a04b441f93870b15070e28384a10c8221e4048889b113e46ec45e95fe81cf000c294801f1d96069c03080e71c0250ac8b640e78942000c43c90d71b1e50aa030c507006e128444f887d117a5b3c1fc40118022031c06c80e71f8a01847e3846b0a5200047e5406189423f240e98f8f0ca200dcab088bb10fa11c43ab88bd0222230448588b91a22343400181c308be1c1431d9013023e171448a88df118a23dc12b80610ce652247e54257a5ba158a0e9c1d31f8e47cc64b82571f2d074e22f82d10d4a55cc7cb88b901da580c7c140e781b21284008805d018e039c0e982b5057a13ec300830729724b5421492330ece196c35c87c4860f41b49d390e8857b429c9d3918c83a742a49d3918e81cf039c0e991f31d9603b4910918d203a09d6401905e83a7017401b84a108be074c27d92d10f22067423986390d9e1a8c1188601231e4e0c8304231a1d24e0c81a41d3a326180487540e7806e128435f82d104ea12c40738e7d0f2211cc36394fc81cf00dc25081d280230364063800301ce08c415e80111f7208047e3401181420c1c27d92d508521964a5c865b0ece49d400843078556000c01b84a1232645b447689e90c7211cc22a889a857b070c15e8fc91f2e19c40018fb9006e128429881f7117a0444476805b25610af600185dd038600dc25082bd20da43b486b84b10b0a43bc38493fb03ee0374633875702664f2215ec05d0bba070c250845f0c0242a48cb861928f649e43d98435203d08c60e18231048a0aac13a82bd1f921c140fb86392dbd0af6155803709420ad447689e90c7226bcaf042b580ba3b8a118c307006e128416881d3a1da36346c4823081cf0ed4073800303a645b48f98c9721ae0b3489841d38aa6464c7008fc7056a43ac9e682ab09b219340e942b580ba128422f82bd07864072073c1c305a2039c13ac037000612848b78fb91ba6375c118c68d2ae5070e28385051f91039e35f84a111da12c400794e50f8e2dac0e18693050d031e06c80c701ce000c2508529003e008c16b8179aa0645b2073c0c7076a039c0bc8003061a190c7a280770cf20fac4d086f907de5a7a0bcc0030a4e0c347a2807706ae29ca073c0e70a52031c00f80d908be0ed476083231eb63d6402e86a9270611f477440e7818e562c19140c784ea08c406c83b507fe039c063800322de11ac2949359022700048cb40c7856a102c001803708d614a416790d7083e196415592a313d249d40bc83d103d2044c0634179813e000c0bc84d522e1107e00091708817148403b82b500065aa401b846b0a524d64000840b0556515c258867d28fe59248c890ab0b121e3436d885120c5102e294846b0002101e16790ee856b24ac15a40e78006464c8b68505080e4d64853803709420caca3d88bb106621f49fc8185116e039c3e98268880f000c8b69193006e128422f94b3251224f48c6905f0376172435782d304d2208c4df9139203a226c20543ff84ea08c41ff80d8880b00047b543ff9eb6000c7a2807708d614a4476826684eb036425080231eba0364250802304ea03621c5c4b11f110d3e0dd93d484030aac10088ec857f00047644287806e12849fd80dd0ab604b472942759d82017428284a105fe02e48dd88b91145099e0008f5e846308c416b8322846303641188fef05ae3d72118c0d905ae101409382311d8e3b646798cef048a00dc250868d0a6108c606c82d7080a1c1435284a12ae6230448596ad006e578466e80ff1d81049e16b90c881b3049c06c90fe824f036411881272236000c7989108824f03640019109046213e416886352171047628f88e9094e09c408e86790cbe21dc99380790b1e164c2ca924b0d3a099c6b8812684630364790800322120b3c16b90b9294a446a0edd03b083e41e40de952481b303640ed8e8a844f07145d241db81b2076c14c421785ae38920edc0d9042e076a07ec2d101f9085e27c863510de3cc475341db81b2076a0fdc6af0a8d05ae17f87050d4a141cab993df117622e4003887523763394161816b0175076e71480f11d4e0b4c05a8e8281e30b5c71440d981b2076c29480f1003e133c8a980d9076a03c426781fb2112540c7d885070dea22e48dd934b08fa410a0fdc2bd201211f4a818fb12086032c16890cb279a48841c581850e9e4542097c05109f2147c25282271c96236429d40fd85aa4302078c0d903b604bc06c802d042e454c40080b1279a432c07881fb01f903c664b80f0842f0b44865823124420a1c0fdc1a5057d04be06c812f03b747bc0fd41ad8006))))) (q (q (q (ReplayFast.packedGroup 6 0x776294801f1eb9076e0ed81cf0022357c76093f5009e0b147cb41db80220c7c29481da829b15740a641db803e59e20e9c27715b1073e1648010829b053435588870dd61ba43ca862b115d05363b987750dd903f60088e29076a03640088091022e010c0a681cf08be00f40e980fd1cb632a47528e351d4e0c4c9eb8e49084e3aa438282e9184e500473585c3030a03ecb8941d380ee02cc29480d900220244021814d039e396c753802126b600520e7c46b0a5207260008eaa829b0244008814d1c5208049bb41c3a95a01ec007801b0a3a236414281a307960d7424340438086004414c40fd8a0e03f2021c1170022010c73e8c9710de3a9a07ec5031c6d010e008814d0122004406c81c301fa010a0e1c011059e38a2021c46b0a52010c755419d8c325b0a0ccd353151505e6974883082cb07145bf94d8822f00447418011022e0b54753414d9a1238a208bc11700223a0c8f98011059a39aa08bc0112c0e38a207ec2011cd5037627d80a10a4a09cc0f488f1127e4ce406240919cf6004608b801101b214a400180dd073641e4884911b1f42103404880fd223103fe02681a101550376001811700220364294801f20f2442488e80dd2232157c20640dd802214a400f911d0d7e037406c80ff1f4218040e441178022045c88c850301b200dc250852902ca0e6c88d854f029a14c20b2c01101ba1afc64b82830391045e00880d900064424a598fa1022e446c04880fc829b0b4421641178022000c88494b31f42141c06c8529003e44744778286822b1474236942a81bb004406e8529022e036483c9119081a04541cd41178022037406c8f210a52045c00f9684822f000c8849079006e128488e850501fe3e8402e955d03b651ac2158dbf06c903fe0019359221103760088529223e037419480d9006e12846d18da72232140ca3d88bb10fa11cc07f81158a52447c235800081ff0e6c88d80ff1f4103760088f210022447c06c80032212037407ed58b22390376001910903ae40ec6d38da303fa128428297410e1222ec46088b91066242c8dd933d064a3e8406e814d039d03363be872b0e6e1de43348698818f06540b240918d4a1c1428284a12ae6230448596ad117246ec168805d039e0374adc93df201a04541d5830306022202008c0110a52000c04880c7003e05e2063c091018e004406c83b50199039e56a8199127903360738003094203f4066916d013e45ac27d93f50c2a1944ab080b1001e013431c88c3030a4044435813324ea560410640cd81fa039c250845f127a06ec08b80cd244247cc0c2918d214e0cacab086af1172230c4df886b20be08340d081332039045e8c990a9231e13ec9fa86152ac202c402688c3030a407c43591c6819b4f94182852100ee2b5449e80fd01ce033408b92d1034a06660fa83830331045e250852906560e2a066d3e5060a148403b8ad5127a03f407380032d52045c0f18a5b019a14a4ac783b10a92189c17984dc822f123406640fd81ce5844001845f132e03f48b6916f22d641341ed92d1192e172480881852a0e44c207eca4f08a20e0c03b961300065aa4ac740e7a4e2149400196a901ce4d648b684fb27ea02c4007804d0a59039ea5993a522da003c9fa4091802203641da809101fa540c7ef80030942117c8b580e70d5207740f3809f209a3084ab040fd9fbe000c0f780e7a04a01cc061830d2a065aa41cc82d50b5244c2048c0c70022036407380fd0121005e03b893d092609b4248849704fe005a048c3b52c2202441298117279a488426981a5033a000cb5480370942117c35287052ae607dc45c88bd0c720444afe92c31592030409481d522d626fc82641178942045c0d280ab0162003c26991eb05da069c16890ec834f000c16887052dde233c86b41178942045c0ced061231e42a4432901e822f0b44382906d21d23fd4137903481235844250845f076a045c9e684d3012211bc91081a1279a134c01b80032d52128429487052ae607dc46088bd0c72242c08892c323d62b5406095ef05da0c140f182a72dde2a2c12f866b0f9a128c8cf94570c4e152c8b84091800627640489061209a01dc49e81d5025209b208bc00308de0b44382957321ae43a408b90ee81fb00440738003018e03641da96a901fa069c767803709421414382957303ee22f431c81112bfa06720d3c00305a24d6486b40fd8942070c1da80fd034e48820e1c0032afa07a4af4893d00b6027c8b7972d2021069e00196a9036611bc01b84a10a0a1c14ab981f7117a18e4088962d033b4b0c9be40e7818e004406c83b5277a000c25096a901ce53940d580b1001e134c5db40e7932e000c22f89d90122418482687052ae6045c83140918b9259542374061876a0db2008c0030a52004400f80c701b2128422f83b500c23ee47e380911f8a140c23e8f831f96172438786132b41024603080031a59018600184a1076a0174073806103a6141c0018529003e00dc2508091214e45b480e8133269e525c8fe905f0c220d3a048c0370942095c0e1958b0006374c6eb868d238645c2030c0e70a52007c1da81a700c2463480e809121d603b413a9220812314a400f805d0942117c3d9823528d5018602e803709420184048879108e60aac19c82ed0d864f7a048c00308be435c354847d04610186283805d0006128432088790712) (q (ReplayFast.packedGroup 6 0x16caa840ed811e00240038045083a092204cc08f000e0024022841d063e046415b811f01da050404f861500061324afa814b02be0264096805b00de4be40c292d909a613646ab916e823f001c022841d056e1c140768141013e4e5c02d920e81db001c022841d00060b4486c4065808a10740a0809e8013001c2948009196e019400180ed1d723af414a844881db14a4003806501d2000c047854f01da047c14a8401013e53649cb81c51186016c435920b13c63d3208fc08f00ca03b40b5811f06f2105208fc529000e03a4b2c8ef281db000c0038f231e8e0a54b264065800e14a40048cb7011e03b40a68065031d0246048833e80cb3b0400380490c2a0c7c08c82b704f6117c03f81c5000604f41ec82270992066c038934306e20f1cb948e0319e604b476d86a92c8e3bbc7b5870f0b7e4e5c45d88b91186019403391a7023e46ec43585c50176084417682fd04d610ec2bc881b06f6569c44788d3079625f42be8c350b3630ca0cdc00319a63d2c24f81c50c2a001c18f8119056e4e5ca6c805b1186482c435812d0296057c1089719263d04f60038227027a1c3c190813d0e1e10fa09ec003038a1854003939729b2016c46196a1241621ac096820d027a4d0c79981951db5063e0038529001232dc0c782d11d6d063e0c7816b85a205aa0c7c14d044e03b20bfc6e7031e17ea0b5c00705c24d0c78a414d811e3d62076c08f000e14a40048cb704f603b40a0809f1d6a4d0c25a8f030e0a0c7478281478a660bfc0cd40ed800e298477f4009811e011c0038f3b0a0602c477b80ed0a9e3c6ca6c8003118222e479a890b268612d479f800923b23aea076c04701623bdc30a8007140a3aec06c81c526862e4479f408f811e0b2c04ac00726ce0c3a047c0070a520c7c5028119029a0284022814705524f3426984d7012a3f64acc894f0296057c00d801d00de1c9412e81f1011e0cd426d846716e502569e684d324420aa402280a129ca03b4765816b2062025411089aa82d70aa44a64147829a001c022841d05a20952092c879113e22f40038045083a28147c08501033a3e1204ac4d716060c7c08c8095028e088410f8215066a114c303812508cd05a62178452829b001c9b3832282832984003413d9e5a0654769411d8162001c9b3809e822f016c8d540fda6ce111a06cc04706a902c6003852914c203a2057c2e320f1024e9b390f0808f024c023800322da47bc4cd4093a502001a048c44b2e49011e1578006801346ec00440158ab6011a008c08115a5001e00380d90596000c00a916d0022321400a800701b2000c16290d6802b004400a84f90c6a001c06c80931e0d005600380d9002a024c00880af1f8e016429484a70c6a4c9c32f84d311b202c4138958b0cf2164c2ca858f023a15240488b8881630c7c18b8ccb05de2cd2057c093000e35dc06c40938022016409e409197062b745c283af0c89010e1648ec0802b01dc008800701b223a418f82088023001c8a9801123e6001c0b480d88023001c31e80d8800f004404880150086396c0498ea500063a4c0038ea9015e1264159805b04fa3aaa057c00700223aa400a80431cb6024c75280031d260d8c9d340938022000c74980070751010e04882cb0085024604980111d4d005600880930a52005418f839b1c6900560088091076a02bc00a81031c6900560488011000e0052057c01101fa0a62008c011015e01742838093094202c4a8740af80220b2c0498529015e0042058c715064d001e00382cb0391001e0e480030086045c0a6814102d606940588e931cb60bfc003849902fe075475294d1038a2dfa0bfc505235252b433581a726a6173a003c2ff0e0a1a9422f94cb2caa4f7c45d88b90b86001c43a91bb05862df41e281bb02fd069e00d805b25f61e0a058c0b1034d05ae0e480b10086053422f81a702d6126472d8e49039e075421b8ea4839f000c7498505235223b4335805b2736211448582ff0b9d05ae05881a7039205340b58e48834f053471a40b18006045c0a08043029a11ac29481c9039e06944789221015602c400784d323d60bb40d3849903aa5344460890b0b9e19ac1a085f483ab0c4c75241cf80860724001814d1d26124c0ea41c9829a024c753414d812600442948d5f059602be18f846b015d05060a08e290592000c0a0809301fa085c74b4141812614a425080111abe0c7c386800307360b244978ebc8127000c0a68e93012614a400f814d1d51024e0a681411d4a024c38681cf09f60724a018e41192e396ca6c88bb10b64d5c7248c87058a39aa0e4c14d1306024a0a0c553039d024e0a6852908d607240e78117280602440218505029a1afc22f81db093252bca56800f00b605040ee82a51c6a3924100939b0196024c73541db839e045c0218505029a117c0ee935903b614bc45d88b910ea46ec71a86af05fe2df4441944f037606f42e180071c920b0c0d287c883b7010c0a681da83bb053472d41dba702396a0e7c14d1c520b2407e414d83b600440e781dd000614a400f916f043a500c001803709421afc22f85050e1a51dc0fb93fb117623043ab890b03ea09148088dd305e205320fac4a128ee22f40889403013e000c86b94b5202107760e781db0022325c8f98003063e08920e7c1db039e0c8a0edc1cf002214a400f81db03ba4fd402782c521d9) (ReplayFast.packedGroup 6 0xc8b341418006458a09ec003201d04d60018e90824b000c86a411d80063d0a089c00322c103f60018dd081db000c74e40d98006396204fc00321c1025600190b68127000c873408f800639a2038c00320d501ae00190de80cb000c786405980064392023c0031e3d00ee0018cda8013000c7e140079f82000e02c85290012007c01d8003000e01ac023916f11da044a02cc0590592001c01d8a0500ca023c2af8070811f001c01d8a052d1601c6001800704c600ea032c0070a5200ec502811e807701c42ee8065001214a401d8fca80e301947e2800726ce000c0328fb880b3001c004940d000e1324282852900b20c7c38680e906464d9c18e8071068219ac1d9407180ca3b0202cc00700121afc02c807126ce023c50281cb1de6157c791408f800e4d9c0494071800e023c0384093801201942948047057d023e502840080e30f84032c00700ca0b1c004406785924402032c52900e2019c004801f12e614a402380090126000488f8529008e002403380930002025418f801f00e2380c03280030d7e001c0478717121e0adc70b917b233a5ca40e2902b12c6064c59c8d25026a20c441b881b237621a4a20840f041d024e0388092812b001c004940d00e214a400f8047080a001c004940d00e214a400f80fc80e3019c3868709223e02541678007056e01c404f809500ca000c86b90e92e520714b83817927f1027e04a82cf013d02c63c683a2813f019c38480031ab2001a038c071012b001c004940d2c7e019a038c0670e120b3c02390d280cf01940388095011e141c0338533117246ec28385290012007c51d918e80cf019c03885290012007c88e409580e2024e00185290012007c003936722dd023e2948009003e22c2038c08f058a01c2047c06500ce07f428380950a8614cc45c91bb01da019c04a911880e30194003807106f209549b390e880e3019c0018007216a4d9c033806521764e2403280ed2175019e03280030a0e14a4004801f000e019c038808f007a45bc9b3918f0c2a500415b972905bd023e038800700125034294801f008e111c9b3840480e301c41678007001250342948047011e4d9c133408f800e0024a06832280e3019c03280030a0e001c047803d21ae01c49b384b321d21854a0091d12e0d023e0038009281a0194170936702ca3c42033c00700125034294801f008e019c79f82cf21a1019e04782cf00ca000c2838047000e431c03893670966433430a81c529b21254033408f80ca001c004940d008e3d0430c80d900e2141c9b384b31e7607143e7826500cf230445c890b11665acc0bf406580ca0b3c058809f0012011c003852926ce00048394065823a02c40038009281a14a402380011e09002600480070a52023c65b8fc7000e019c049812526860194004918d06f2464a049c009000e4d9c1a240678a0e001c004852900ca0c7c074809f09664d9c8569343215e0be40a6406580ca002488d4065800e019c0328529011e32dc0048047055204f44cf80931f7a4d0cb9485371eee064c10c8fd48127001c294808f196e04f4011849900ce0aa40048507012604949a193672e52409c81182ff028640a208bc1bd25d5024e032813d00ce001c049812526864d9c0ad4093800e18540e28b39022e3492033c065000e14a40478cb70012050401e800300ce3e94886850700e209449b390052242064c30a940126b61532033c14100ce001c0928009056e5ca41678ff880cf001c0328141024a4d9c0478529196e00244b188331176051c0a0806512c620dc43488312376064c003812526ce024c1ec808f0012141ca80934302b618540e292f11a4a51041078067232637ec6ff81350606086422e415b8326023c00491990432466a049c08f000e14a465b8003001244e40cb93f9106622ec0498fbd26ce051e9a18fcd036e5362049c009227204941728007011e0024049822d21f1050603280070a52023c65b8009027a3e942838003221a4d9c8908615038a4d0c893841116fe14ca09ec065000e14a40478cb700123f1c0018009000e04f4022841d22d904f6003800907924d9c7b086150012001c038935b1ece4d9c7b084b30a0e05b40a38f68824b00241a24065800e14a40478cb7001204940328023093204f40a08f91013e141c038936726b642b485782ff029b42c40a1c0070e12056a0a0d1a1000d04f603280091f56001c530812480cb04940038065001204940038a611e01049600480070a5203a483e408f8012011c8a9400985ae0b2c09e82cb011e00242a78007024a05041f98009061d05062838529000e03a42a18533117246ec0769118824b0024092413d801214a4003813d196e3e8209ec04721fd04962948007023f03a483c40ed838a2df204cd0fb0636447a004c007001201140478a05083a050c04c80ed024a047c22f8141013e04f439282531f06092c7ba413d929e001a092c007140a3f12076c099011e001c5028009008a1074076811f0282027c09e8fb9000e094c3928615140a126c0a6959b06de049444d870f236e4d5c7bd414d800e01fc3b6413d8132001c50289b8823f001c022841d140a011c0d640ed800e2814022841d0286011c03f8fb30ee23eecacd849b113e22f4076809f033a3f42076c007008a53944ec4099800e0024022841d013248840c280ed0282027c30a95992bea))) (q (ReplayFast.packedGroup 6 0xdc47ad430f83462b5c2749727262e07e4ae58397025204242f689f2855b085428c9433016601841b19587107e071428881a315ae117c7ad91a70b860c3c07d8f45055a21fa1b1c36307520e8400f43a986c638a400f85192a410e2e33a929a86c70d8c1c583a1a8c201821c5d4a307030d8c714831f04f201b4030436386c603b4b97806086df189c2a48b0e86db12649a74349a0363fac9eb8fdc858f3e9c00f406180c2023e95f801e80c30184047970503a90186030808f20110186047806103835b140ea416f8ea609c2030c06102de023c0198b4d015220c48dd91512b0e42220b7c08f03aa130c9918f38811f023cb82816e811f023c80e816f00c2023c1b781c12d8a0b1a1a0c2c922350b1e02e918d1672429a0e0c08f1eb505be108808f811e072416b81c08237130c989958b0a4600dc7a28cdf093a0db4037816f058e226c096887708e2156c08d41c18382023eb82808e83830d24047806106825b14a2a85dd0dae3bf4ac581c11e890d0618f8279011e177403086d7042a09ccac58113038205e419286210a460aac9e6922129ea0ce41d084d72a965c620e0c49d0a1a00dc099933b23fa20a441381c110fa46ec453847308e23e34a0283510c761f620b7c523093a1b041a08826811f0b5c047816f06de3b520b7c2d702de023c28c94bd1eb105be16b8061011e05bcb6282cb07010dc61b88efc870300dc790907912ce127415e910882df5b14261932307023ba4391816e87030c7c13c80371dfa11f44b3849d1e89023e16b81c9011e085418ac32505aa0c521bcc2d504e1023e100806106f205e4047820886f309e403f83790932127408982170a3e19e4a17822b11b20a2c1bf89cd0c4e058435e86bb13e61e2c16f869686f300dc4b38178811f04cc0e2958725ea5a52030c08f00c23a9a1b6c4c306f1023e16b808f06da0dbe27a8dc286db0184714408f81da0186030915300c2023c4ba81d50bc23ce2047c06106de0752030c08f070201841b68b1080c30e04047806106da4b94446406180c2023c1c0836d071645b417191088717023c1c0836d07150de630f851906f251e21c5c963106214641c5861f26260de626b84d906f10e2e0348b391dd50db60598023093214fc8df84d90a320db21c4c09d067a04b4b554381811e0dee16b8210811f023c2f08f5b06de47221b8c0b31e423d647af81c50e2210f4589837116b10de6034850d2376229c9b78f8d03760bb42444371918e1e5a1b7c519098a46fc29f84d906db0c7c08c82b72bea0d960af814b0b66595c6ab408f811e0d8e1a4821086ab09c43e3845906aa2d721afc20126ae056a1a4c2cb042d033616880648123032c0c38348811f023c10a8045063e0ed415b84c9019a1b74904408f863e0ed410a93cd09a613641549599129e50cc0484061a6863a9c9a1808f00c20ba47354231838a596a047c231011e0af6255932284634d0c714408f80c24d0c04782d104610a6614c82bc80c301849a1887a80c30c7c0304357803e14642ce43558f6a0822105c20b01d10d3e2788dba868f0b8c10b43458e625b6a1a0d4cf09d23702163c4d9006e0ab47a284730a1a226c43e88a7058e4aec1a8433589b20a6a0d4c1a91e51033e28c86792a3a5c2c03d80ce86570b240c74329a6de45ba193c211064b0b4403543198312056a103c43d0e222d620f8c519095a18a20b2c1f103960c640b24153898e1a7a036c06d064901be35e820680db0aa428c84c71d02571c719806f00da054c26c8d56864b131c15b94990dba4c0a00ac35f00290c8e9a1811285470ac415183d50b665922190c255031e0b8c110431d85ae401214cc1bd05310c6e2eb85d90cc64eea101d5db0552012410142878b2e3eb2101c4c7288e0a1cae340f5840603d20fdc70b03f506ae0d58a30862f0b2488143159cfa09c200bc521002d0a6e09d829a86271dfc23f430fab16109a07dc1a301f50c1e28883e88293326c0a44305ab1610aa068c5dd01a10c0e27484de85f7174417d428187020a0215ac2b527b90c062eb94b685fb19fc00f42f9856a2572179c5ff003d0bc68e0801e85c312f41f842df92da13aa07bc6d701ed02be05790a6858f20fc4548daa857f085c1718210857b04840fa42b589e6007a159c519003d0abe2668816854f00d402e828f25510a660e28164852f09e466642958a2a12b4a0842878a7e01bc2d983a28007000c18a4075800601d2142c00316110a0e0018b0c84ff000c8e9427d8006557a13dc0032c5509d6001918a84e7000c6f44271800644d2137c00319ad09ae0018cd484cf000c66c426580063d4a131c0032141097e0018df284af000c713425580063bea128c0031dcd092e0018df08493000c38c424580061c6a11ac0030c3908c60018ea0844f000c871422580064592111c00323090886001909e843f000c88a421d800643f210cc003222d085e0019110842b000c7a74211800645fa106c0031bcd082600191828403000c8be41f7800646220fac003213907c60018e9e83bb000c8a641db800644fa0eac0032295073e00190868397000c80b41c9800640520dbc0031ffd06b6001914e834f000c8c3419d800646020cdc0032225063e001907682ff000c85141798006426a0b6c00320ad05ae001905882cb000c82a415b8006414a0a6c0032095051e00190388287) (q (ReplayFast.packedGroup 6 0x53cb62806d01c6070408381370402075c0c6812e826f5b140894107ad8a1774075c0010411038e0a7851300da038c4208a8705fe053a071c4610d7e053c036805d0072044444f81c10d821274b4d9145026e038c0758819020e1e24add87572789053eb62812a828b00ec0d6414189e64f6432c88fa82630bbc88e412fa5164fe2095c003033904360018ea880db01b4b6280ec80db2984036410799fe276a07fc275004a089207ac60b04c503a60fa81a701120502028c0a3049d000e01d800300a20336312834e80a3007c028821080ab0b3c035405185ae00ec1b5800300a218842bd80f480a300ec25e800304160154028856d160e18340664051842a056c0e4820101da0144a72816e80ab007c10880e9068e0152074c03b097a007c10880ff01d2015207fc0030076015c18f807d14ce183432f82ab10ee0ddc2b5847b0d361a84925929b1542134c33d878d0b5a164c07f84a3039a4c043e58107079e05dc0958978820f4a6c0e881072d7503fe0cf844f079a420c20440f5aada0852048c5810601015610a803b0472000e001809100aa007c15f40918122000e00193710075024601d8003042a09cc106956c80df1ee410a405580aa00ec0019371003e0dea02ac03b00064dc402a4061a3de085202ac03b00060c7c03e821504e655b2001c03b2936000a023c30309dd000e0bc82010006018400f803b038a011c02a831900dd01562b6805501a602440c2827b021a09c4108836101d30ba40354091838a01be2888090808f018400180e900de07140ad85c9008e044c17182e92e52085c154806a81d300ec03080030eaa09f2030c1790402000c030801f05060714288819301231584076406182f2000c0e48201167201a419140038076000c9b982148007018410a8179007601fc0018165065a20fc42d835f0391000e01d80910f7209c401d84a51bca156c0e4820d040204cc0ca812f2b0e000c07a409182f2024400f803b0f7209c40e48211040200cc4b38499137a0b9c035406181da018410a40918392044c100809102b5018601d84bf007626f400f8326808f4dbc41f885b25da0624445403b807603fc030804701d212ac1788c7c80c300ec02380ff01d201846e2811c81d30b5c07440ff81fe011c09880b3019d04c607f804700c20c7c13c811d8a3e12ac46c951d0cf2473c145801b001e08ac18589cd134627cc6d981f10f16166c34b876b021503fe07f806e81d3007c0ee408f832e1582036d2e501d1011e04780472e0a01b208dc14502ae4bfcb8c9050820f5c6414d406d80da00ec07f834080db01b48a980ff85ae00ea036c047063e00ec030827900da03fc05980232d8a0b5c45b913927f220c441b91bb10d2041c24e936f074e3ab2083d09722e6053c8bc40ff80760184023831f04f201b405980232d8a146407f81070bca4fe441891bb023627c4756411b865a12748b940ff81fe046a083c30f2866041a08dc2e90213435c24e8e6a820f034c187899d0346041c3f286f70cca19d497f810902fa1d1c431871f0ad20c02083c3cb074a05ea07fc31f04f200f4b6284c30a32029c05982ab00ca534cb91863901fe156c23a8d3f11364eb48dd832d17e903fe1b0805304ba08fc24189c10572051497f9719088a0cda077c8e30469011e023803b00eb0b2410b40478076365c01d8075055600ec03080b300461264b91804704e25cbc17580ee80eb0b5c0ee404785560c7c1da836129a6538c31c823f06720c2c97f8f29291e06142ad8d3e807700ecb62804680df007c1084047803e018401d82151d960c9a01dc03b00c2011ca308f3880cb034c02981a306c21dbcae680fb020a169c29c404783aa00ee07f82c701fe01bc01d9705064e08440308cbd00ea0d5201dc0ff2e0a041c01b806f01fe117c03080df04ca0954133826b008e562c08e850d093a00ec12881bd269a21fca2d883f108218fc31d828d10fa22ac2388351280a151498a83ed110d00ee0308265008e562c08e937900ca09bc01d80d509fa0a644aa410781fe0184b82825704ca5314066406f81fe018408d82ad00de5184108406f80de0184a3081792b16518408994610bba037c056c49d0a1a00dc0ad81bd181621fc8fe883f108218fc098887d020d01be030958b0baa1e749db81e503d6034c0d09461063e09e42918273022602b424e806f07a50ab608d806128c25cbc07640ad809a0d7405697190669046e10a80ff0702187c08d42998ade57343e38366820f11c446689e481ff023c1b182ad020e0a6407f851909ea130cac18611214a40cc02e8511024217241838841108622ac46e85f90bee1f342b991cf0a22017422f93830d461bdc335835121290a66030838b01fd041e156836300c202cc14c810701fe13d4261958308b20f8c3e3861106de44dc1c581f3231a41748c881bd0f6a307a1c5c04d0342504a1b7c3e3009a0714ac3884310d2083c0c2941286070e2c1814107a8c20804a30827100ba561c41f884110b621f4088810706de062c0b6436fa8c20de2083c31f04f2518402681a101a611f4083429984a6018207fc06101660dbc07f829886df03fc0f9836e820f041c4eb42ad855a1e6a1b8d587108222ac0e28511006e3d1424e887f06a22a64a4f42ad9dfa3d6415683632b0e20fc288845f1eb650ec77442ad9eb202cc030830f055a) (ReplayFast.packedGroup 6 0x573408280fb0b4e24ea013c02702c601c4036805d0072029c02f94690b9220fc423883310fa026c22f93f9069a4e0c0c886a3227213cc36786390c9e1264aac8a48813701b402f80710136009c01c96c51a6202bc169907e815f51a442188dd107e216c3db818b2279017e0368039004e4a2c02f91368137009c0b1806d0072144c00280b3013607cc05791371fda06440de8560815f058c05381af000a51a442188dd015e3f9c3db913c815f51a441f885b0b92071c0c8817107ca0f7c1ee8bb5174e49945d4409bad8a01c2013c06d00724a2c013806d00e200e404d80af29020dd419890a4815f01c404d8d3100da00c40b196c5148602a204dc02702c601c4002802b201228fc05a8ff505d24072015c071000a5b141a44027800a2c4401c806d01be20fc43e80af00e234c408382e3004e454c04d8e1c804f0544036834329420bdc2ad802700561392083c0711a6201b402e803921fe446422f955481bf451ca349118815f058c03880b303e602bc698888d29022642057c163000a029c7f581b1075901c604b807100d60ba410889f700e201ac17480eb0421025e00281c880e300140e4820100e201b401c809712d20dea04bc51302b651a42e48847266e0752038c0710401020e94580a880e301c413e80050392130402a407184e6083400281c900da00c402e80390a2602cc0bc9587038a2104088808f04e22674167806b01f657343b785d70ade04b43a3808304821b7a036c0ed1d4a01c40368097016602bc06f93d71c923a4c28a8eab045a3a0c032937681bf396c057c0971d260b5ca0a8ea6812f0b5c75396c508f2025c036883f1d4a20cc0578e5b27ae39241e89376815f396cb8893f880db01b47454097a6c200e2038c0051c8101b60028d311c8100e6001803922aa0434001806d016638148c78e070a2201c485481c527ae158483082cf05ae0a448769193063603ea038d6c5033900e6001803880db001480f4039800a407c698819c800b001401c80971a11001603895d5000900e6001806d0266017401c8963106a04440418193106246ec8db84cb00e200142558515015e161430f94ad00f201ec06f8107025e135c2788605086204c43c689790fc504c62558289282e1a842ad86391a7e4552097c61f2525041e30f93d520c1037e038800300da001425581930a2615840dd947909ae07fa057c00300da258c41891bb24ee000c057918e81b3187ca8d40af8006017459c806c812f000c0368963106e21a4038800500fe4d9c0c98097223a463c1189196812f01b44b18831237601c4002807f26ce02bc167809680ff01fc51a40af800a4d0c03680af26ce258c41891bb231e01b4057800500e2576c098938c815f001403880af095e0a8a057c00526ce01c436b806d000a576c4b1883123760bfc16b82c9271a448204bd0e9077e42e203fc23d0b3657d2036c09700da42a4038800509563e9c167806d01be41b485282c90cb241e417f82ab085252e4211807f2776100c841407f80da40cc065807e800b0014057807101b201b4059909506b2422451f9752815f001403680af05920b3c83240af80e2041c002806d015d041e261865924ea533206cc00501b201b472d40e3856e57d419c833f0296057c2d98421073e054a06cc00501b201b444640d9800a01c4001806d04065d4a04bc06d2479001606c8071096e0014038841b01b10016083916b038a01c406c84b701c6144c0c9803912c62ce42b0883500b60014749884f0976012c9168096820f0a7c08382d72319041e14f80d900e21ccc6ad40e381c6041c03480031672463a083c00322dd038e038937101b30364071803b22a9038e071914101b303640839721025e04dc0a295671cd5051605980230932258c41891bb1f1a0bb40c9883710d201c415b8a350c220e2209bc12f020e5c844b18831237611ac01d80710406270a097c963106246ec08382c908d600ec9b0911c820f0c4406cc0d912c620c48dd9361020e01c47d3916a820f03644b1883123760bfc9c640d992c620c48dd846b007603640e2832881b311ac01d80711f4e463a038c2c900060674036810700e2063a03fc06d031a509c819407184fa01b409b85cd00da04bc0e7845f00fe03649b381f50d5e456c81982cf05ae01c41e88220826f01b40a7806d00fe03642648481026e012415b800304c20a7412095a8826f01b432c8284820f041c4b18831237601fc17f938d04024d9c076410792c620c48dd93610225038e17f835a80ff04bc001806d00fe017409b8145028e087410f818f04324a440c985131672138c0838561033605bc0714147828a000c0a382e304e9051e0a2813700da029c1908d27228d051609b800300da055c41891bb028a04cc1319147031d0516097813702ae20c48dd8145106a04448db805d00fe000c0368039010a05940c7821909c6561c26585130336051c806816f83760c120b2c05d0072055c41a8111010a04bc09b883123760514360849901060a24001806d23ba0a3c131814300b2561c32c81a713d252b20a2c145228e08720abc13700da258c195413780da037c16b8137044234d40a7c2cf00e104de4b1883123760b5c00180df059e49dc13a8d3500b104be1bd8c8500a9041e0c98039022d038e171814680db5b1416b806d059e0844642806a80db01b4b62837a80db)))) (q (q (ReplayFast.packedGroup 6 0x72401180051daa47ec4814027800a3b54a7581c8804700e401194eb004e00d401196c51cb5009e01a8027012e1fc401a8003012e3aa428981fd013a008c01c84f50166518415293f51f4e5c2c0098ea51d26071403480b7107e216c9ab8e49007f130ca6696cb24ea01fc40e40358006008c26180bd007e01d405c80bb013a00e4011809b004e00d401c8023011f28c40c2808e817b00e4a3080228137177427a90092e16122c810809b202101d605c803f013a00e40118027017a02fc153813305b2031c03a901a818f13d4a3c40bf813a008c7d380b9017a144c01f81fd013a00e401180b32232518451893f5282214fcb65901b030a004c93a881d0c2204cc09f807f20b902f626180228177008c01c956f013902e601f8027006a027401c802328c228c47d3901f030a023c8c7403f804600fcb6280af800642a201fc03f01661b5c02e809d0072008c057907905fe3e9c9fa90a50026130ca668a0f2d9649d440e8611215601fc0ec9032815f5b14011409d8072008c27a931300465b148c6802300725184853901d038a025c7539587107e210c42d8869232a4d5c063905f296244e204bc02329d600e60028f5b00060014011809709e65c2c04e80391c51027600280231f4e3d64279970b1e8a338c0018f5d19be130c92b8f5f09163ce404dc7cf093a2db204bc0051e4200fe1628026804702540018027042206741068273281a03b402e8097107e21d40119403039249fc0ea845f046e1abc17f803f0586032406583c502b606940798180812f5034076800324ee0672041c2c5042d009e0138083042247cc04ac0050429009e04191fb000a3d6c00280031eba02547908fa71eb2009c7149147108a242c0fd8f5e804f000c0134095800600147ae86591f4e009c0338871085252e47ac8e290c221ae49278f5f02ea0f447744083810601ac7d390ea810701ac0028f0f21d6020c048d6c520d9020e8748083146206149fa802f281a39ac047c05d12ce04cc24c970325f1020ea308ff480ff52c493387a50306218c95e833b067e09dcaa04075a80644da038c3d70c0a01b62e987a709dd019e261814080ab1c2cb21405388be11849b381da805720fc17f8513150e00aa01ec03302664d1c197402b8d5e0bfc289883f120a02e49b080bb00b604d40dd851d0b0a125c377805480470b3413840198a26066405e4005800a00640118fa7003203b403a805d012e001401e85130032008c18f83b500ce4c1c0ea8115096205e4015815b0386014c1824067812e001405989f702260d640ea40558a3a0e52029c2710376023a015c1890055001616b83410032008c00280b306f60b5c753901d1bfa3804698915306b245b401dc03b09ae4c4a025c71f0f1a597a01ec003007a45bc00c812b01b2008a01dc4c30c3e145c2c281ff2e2e00ea01ec019004604ac9b8803d0166012c1ac91548097012c171911c809704ac00c80231f4e464a01ec0191d5100ee2c292cd2d7a4bfc73f4019800600ec0ce803b00aa006401d80050392056c0aa876f04f9006600c803b0a2600f402582a92e52044c0bc8069031200ac1bd895103a9012e0aa82a9035209f201ec09700770064002803b00fe5cbc808403b89020064001803981c628d2015c03d022d00661a18005298a006416481b6803317cc00c846b0076009e32c82b1098a01244f4952b10e249d435b86d480330014013803925ca012c69893e30976159c1648119200600ac6918517003203e418e404b85ae0c5c01c84f3098a009ca3c80668073075401380050072072c0cd825905b6027a01cc0050392012c25f81550ada04048d880d5013a36b436489470216135c26c869108d20fdc20185c10b7a1dfc2fe87af1589009e16480270a22001408f81b7043a071412c93310202025402d81850695009e164802680573f946989074804f020c69890fe80470b5c01182c9223601c4b628023004e417c059806d0046014c1ac802b00e200e428980a7231a429c8b681c50a2a158445b806504d1017e0d19727262e218c0fc83930aa1014e038802b1a62008c8a9402b8046001469b402380e2008c3998d31000a39ba011c05f0046014c015809105921d7426082a080a70b2483c802b00e20244164911f1dd601b401c851301660714116856121f60614029834281230b24041c0052001008e02f8071016624e4038805f005613cc03680390a26020c05781c50ac2061401193ed01a6026a011c05f0056008c00282cf07a23fd2011c06d0072144c04180af038a15840c2807100be00ac164827909e602cc4ce8053059e363c0118091021102be038805f005602cc05780bf0346014cba94091850e15a404840bf800a0b3c1e88fe2815f001405782d31fcd02be02f802b00e201b401c928b01a613cc01880a9030a026e04d84e109d2105a04dc4f30d9e1b4497185d924cd020e02f80bf0056117c03680390a26001405986af059e49dc41f88870b86020c07d8d5a81070f447fb402b80e201b401c85130056020c057809b017d02be05989388137029c0908a490ac1020e0b3802b8592009c81d802720ba01c4036803100565564a0395df09320bb40b9402b80da00e428981210ac200ac013903309a253b202fc027208601b4018803901060b240388005016606146d88e1d00a60f447fd405381a6014c1b084c10ede) (q (ReplayFast.packedGroup 6 0x1cfc3f483731bee382c3128d67073a18941c3837d063e10f422d80551c0900a613c8029087a037a002d1f300d60b340024061801249fc06e80ea800b49fc0024013885e1192002c0050012004c2738270802713ec3de86b90da10016002801309c2565a01fc42f0189001600986b509d213840048271192e00fc0308005006f06740128112800b044c10b8c9703aa5034076849d00c6500c0e48179026600dc27d819d01420214413882d114e21a410482c5292610f4035857325aa048c00240618d6a0024a0680ed09f6325ca01819d00c2321c0bc811300d60224041403f801201dc47686b5192e500c0ce820902f207241008043049a056a009c00909f6004c138803f1b424d64258947f0b021b3c2cb800104bd00fe004940d01da500c64b84fb01420934367803f00c307540bc81c902260d7c099885d02221b0201fc9350ba2083413985968027139c004400d80323aa2004c009013647cc16680708013004c17e82b50f7a1ad415984fb014250cc0068009007e1a9c0308596807f004c17e82b50566003400483570d0a5042009c00d0115002600f8008801b001cb62802f001a001c06c9461146206cc9fa80130dae00fa017cfa7000d003600394610156503404a800723f647bca588c9700e24fd401784fb001a0274048807b1f4e01e2006c07f08be02dc11b80cb1f4e5c2c03a809726ae018c00640d9a3e6036403840df8e16317a03dc04300f5036616280b281ab13d4352946101aa06aca5891ef00de02ac03f80b708be48a498984ff2c8e01d206ac0d505ce026a06ad1fb00e10326a758006818f189494940bf9b4203f2001c0032e8d02f600193d28177000c68a40b980063f1a05bc0031f0502ce0018fa0815f000c76040ad8006342a055c0031ee902760018f7e8137000c7d4409780063ee204ac0031c6902460018f8a811f000c7e5408b80063f22004c003001101fe0018f8e80f7000c7db407980063eca03ac0031f8901c60018f9680df000c7d840698006344a030c0031a1d01760018d1a80a7000c68c404d8006340a024c00103ed001e001800680871f3c287861711b501060b58025029900f60fa8021034d00e691081a104d9006600c8039007a000c7d082171b52046476f804500923c8485c861b0006085ca9b8fa0807b000c01c8a05000e00f47e384c50a7e091c36b80e2807b000c01c8a05000e1b5c1018003140a001c3b682e929d63b0201cc0ed141e000c36b8e3501da146c01c92cb1d4a3aac3e780231d4e1c0c5ce40238006008a01cc61f01d900d638582088067146c513402b895a579200cc003003200ac00394eb008500ae01582c9006653acb284033863e0e6c10881d505c60182015c2c9281a54dc10a401980060064753802381da139c71a401981da0b8c16e8e2923f639aa001c07f0005001603884ee800700640018005033a5c148c740058046001410a8019004f5c147ac4023804e0064011802b23f60b44874402ba8aa009e013827105aa008a013c027005613d400c81ab26264292015c027004605e473e8324804f008c01594eb042e1c940ad81bd064a47bc0ea8253004e0104392815b019600641009367022601a4894818500a6011415482ff287e20fc0458817046609741a98a191fb100ae019802b296203b2015c0b303fa00cc65881a50a260064011800529620804139806f0baa075417f802b05a22a1c43e806b1082013c0888035093a044c4768305003a01ec03c81eb2d4900d601b87d326760722019c01900664174b82815a806700e401a803323f603b2019c04f0032008c02e823b107e210408891fb042e080401984f903aa117c01b82ab007a072405694e30886044a01ec08b0196061c9d7803c8067216c045805d009e06f443092d3039206140658033007a227411982ae806b006403590e91cd613d4a308ff506da51e200cc07f000a00d410a8019006a01340028d311e71013601a8003000a3d74011845f00ea01743529383009a008c352827908be00d403a80190a22177400280b3011e3ba477e9587107e211444388b50b86130c1b8851500be3cbc7af87cf0e06185c3da8812811f00d404a404d806a0014b628214806b0064a308019009a008c01a809702b500d600c803526e6075201ac023000600d40ce407580fe01d400c80ed2e5e085a03ac07528c2006203ac07f0032001404a8f212b8238a201ac5c908be0d3442382ff25910066047801900ea47ec01a85dd0046000c35f8091013602bc85587cf0e0647bc14a84c321124254320849d18da31c460d87e081375b1403a408f80ea0064a758075003200d48fd8e5b1cd606ac3cc403580ea006401a809b0066023a04dc075003207140118003013653ac75587cf0e06589c07b409b800653ac7544075800a01d403081d480eb008c00c8075009e0c9203ac023000606743528511006a01d40bc845f2c8e056c00c8097812e06941bc40978156006203fc2cb004501d60118315003100e616880228033025400c8023000600147ae80390e063d7a01cc0051c5200e401180031eba144403a82ff151501d600280031aba3d7201cc005121a211cac396c51df900660118003000a3d74352851125ca3bf47af81c50c2e1c0c3e780191e8a53dc11e866b0ae6241a00cc0050046000c7ae8f5f25ca3bf43e78703038a01a417f8018806b) (ReplayFast.packedGroup 6 0x11e0048208806f000c2d68a050b420c041e08009002a0c7c1da8527006e05843c589f3007e1bf43ee811a807b000c01e8222807f000c3a389f30cea2ae201bc00307060e3c0f18ad8805f000c0f180d68053000c52d8ad8804b00dc0014023800605e4010819c803b000c9e684d32c6200ba00ac003017e0094242824a802303fc0014009800600fc026851b00520064011828100a200442618047141e0dcc00a80570732468c00e844b00124b2a02bc2d719c500761cc91a30f1a112ca5496b9058100567068f5f073252a420340118986283c00180190f8e013428d802900460a04312801523460044a3e859b00120fd401d4015870a1de43bd801d1c19004601f8051024e000c011804d0a3600a48d182810732015c31c862500a200cc502800d00ba455c89e90ab1ebe065c0088d3f002a06e202ec03f00a200643e3805d0f6a0b5c797405d8006008c026851b00520a041cc86250526034c4e0858f07ea159401d40578006008c28d802900ab000c026851b0502014e043932a80a352fc001401195de004457240478006146c0f4893f0c3e2bdc06287ab061a49ea01fc003009a146c014801900460a0401f92371b42090c1fa84ab2a3624f49f295030b36549c0258003140a0034343918d232a464c3e78ae1165202045b6403f8006013428d80290032008c01f8043861a04ec2b2403f800600cc026851b0502130c01d83850e561cdc3bc9723021e2e4a01dc399234602c2019c373000500a6001807303c60302011c0030a360c240f380c48033139c001400980060c3419e40078146000e01980b30006001c00480b9003254340144019806602cc00480b900460064014c2e3015d006605b807f006602cc00480b9000e130c0018d3100de014c014803f003201d40f9808f012e06fc388849d1845008e003800300460e2c0574023804600ce0198069000e000c0269461015e34c403795c1001a0d6404b803b0a2a5b1403f80090aea02e405482e9290202f40388065016d00ce00480b9000601a4003804d28c202bc698806f2b8200341ac80970076047404586a500ea143c28a96c50986117c4189601110602dc2e1805f05d6026a004c007001202bc01980031a6201bcae0800d06b2575404b4033801200ca01fc0c90019000e0019705000d00a6a2a800680330af40034003800600fc01480ab00ea01bc00c8043019e001a021d343001a001c25593232d8a11f4057808f00fe02dc30b813324a1006604b803f00de02ac0018029000e010c02380b9141e001c00685e1015e130c28c8019237e0adcafa84d906c9011e95f80068087001c26180430172002417980af0c4a5c8403f4043800e130c0219323015d010e1ac801985c602ca001c03f000e01d4055806f0032014c05780030166010c0388047012e5c8403f862500ce0142023c0b300a602bc023805185c602e2023d5d5000d010e05982db015d000e02980af01560154001808f00a602bc00c808b00860d6404b4043800e13cc063929300fe1844099819312c6010c41b80b710d2084c21c83d1013500fe03a8029000e014401f80ab019a011a02ac2d70171011e03f85670ad601a44f980070a32156c2789557001a216405b80a5008d00fe01f80af00a70024003808b01aa02e201fc00700a628fc01f4053800e13c425b956b00ae01c4172809b05d202e405a8022805300a40034051800e13c425b84771bca293402b80af0cae00fe03882e90171002e0058824803300640454033815e008e16480b2801b008c753800d01e100be833833e803b115c160400d801a03b427a91bf098603b200dc01b005e006c05c82d70036001c2ab80ae80371fac00d95b70c46077c01981690831006e00e805100361fac10b82c90429006e00d8525014613e4036803e80a301440ea82150fd600141cd405185921fac10b401d8fd6085c00d819d136e03b4028801d051e01aa028c62124c2174c0ef860905f6114c02a831309d25a043f5805d0aaa1b3a01ac54b0411007600d81df0c4218242c38585006a061400e8051071a014c2cf85a10745014e0c281df0c4208a2028c7eb006500760ef86212d021fac02a89b70a4a0aec00e815d077224c201ac1df0c4218242c392610ba65a043f589b700aa14940fe85dd006a014415d91ed0039014660b8c3b178231040288c3f097230c4029823501de239461b892507f64d8c3e2878b1879014e3fa87fd187a30e43ad836880a31fbca2183e68067006c0ef85251702096a00ec1d30731006e02a86210036014c01987db03be5a0400d93a505f60072019c1df2d02006c9d2926108a6174c2e88033003b014400e401ba722006c00f805c8037006c26b80338c4614f200dd3a5001e006c0ef930b00c601e431180330a160134330815d045208bcb3f844d146501e617c939100b9018e31082f92722077c29286070b225b1c02ec39b03a90156026820c80a301cc007801b03be1884b40852502ba0154106805080ab18843ef81e108a6167c10d401d803a003c5628aa11fd20b82029c51b1a7500fe3f181ef007d0136b8280298052130c02696c505e237f41be831f070e116c6b382071c15013601485190e7e0e1c03e8da504f202b418684c3237e1f949624029941e0e1c39f87e906fa189403180bb00a6013402e87cf005202b403e831f087a116c02a4063870e))) (q (q (ReplayFast.packedGroup 5 0xb5c8ca40278006146c2198333011a083a00ec0030a360c3400e80288047000c28d9597072e0e4439b872b09865c8c0878054802f000c9ac9705004a00560019705002a0c7c1da8564801f000c00794bf002e003c01184f31eb5008e001970d001d005e00796c5001e008c00b8026805b000c24983f4805300a400140118006146c00480108047000c007851b001217740118077127a09b409483f48047005c0118f4480530c3437e40238006003c507861106e6005c28484610046172418f82971dfa338c7af81bf0d522bcc3e785651eb9008e00b80091dd10076001851b001224742a0401780a2003a008c541067a031403987ba801f008c18f83b5042a003c008827300064f3426982812c621c9c1c18451003900460118326801f000c0088009001e1484140831f076a01dc07340118006005418f83b5002213b401240118006003c00a831f076a002400b80290021005e00b800f006a242401691ef03a900b60018037005e03d4502800d08be00e444d8879093a050c354802d2da209c4129813c8073117cb2940378006081402c40358006003c00a831f076a0024014402d85ce049200bc003001e005418f83b50012088c00b80e90053149c7ef9025018600a403996310731005e00380030012540c016804f002d00b6168809e801f00b40078024805f000c0048040805b000c18f83b5020500a61c193248047001410a400fa6b2000a004c0030012003c01182730291008e0018009001e265c13e8214801f000c00781e91fbe000c0079359005d003e004800f005a008c01480d10411008e004802d001e008a016c31f076a010c001400f80060c7c1da810300060024030800f0c4e0c7c1da8015005e148403b9457096251fc2c4802d127a0a0457a8ac90cee012c1dd83bd05be306c2e0803901c900be00480248047008c108400f8012003c1004029800600240fb831f076a03a401e9457096251fc2c480010cfa195c0148052801f000c00480150c4e0c7c1da800f2b12515c258947f0b1219f401487e707321e3401a402980060c7c1da837f061219b2007c0090412002400a800f0a92189c18f83b501a200a42a5846311ea0d149ed879f007e0e3c3b285ba8053000c0048015063e0ed43c58037129600a43f087e5007e079c3a080da8053252c3c68009002a17640179239004a000c3d3831f076a149c55c87dd0cf600a201bc0090c8d003e0018009001e0c3401280030012189c007830d2a4e12c4a3f85a10069003e0018009140a011c00785a1006e16d4a3f8024801f000c2a4862708c6152c0ac93db11ea1e7c7b7838f06fe007c3e0800f02c21f1c3b2876701c1) (ReplayFast.packedGroup 4 0x4049400f801e02d413e4011801600bc004800f044e0aacaef827c80170b3c007400980060044005800903ea00549ac80f48013000c00580110bba005c110801f01ea0024000817e802f003c35f800b00220a12005c011002e007c005819c802f00bc00882108017007400580098006002424982f48017000c008800f014e0084502800d0062002400b80230446002c0b640238022005c0248011004600240ad40238006003c502800d0062002e357800a803b004436b80248023000c1b980108017062400540118022006401790a68023000c00c80232e0a0024016851b140a003400780310052009c9148a0f09b218442cc85b30152007441888b3002200bc8c6803522ee12748ae403580062814006800907fa143c8af9297208d00be16b800e8023000c502800d001e00c428d9229015220dc43488350222283cb8284d9003a4b2c418861109860a04004802d063e0ed4053896516ce2db45b08aef15b600440da813906120f6401d8073018206ec10787fb082611048c888970bd617c44888883048a1a9412440118006146c0078a0500220032013c0190052009a008d1eb0022016c9fb4029801e002416b85e4804f000c004802d2e0a006428d8281098648a426c801d0746283c9658611140a00340078031015220dc4348027076e)) (q (ReplayFast.packedGroup 3 0x4400a9597005a1f1ca2f849d0025002e004800b0032007a005c2d70045001e00e80070026007c00a80210036005cb9094550011001e0098007002a007c00497212d8a005a003c015093a007c27a85dd0022130c6e18027000e53ec0054015802a00cc00f4005800a0854164801e800700940ee4001800200ac001402d80020262014c00104fd009e000911e804b000c000839a8047000488d40218002446200fc001042d00760009000802f000483c4015800243fa009c0012211004628d8002801f01dc001400b80024472004c0011e41001e0038003084a004c062400180125b1400180090036002c00881ed001e) (ReplayFast.packedGroup 2 0x180190001000e00280018012000400380032afe00a2003c2cb003d000600491b3000e000416580092366001c00091fb1e0d002600482d70592008a004cf5b05960022003c04500190006003800f003e54740004007803e002c00384f5195e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41409 : (runProg 6 (evenMask 217) (s41409,get4 s41409 0) p41409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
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
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  intro h8 h21 h22 h38 h46 h52 h72 h85 h108 h110 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s41409 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3276,(R (R Z7232 u46 46) u110 110),(R u1 Z3 1)⟩,⟨Z780,Z4310,Z780,Z780⟩,⟨Z1542,(R Z5179 u120 120),Z1542,Z1542⟩,⟨Z2420,(R (R Z6664 u46 46) u110 110),Z2420,Z2420⟩⟩,⟨⟨Z161,Z3572,(R (R Z7438 u46 46) u110 110),Z161⟩,⟨(R u91 Z979 91),Z4620,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1765,(R Z5871 u120 120),Z1765,Z1765⟩,⟨Z2646,Z6827,Z2646,Z2646⟩⟩,⟨⟨Z501,Z3811,Z7647,Z501⟩,⟨Z1167,(R (R Z4767 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u37 Z1959 37),Z6106,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2858,Z6943,Z2858,Z2858⟩⟩,⟨⟨Z669,(R (R Z4038 u8 8) u72 72),(R (R Z7806 u46 46) u110 110),Z669⟩,⟨(R u91 Z1380 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2198 108),Z6366,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3052,Z7059,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3331,(R (R (R Z7282 u46 46) u110 110) u128 128),(R u65 Z28 65)⟩,⟨Z816,Z4450,Z816,Z816⟩,⟨(R u91 Z1584 91),Z5270,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2468 108),Z6719,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3637,Z7466,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1021,Z4670,Z1021,Z1021⟩,⟨Z1831,Z6000,Z1831,Z1831⟩,⟨(R (R u116 Z2699 116) u120 120),Z6860,(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3858,Z7679,(R u91 Z546 91)⟩,⟨(R u22 Z1202 22),(R (R Z4789 u8 8) u72 72),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u101 Z1997 101),Z6180,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2920 57),(R (R Z6976 u46 46) u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z702,Z4098,Z702,Z702⟩,⟨(R u27 Z1397 27),Z5041,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2259 108),Z6460,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3136 121),(R (R Z7112 u46 46) u110 110),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3385,(R (R Z7347 u46 46) u110 110),(R u1 Z44 1)⟩,⟨(R u65 Z866 65),Z4514,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1628,(R Z5414 u120 120),Z1628,Z1628⟩,⟨Z2560,(R (R Z6758 u46 46) u110 110),Z2560,Z2560⟩⟩,⟨⟨(R Z348 u72 72),Z3694,(R (R Z7516 u46 46) u110 110),(R Z348 u72 72)⟩,⟨(R u21 Z1053 21),(R Z4714 u120 120),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u116 Z1860 116),Z6048,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2764,(R (R Z6895 u46 46) u110 110),Z2764,Z2764⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z3974 u8 8) u72 72),(R (R Z7735 u46 46) u110 110),(R Z591 u44 44)⟩,⟨Z1254,(R (R Z4835 u8 8) u72 72),Z1254,Z1254⟩,⟨(R (R Z2063 u72 72) u120 120),(R (R Z6269 u46 46) u110 110),(R (R Z2063 u72 72) u120 120),(R (R Z2063 u72 72) u120 120)⟩,⟨(R u121 Z2942 121),(R Z7000 u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z729,Z4154,Z729,Z729⟩,⟨(R u91 Z1430 91),(R Z5084 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2275 108),Z6534,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7146 u46 46) u110 110),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3462,(R (R Z7386 u46 46) u110 110),(R u1 Z91 1)⟩,⟨(R Z932 u86 86),Z4562,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5750,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2584,Z6794,Z2584,Z2584⟩⟩,⟨⟨Z460,Z3757,Z7541,Z460⟩,⟨(R u22 Z1110 22),(R (R Z4750 u8 8) u72 72),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u101 Z1896 101),(R (R Z6079 u46 46) u110 110),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2815,Z6918,Z2815,Z2815⟩⟩,⟨⟨Z612,(R (R Z4008 u8 8) u72 72),(R (R Z7770 u46 46) u110 110),Z612⟩,⟨Z1350,(R (R Z4860 u8 8) u72 72),Z1350,Z1350⟩,⟨(R (R Z2138 u44 44) u46 46),Z6314,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u121 Z2976 121),Z7028,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z760,Z4214,Z760,Z760⟩,⟨Z1506,Z5136,Z1506,Z1506⟩,⟨Z2385,Z6594,Z2385,Z2385⟩,⟨(R Z3258 u128 128),Z7186,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3280,(R (R Z7251 u46 46) u110 110),(R u1 Z11 1)⟩,⟨Z790,Z4404,Z790,Z790⟩,⟨(R Z1550 u86 86),Z5185,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2431,(R (R (R Z6669 u46 46) u110 110) u128 128),Z2431,Z2431⟩⟩,⟨⟨Z165,Z3579,(R (R Z7447 u46 46) u110 110),Z165⟩,⟨Z989,(R Z4636 u120 120),Z989,Z989⟩,⟨Z1788,Z5956,Z1788,Z1788⟩,⟨(R u116 Z2681 116),Z6840,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z508,Z3823,(R (R Z7654 u46 46) u110 110),Z508⟩,⟨Z1182,(R (R Z4772 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u37 Z1969 37),Z6128,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2867,Z6949,Z2867,Z2867⟩⟩,⟨⟨Z673,(R (R Z4046 u8 8) u72 72),(R Z7811 u128 128),Z673⟩,⟨(R u91 Z1384 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2205 108),(R (R Z6377 u46 46) u110 110),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7071,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3352,(R Z7291 u128 128),(R u65 Z32 65)⟩,⟨(R Z825 u72 72),Z4460,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1591 91),Z5300,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2488,(R (R Z6725 u46 46) u110 110),Z2488,Z2488⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3644,(R (R Z7477 u46 46) u110 110),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1027,Z4682,Z1027,Z1027⟩,⟨Z1848,(R (R Z6008 u46 46) u110 110),Z1848,Z1848⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6872 u46 46) u110 110),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u91 Z557 91),Z3862,(R Z7686 u128 128),(R u91 Z557 91)⟩,⟨Z1210,(R (R Z4798 u8 8) u72 72),Z1210,Z1210⟩,⟨Z2011,(R (R Z6209 u46 46) u110 110),Z2011,Z2011⟩,⟨(R u57 Z2929 57),(R Z6981 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z709,Z4116,Z709,Z709⟩,⟨(R u27 Z1401 27),Z5062,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2263 108),(R (R Z6472 u46 46) u110 110),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3143 121),(R (R Z7122 u46 46) u110 110),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3401,Z7360,(R u65 Z64 65)⟩,⟨Z887,Z4526,Z887,Z887⟩,⟨Z1640,Z5550,Z1640,Z1640⟩,⟨(R u116 Z2568 116),(R (R Z6773 u46 46) u110 110),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z406,Z3713,Z7523,Z406⟩,⟨(R u22 (R u21 Z1098 21) 22),Z4722,(R u22 (R u21 Z1098 21) 22),(R u22 (R u21 Z1098 21) 22)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6056,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R Z2774 u38 38),(R Z6900 u128 128),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u108 Z598 108),(R (R Z3980 u8 8) u72 72),(R Z7740 u128 128),(R u108 Z598 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4841 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2074 57),Z6276,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2946,Z7006,Z2946,Z2946⟩⟩,⟨⟨Z740,Z4164,Z740,Z740⟩,⟨Z1470,Z5106,Z1470,Z1470⟩,⟨(R u37 Z2291 37),Z6550,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3209 u110 110),(R (R Z7161 u46 46) u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3472,Z7401,(R u1 Z101 1)⟩,⟨Z936,Z4584,Z936,Z936⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5770 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2592,Z6798,Z2592,Z2592⟩⟩,⟨⟨Z471,Z3763,(R (R Z7552 u46 46) u110 110),Z471⟩,⟨(R u22 Z1114 22),(R (R Z4755 u8 8) u72 72),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u101 Z1901 101),Z6084,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2829,(R (R Z6926 u46 46) u110 110),Z2829,Z2829⟩⟩,⟨⟨Z625,(R (R Z4014 u8 8) u72 72),(R Z7775 u128 128),Z625⟩,⟨Z1354,(R (R Z4865 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u108 Z2147 108),(R (R Z6328 u46 46) u110 110),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2980 121),(R Z7035 u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z765,Z4242,Z765,Z765⟩,⟨(R u22 Z1511 22),(R Z5161 u120 120),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2392,(R (R Z6608 u46 46) u110 110),Z2392,Z2392⟩,⟨Z3263,Z7192,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3284,(R (R Z7259 u46 46) u110 110),(R u65 Z20 65)⟩,⟨(R Z802 u8 8),Z4420,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1559 27),Z5190,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2435,Z6682,Z2435,Z2435⟩⟩,⟨⟨Z182,Z3613,(R Z7452 u128 128),Z182⟩,⟨Z1003,Z4648,Z1003,Z1003⟩,⟨Z1813,Z5970,Z1813,Z1813⟩,⟨(R u116 Z2688 116),Z6848,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z512,Z3829,(R (R Z7661 u46 46) u110 110),Z512⟩,⟨Z1194,(R (R Z4778 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u37 Z1973 37),(R (R Z6147 u46 46) u110 110),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2874,Z6954,Z2874,Z2874⟩⟩,⟨⟨Z679,Z4058,(R (R (R Z7836 u46 46) u110 110) u128 128),Z679⟩,⟨(R u91 Z1389 91),(R (R Z4891 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2251 108),Z6382,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z3106 57),Z7079,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3372,Z7299,(R u1 Z36 1)⟩,⟨(R Z829 u72 72),Z4470,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1598 91),(R Z5348 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2519 121),Z6731,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z3663,(R Z7487 u128 128),(R (R Z297 u72 72) u86 86)⟩,⟨(R u116 Z1031 116),(R Z4694 u120 120),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6026 u128 128),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6881,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z570,Z3870,(R (R Z7699 u46 46) u110 110),Z570⟩,⟨Z1219,(R (R Z4816 u8 8) u72 72),Z1219,Z1219⟩,⟨(R (R Z2034 u8 8) u38 38),Z6214,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2933 121),Z6989,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z719 u110 110),Z4124,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u91 Z1421 91),(R Z5069 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2267 108),(R (R Z6509 u46 46) u110 110),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3158,(R (R Z7131 u46 46) u110 110),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3417,Z7368,(R u65 Z68 65)⟩,⟨(R u22 Z896 22),(R Z4538 u120 120),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1649,(R Z5649 u120 120),Z1649,Z1649⟩,⟨Z2574,Z6781,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z434 65),Z3721,Z7529,(R u65 Z434 65)⟩,⟨(R u22 (R u21 Z1102 21) 22),Z4732,(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6066,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2803 u86 86) u120 120),Z6907,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z3988 u8 8) u72 72),(R (R Z7754 u46 46) u110 110),(R u108 Z604 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4846 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2096 121),Z6294,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2950 57),Z7011,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z751,Z4178,Z751,Z751⟩,⟨(R Z1494 u85 85),Z5112,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2313 101),Z6572,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3225,(R Z7166 u128 128),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3512,Z7409,(R u65 Z118 65)⟩,⟨(R u27 Z953 27),Z4598,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R Z1734 u38 38),(R Z5785 u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2616 u52 52),Z6804,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z480,Z3780,Z7558,Z480⟩,⟨(R u21 Z1152 21),(R (R Z4759 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1932 101),Z6094,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2847,Z6932,Z2847,Z2847⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4022 u8 8) u72 72),(R (R (R Z7786 u46 46) u110 110) u128 128),(R Z642 u5 5)⟩,⟨Z1358,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1358,Z1358⟩,⟨(R Z2168 u110 110),Z6340,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7039,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z771,Z4270,Z771,Z771⟩,⟨Z1527,(R Z5168 u120 120),Z1527,Z1527⟩,⟨Z2399,Z6624,Z2399,Z2399⟩,⟨Z3268,Z7205,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3321,Z7269,(R u65 Z24 65)⟩,⟨Z807,Z4434,Z807,Z807⟩,⟨(R u27 Z1566 27),Z5230,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2455,(R Z6712 u128 128),Z2455,Z2455⟩⟩,⟨⟨(R Z190 u72 72),Z3620,(R Z7460 u128 128),(R Z190 u72 72)⟩,⟨(R Z1014 u52 52),Z4662,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1818,Z5990,Z1818,Z1818⟩,⟨(R (R u116 Z2695 116) u120 120),Z6854,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R u27 Z528 27),Z3839,(R (R Z7673 u46 46) u110 110),(R u27 Z528 27)⟩,⟨(R Z1198 u85 85),(R (R Z4783 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1987 101),Z6162,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2884 u52 52),Z6971,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z688,Z4082,Z7846,Z688⟩,⟨(R u91 Z1393 91),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2255 108),Z6394,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3123 57),Z7090,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3378,Z7335,(R u1 Z40 1)⟩,⟨(R u1 Z840 1),(R Z4500 u120 120),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1622,(R Z5369 u120 120),Z1622,Z1622⟩,⟨Z2541,Z6748,Z2541,Z2541⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3689,(R (R Z7506 u46 46) u110 110),(R (R Z323 u5 5) u8 8)⟩,⟨(R u116 Z1035 116),Z4706,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1856 116),Z6036,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u101 Z2734 101),Z6889,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z582,Z3876,(R (R Z7720 u46 46) u110 110),Z582⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R Z4827 u8 8) u72 72),(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨(R Z2059 u72 72),Z6234,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z2938 121),(R (R Z6995 u46 46) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z723 u110 110),Z4140,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u91 Z1425 91),Z5074,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2271 108),Z6521,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3181 u46 46),(R (R Z7139 u46 46) u110 110),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩⟩,⟨⟨⟨Z87,Z3441,Z7375,Z87⟩,⟨Z924,Z4548,Z924,Z924⟩,⟨(R Z1656 u128 128),Z5736,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u116 Z2580 116),Z6785,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3750,Z7534,(R u65 Z447 65)⟩,⟨(R u22 Z1106 22),(R (R Z4739 u8 8) u72 72),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u101 Z1892 101),Z6071,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2807,Z6914,Z2807,Z2807⟩⟩,⟨⟨Z608,(R (R Z4000 u8 8) u72 72),Z7761,Z608⟩,⟨Z1330,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1330,Z1330⟩,⟨Z2112,Z6306,Z2112,Z2112⟩,⟨(R u57 Z2956 57),(R (R Z7022 u46 46) u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z755,Z4190,Z755,Z755⟩,⟨Z1500,Z5129,Z1500,Z1500⟩,⟨(R u101 Z2322 101),(R (R Z6580 u46 46) u110 110),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3234,Z7178,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3524,(R (R Z7428 u46 46) u110 110),(R u65 Z129 65)⟩,⟨(R u91 Z970 91),Z4610,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1760,Z5850,Z1760,Z1760⟩,⟨(R u116 Z2626 116),Z6821,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z488,Z3787,(R Z7565 u128 128),Z488⟩,⟨Z1158,(R (R Z4763 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u101 Z1938 101),(R Z6098 u128 128),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2854 u120 120),Z6937,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z656,(R (R Z4030 u8 8) u72 72),(R Z7795 u128 128),Z656⟩,⟨(R u27 Z1375 27),(R (R Z4877 u8 8) u72 72),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R Z2191 u44 44),Z6357,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7051,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z775,(R Z4298 u120 120),Z775,Z775⟩,⟨Z1533,(R Z5174 u120 120),Z1533,Z1533⟩,⟨Z2406,(R (R Z6656 u46 46) u110 110),Z2406,Z2406⟩,⟨Z3272,Z7212,Z3272,Z3272⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3277,Z7233,(R u1 Z5 1)⟩,⟨Z781,Z4312,Z781,Z781⟩,⟨Z1545,Z5180,Z1545,Z1545⟩,⟨Z2427,(R (R Z6665 u46 46) u110 110),Z2427,Z2427⟩⟩,⟨⟨(R Z162 u8 8),Z3575,Z7441,(R Z162 u8 8)⟩,⟨(R u91 Z980 91),Z4622,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1773,Z5872,Z1773,Z1773⟩,⟨(R u116 Z2675 116),(R (R Z6833 u46 46) u110 110),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z504,Z3816,Z7649,Z504⟩,⟨Z1168,(R (R Z4768 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u37 Z1960 37),Z6110,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2861,Z6944,Z2861,Z2861⟩⟩,⟨⟨Z670,(R (R Z4040 u8 8) u72 72),(R (R (R Z7807 u46 46) u110 110) u128 128),Z670⟩,⟨(R u91 Z1381 91),(R (R Z4883 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2200 108),Z6368,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7062 u46 46) u110 110),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3337,Z7284,(R u65 Z29 65)⟩,⟨Z819,(R Z4454 u120 120),Z819,Z819⟩,⟨(R u91 Z1585 91),(R Z5273 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2470,Z6721,Z2470,Z2470⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3639,(R Z7467 u128 128),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u116 Z1022 116),Z4672,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1845,(R (R Z6005 u46 46) u110 110),Z1845,Z1845⟩,⟨Z2700,(R Z6862 u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z550 91),Z3859,Z7680,(R u91 Z550 91)⟩,⟨(R u22 Z1205 22),(R (R Z4791 u8 8) u72 72),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u101 Z1998 101),Z6188,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2924 57),Z6977,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z703,Z4102,Z703,Z703⟩,⟨(R u27 Z1398 27),(R Z5053 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2260 108),(R (R Z6469 u46 46) u110 110),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3137 121),Z7113,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3386,(R (R Z7356 u46 46) u110 110),(R u1 Z45 1)⟩,⟨(R Z878 u85 85),Z4518,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1632,(R Z5538 u120 120),Z1632,Z1632⟩,⟨Z2561,Z6759,Z2561,Z2561⟩⟩,⟨⟨(R Z349 u72 72),Z3696,Z7519,(R Z349 u72 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z4716 u120 120),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6053,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u22 Z2766 22),Z6896,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨Z592,(R (R Z3975 u8 8) u72 72),Z7736,Z592⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4837 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2064,(R (R Z6270 u46 46) u110 110),Z2064,Z2064⟩,⟨(R u121 Z2943 121),Z7001,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z732,Z4156,Z732,Z732⟩,⟨Z1446,Z5086,Z1446,Z1446⟩,⟨Z2276,Z6538,Z2276,Z2276⟩,⟨(R Z3206 u128 128),Z7150,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3463,(R (R (R Z7387 u46 46) u110 110) u128 128),(R u1 Z92 1)⟩,⟨Z933,(R Z4574 u120 120),Z933,Z933⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5751,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2585,Z6795,Z2585,Z2585⟩⟩,⟨⟨Z463,Z3758,Z7543,Z463⟩,⟨(R u22 Z1111 22),(R (R Z4751 u8 8) u72 72),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u101 Z1897 101),(R (R Z6080 u46 46) u110 110),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2819,Z6920,Z2819,Z2819⟩⟩,⟨⟨Z618,(R (R Z4010 u8 8) u72 72),Z7771,Z618⟩,⟨Z1351,(R (R Z4861 u8 8) u72 72),Z1351,Z1351⟩,⟨(R (R Z2140 u44 44) u46 46),Z6318,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u121 Z2977 121),Z7029,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z761,Z4222,Z761,Z761⟩,⟨Z1507,Z5137,Z1507,Z1507⟩,⟨Z2386,Z6596,Z2386,Z2386⟩,⟨(R Z3259 u128 128),Z7188,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3281,Z7252,(R u1 Z16 1)⟩,⟨(R Z798 u8 8),(R Z4406 u120 120),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1552 u86 86),(R Z5187 u120 120),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2432,(R (R (R Z6670 u46 46) u110 110) u128 128),Z2432,Z2432⟩⟩,⟨⟨(R Z166 u8 8),Z3589,Z7448,(R Z166 u8 8)⟩,⟨Z992,Z4638,Z992,Z992⟩,⟨Z1791,Z5958,Z1791,Z1791⟩,⟨(R u116 Z2682 116),(R (R Z6842 u46 46) u110 110),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z509,Z3824,Z7655,Z509⟩,⟨Z1183,(R (R Z4774 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u37 Z1970 37),Z6130,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2868,Z6950,Z2868,Z2868⟩⟩,⟨⟨Z674,(R (R Z4048 u8 8) u72 72),Z7815,Z674⟩,⟨(R u91 Z1385 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2214,(R (R Z6378 u46 46) u110 110),Z2214,Z2214⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7072,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3353,(R Z7292 u128 128),(R u65 Z33 65)⟩,⟨Z826,Z4464,Z826,Z826⟩,⟨(R u91 Z1592 91),Z5301,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2490 57),Z6726,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3645,(R (R (R Z7478 u46 46) u110 110) u128 128),(R (R Z294 u72 72) u86 86)⟩,⟨(R u116 Z1028 116),Z4688,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u108 Z1849 108),Z6010,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u37 Z2712 37),(R (R (R Z6873 u46 46) u110 110) u128 128),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z560,Z3863,(R (R Z7691 u46 46) u110 110),Z560⟩,⟨(R u22 Z1212 22),(R (R Z4813 u8 8) u72 72),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2028,(R (R Z6210 u46 46) u110 110),Z2028,Z2028⟩,⟨(R u121 Z2930 121),Z6982,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z711,Z4118,Z711,Z711⟩,⟨(R u27 Z1402 27),Z5065,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2264 108),Z6486,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3144 121),Z7125,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3412,Z7362,(R u65 Z65 65)⟩,⟨(R u22 Z888 22),Z4528,(R u22 Z888 22),(R u22 Z888 22)⟩,⟨Z1643,(R Z5583 u120 120),Z1643,Z1643⟩,⟨(R u116 Z2570 116),Z6774,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3716,(R (R Z7525 u46 46) u110 110),(R u1 Z411 1)⟩,⟨(R u22 (R u21 Z1099 21) 22),Z4724,(R u22 (R u21 Z1099 21) 22),(R u22 (R u21 Z1099 21) 22)⟩,⟨(R u37 Z1879 37),Z6060,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2800 u120 120),Z6902,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z3982 u8 8) u72 72),(R (R Z7742 u46 46) u110 110),(R u108 Z600 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4842 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u57 Z2076 57),Z6282,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2947 57),Z7007,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z742,Z4166,Z742,Z742⟩,⟨Z1476,Z5107,Z1476,Z1476⟩,⟨(R u37 Z2294 37),Z6560,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R (R Z7162 u46 46) u110 110) u128 128),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3475,Z7403,(R u65 Z115 65)⟩,⟨(R u27 Z941 27),Z4586,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1712,Z5773,Z1712,Z1712⟩,⟨Z2594,(R (R Z6800 u46 46) u110 110),Z2594,Z2594⟩⟩,⟨⟨Z472,Z3775,(R (R Z7554 u46 46) u110 110),Z472⟩,⟨(R u22 Z1115 22),(R (R Z4756 u8 8) u72 72),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u101 Z1902 101),Z6090,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2830,Z6927,Z2830,Z2830⟩⟩,⟨⟨Z634,(R (R Z4016 u8 8) u72 72),(R (R Z7782 u46 46) u110 110),Z634⟩,⟨Z1355,(R (R Z4866 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u108 Z2157 108),Z6337,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2981 121),(R Z7036 u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z766,Z4250,Z766,Z766⟩,⟨(R u22 Z1515 22),Z5162,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2394,Z6610,Z2394,Z2394⟩,⟨Z3265,(R (R Z7196 u46 46) u110 110),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3288,Z7263,(R u65 Z21 65)⟩,⟨(R Z803 u8 8),Z4426,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1560 27),Z5191,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2443,(R Z6688 u128 128),Z2443,Z2443⟩⟩,⟨⟨Z187,Z3614,Z7453,Z187⟩,⟨Z1006,Z4650,Z1006,Z1006⟩,⟨Z1814,Z5974,Z1814,Z1814⟩,⟨(R u116 Z2689 116),(R (R Z6850 u46 46) u110 110),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u27 Z515 27),Z3830,Z7662,(R u27 Z515 27)⟩,⟨(R Z1195 u85 85),(R (R (R Z4780 u8 8) u72 72) u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1974 37),(R (R Z6148 u46 46) u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2875,Z6956,Z2875,Z2875⟩⟩,⟨⟨Z682,Z4070,(R (R Z7840 u46 46) u110 110),Z682⟩,⟨(R u91 Z1390 91),(R (R Z4892 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2252 108),Z6389,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3112 57),Z7084,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3373,(R (R Z7301 u46 46) u110 110),(R u1 Z37 1)⟩,⟨Z830,Z4482,Z830,Z830⟩,⟨Z1606,Z5355,Z1606,Z1606⟩,⟨(R u121 Z2523 121),Z6737,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z300,Z3666,(R Z7488 u128 128),Z300⟩,⟨Z1032,(R Z4696 u120 120),Z1032,Z1032⟩,⟨(R u108 Z1853 108),(R Z6028 u128 128),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6882 u128 128),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z576,Z3873,Z7703,Z576⟩,⟨Z1232,(R (R Z4819 u8 8) u72 72),Z1232,Z1232⟩,⟨(R (R Z2035 u8 8) u38 38),Z6216,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2934 121),Z6990,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z720 u110 110),Z4126,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u91 Z1422 91),Z5070,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2268 108),(R (R Z6510 u46 46) u110 110),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3167,Z7132,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3432,(R (R Z7371 u46 46) u110 110),(R u65 Z69 65)⟩,⟨Z898,(R Z4540 u120 120),Z898,Z898⟩,⟨Z1653,Z5710,Z1653,Z1653⟩,⟨Z2577,Z6782,Z2577,Z2577⟩⟩,⟨⟨(R u65 Z437 65),Z3722,(R Z7530 u128 128),(R u65 Z437 65)⟩,⟨(R u22 (R u21 Z1103 21) 22),(R (R Z4733 u8 8) u72 72),(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,⟨(R u101 Z1889 101),Z6068,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2804 u86 86),Z6908,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z605,(R (R Z3994 u8 8) u72 72),(R (R Z7756 u46 46) u110 110),Z605⟩,⟨Z1307,(R (R Z4847 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u121 Z2100 121),Z6295,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2952 57),Z7013,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z752,Z4180,Z752,Z752⟩,⟨(R Z1495 u85 85),Z5113,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2316 101),(R (R Z6577 u46 46) u110 110),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3226,Z7170,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3514,(R Z7410 u128 128),(R u65 Z125 65)⟩,⟨(R u27 Z954 27),Z4602,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1735 u38 38),(R Z5847 u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2618 u52 52),(R Z6805 u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z481,Z3782,Z7559,Z481⟩,⟨Z1154,(R (R Z4760 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u101 Z1934 101),Z6095,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2850,Z6934,Z2850,Z2850⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4024 u8 8) u72 72),Z7788,(R Z643 u5 5)⟩,⟨(R u27 Z1362 27),(R (R Z4874 u8 8) u72 72),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2170,Z6342,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7043,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z772,Z4274,Z772,Z772⟩,⟨Z1529,Z5169,Z1529,Z1529⟩,⟨Z2401,(R Z6626 u128 128),Z2401,Z2401⟩,⟨Z3269,Z7207,Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,(R (R Z7278 u46 46) u110 110),(R u65 Z25 65)⟩,⟨Z809,Z4436,Z809,Z809⟩,⟨(R u27 Z1570 27),(R Z5231 u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2458 u44 44) u46 46),Z6714,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩⟩,⟨⟨Z191,Z3632,(R (R Z7462 u46 46) u110 110),Z191⟩,⟨Z1016,Z4664,Z1016,Z1016⟩,⟨Z1819,Z5994,Z1819,Z1819⟩,⟨(R (R u116 Z2696 116) u120 120),(R Z6855 u128 128),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3840,(R (R Z7675 u46 46) u110 110),(R u27 Z531 27)⟩,⟨Z1199,(R (R Z4785 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u101 Z1988 101),(R Z6166 u128 128),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2885 u52 52),Z6972,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z698,Z4086,(R Z7847 u128 128),Z698⟩,⟨Z1394,(R (R (R Z4899 u8 8) u72 72) u120 120),Z1394,Z1394⟩,⟨(R u108 Z2256 108),(R Z6398 u128 128),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3124 57),Z7092,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3380,(R (R Z7337 u46 46) u110 110),(R u1 Z41 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4502,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1625,(R Z5399 u120 120),Z1625,Z1625⟩,⟨Z2547,Z6749,Z2547,Z2547⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3690,Z7507,(R (R Z324 u5 5) u8 8)⟩,⟨Z1036,Z4708,Z1036,Z1036⟩,⟨Z1857,Z6042,Z1857,Z1857⟩,⟨(R u101 Z2738 101),Z6891,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z588 u44 44),Z3880,(R (R Z7721 u46 46) u110 110),(R Z588 u44 44)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R Z4828 u8 8) u72 72),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨(R (R Z2060 u72 72) u120 120),Z6238,(R (R Z2060 u72 72) u120 120),(R (R Z2060 u72 72) u120 120)⟩,⟨(R u121 Z2939 121),Z6996,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z724,Z4142,Z724,Z724⟩,⟨(R u91 Z1426 91),Z5076,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2272 108),Z6522,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3183 u46 46),Z7140,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨Z88,Z3443,(R Z7376 u128 128),Z88⟩,⟨Z929,Z4550,Z929,Z929⟩,⟨(R Z1657 u128 128),(R Z5747 u120 120),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2581 116),(R (R Z6787 u46 46) u110 110),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3752,Z7537,(R u65 Z450 65)⟩,⟨(R u22 Z1107 22),(R (R Z4741 u8 8) u72 72),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u101 Z1893 101),Z6072,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2808,Z6915,Z2808,Z2808⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4002 u8 8) u72 72),(R Z7762 u128 128),(R u108 Z609 108)⟩,⟨Z1344,(R (R Z4856 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2117,Z6307,Z2117,Z2117⟩,⟨(R u121 Z2973 121),(R (R Z7024 u46 46) u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z757,Z4202,Z757,Z757⟩,⟨Z1501,Z5131,Z1501,Z1501⟩,⟨(R Z2325 u110 110),Z6582,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3251,Z7180,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3563,Z7429,(R u65 Z130 65)⟩,⟨(R u91 Z971 91),Z4612,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1761,(R Z5859 u120 120),Z1761,Z1761⟩,⟨(R u116 Z2627 116),(R (R Z6823 u46 46) u110 110),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z492,Z3789,(R (R Z7637 u46 46) u110 110),Z492⟩,⟨(R u21 Z1160 21),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1941 101),(R Z6099 u128 128),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2855 u120 120),Z6938,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z665,(R (R Z4032 u8 8) u72 72),(R Z7796 u128 128),Z665⟩,⟨(R u27 Z1377 27),(R (R (R Z4879 u8 8) u72 72) u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2193 u44 44),Z6358,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7052 u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z776,(R Z4300 u120 120),Z776,Z776⟩,⟨Z1536,Z5175,Z1536,Z1536⟩,⟨Z2407,(R (R Z6661 u46 46) u110 110),Z2407,Z2407⟩,⟨Z3273,Z7228,Z3273,Z3273⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3278,Z7235,(R u1 Z9 1)⟩,⟨Z783,Z4378,Z783,Z783⟩,⟨(R Z1547 u86 86),Z5181,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2429,(R (R Z6666 u46 46) u110 110),Z2429,Z2429⟩⟩,⟨⟨(R Z163 u8 8),Z3577,Z7442,(R Z163 u8 8)⟩,⟨(R u91 Z982 91),Z4626,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1786,Z5899,Z1786,Z1786⟩,⟨(R u116 Z2676 116),Z6836,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z506,Z3820,Z7650,Z506⟩,⟨Z1180,(R (R Z4770 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u37 Z1961 37),Z6114,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2862,(R Z6945 u128 128),Z2862,Z2862⟩⟩,⟨⟨Z671,(R (R Z4042 u8 8) u72 72),Z7809,Z671⟩,⟨(R u91 Z1382 91),(R (R Z4884 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2201 108),Z6370,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R Z3074 u52 52),(R Z7067 u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3341,Z7285,(R u65 Z30 65)⟩,⟨Z822,(R Z4456 u120 120),Z822,Z822⟩,⟨(R u91 Z1586 91),(R Z5294 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2479 108),Z6722,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3641,(R (R Z7474 u46 46) u110 110),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u116 Z1025 116),Z4674,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u108 Z1846 108),(R (R Z6006 u46 46) u110 110),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u37 Z2703 37),(R (R Z6869 u46 46) u110 110),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z554 91),Z3860,(R Z7681 u128 128),(R u91 Z554 91)⟩,⟨Z1206,(R (R Z4792 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u101 Z1999 101),Z6190,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2926 57),Z6979,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z705,(R Z4108 u120 120),Z705,Z705⟩,⟨(R u27 Z1399 27),Z5059,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2261 108),(R (R Z6470 u46 46) u110 110),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3138 121),Z7115,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3388,Z7357,(R u65 Z62 65)⟩,⟨Z883,Z4520,Z883,Z883⟩,⟨Z1634,Z5546,Z1634,Z1634⟩,⟨(R Z2562 u52 52),Z6767,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R Z350 u72 72),Z3707,Z7520,(R Z350 u72 72)⟩,⟨(R u22 (R u21 Z1096 21) 22),(R Z4718 u120 120),(R u22 (R u21 Z1096 21) 22),(R u22 (R u21 Z1096 21) 22)⟩,⟨(R u108 Z1862 108),Z6054,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u22 Z2768 22),Z6898,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z3976 u8 8) u72 72),Z7738,(R u108 Z595 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4838 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2067 57),(R (R Z6272 u46 46) u110 110),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2944 121),(R (R Z7003 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z733,Z4158,Z733,Z733⟩,⟨Z1447,Z5103,Z1447,Z1447⟩,⟨(R u37 Z2287 37),(R (R Z6546 u46 46) u110 110),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7158 u46 46) u110 110),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3469,Z7399,(R u1 Z99 1)⟩,⟨(R Z934 u86 86),(R Z4576 u120 120),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5752,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2586,Z6796,Z2586,Z2586⟩⟩,⟨⟨Z466,Z3760,Z7544,Z466⟩,⟨(R u22 Z1112 22),(R (R Z4752 u8 8) u72 72),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u101 Z1898 101),Z6081,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2824,Z6922,Z2824,Z2824⟩⟩,⟨⟨Z619,(R (R Z4011 u8 8) u72 72),Z7773,Z619⟩,⟨Z1352,(R (R Z4862 u8 8) u72 72),Z1352,Z1352⟩,⟨(R Z2141 u44 44),(R (R Z6325 u46 46) u110 110),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2978 121),(R Z7030 u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z763,Z4226,Z763,Z763⟩,⟨(R u22 Z1509 22),(R Z5144 u120 120),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2388,(R (R Z6605 u46 46) u110 110),Z2388,Z2388⟩,⟨(R Z3260 u128 128),Z7190,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3282,Z7255,(R (R u1 Z18 1) u5 5)⟩,⟨(R Z799 u8 8),(R Z4408 u120 120),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1554 27),(R Z5188 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2433,(R (R (R Z6672 u46 46) u110 110) u128 128),Z2433,Z2433⟩⟩,⟨⟨(R Z167 u8 8),Z3591,Z7450,(R Z167 u8 8)⟩,⟨Z995,Z4644,Z995,Z995⟩,⟨Z1811,Z5962,Z1811,Z1811⟩,⟨(R u116 Z2683 116),Z6845,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z510,Z3825,Z7657,Z510⟩,⟨Z1184,(R (R Z4776 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u37 Z1971 37),(R (R Z6145 u46 46) u110 110),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2869,Z6951,Z2869,Z2869⟩⟩,⟨⟨Z676,Z4050,(R (R Z7834 u46 46) u110 110),Z676⟩,⟨(R u91 Z1387 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2222,(R (R Z6379 u46 46) u110 110),Z2222,Z2222⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7074,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3355,Z7293,(R u65 Z34 65)⟩,⟨(R Z827 u72 72),Z4466,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1596 91),Z5302,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2499 57),Z6729,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R Z295 u72 72),Z3651,Z7480,(R Z295 u72 72)⟩,⟨Z1029,Z4690,Z1029,Z1029⟩,⟨(R u116 Z1850 116),Z6018,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u37 Z2714 37),Z6875,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z565,Z3866,Z7694,Z565⟩,⟨(R u22 Z1214 22),(R (R Z4814 u8 8) u72 72),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R Z2032 u38 38),(R (R Z6211 u46 46) u110 110),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2931 121),Z6983,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z714,Z4120,Z714,Z714⟩,⟨(R u27 Z1403 27),Z5066,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2265 108),Z6494,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3149 121),Z7126,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3413,(R (R Z7364 u46 46) u110 110),(R u65 Z66 65)⟩,⟨(R u22 Z890 22),Z4530,(R u22 Z890 22),(R u22 Z890 22)⟩,⟨Z1644,(R Z5604 u120 120),Z1644,Z1644⟩,⟨(R u116 Z2571 116),Z6776,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3718,Z7526,(R u1 Z415 1)⟩,⟨(R u22 (R u21 Z1100 21) 22),Z4726,(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨(R u37 Z1882 37),Z6062,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6903,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨Z602,(R (R Z3984 u8 8) u72 72),Z7745,Z602⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4843 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2080 57),Z6286,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u57 Z2948 57),(R Z7008 u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z744,Z4170,Z744,Z744⟩,⟨Z1483,Z5108,Z1483,Z1483⟩,⟨(R u37 Z2296 37),Z6562,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3211,Z7164,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3508,(R (R Z7405 u46 46) u110 110),(R u65 Z116 65)⟩,⟨(R u27 Z945 27),Z4588,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1726,(R Z5775 u120 120),Z1726,Z1726⟩,⟨Z2606,Z6801,Z2606,Z2606⟩⟩,⟨⟨Z475,Z3776,(R (R Z7555 u46 46) u110 110),Z475⟩,⟨Z1148,(R (R Z4757 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u101 Z1903 101),Z6092,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2831,Z6929,Z2831,Z2831⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4018 u8 8) u72 72),(R (R Z7784 u46 46) u110 110),(R Z639 u5 5)⟩,⟨Z1356,(R (R Z4867 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u108 Z2158 108),Z6338,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2982 121),Z7037,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z768,Z4262,Z768,Z768⟩,⟨Z1516,Z5163,Z1516,Z1516⟩,⟨Z2395,Z6618,Z2395,Z2395⟩,⟨Z3266,Z7197,Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,(R (R Z7266 u46 46) u110 110),(R u65 Z22 65)⟩,⟨Z804,Z4428,Z804,Z804⟩,⟨(R u27 Z1564 27),Z5192,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2444,(R Z6708 u128 128),Z2444,Z2444⟩⟩,⟨⟨(R Z188 u72 72),Z3616,(R (R Z7455 u46 46) u110 110),(R Z188 u72 72)⟩,⟨Z1010,(R Z4658 u120 120),Z1010,Z1010⟩,⟨Z1815,Z5982,Z1815,Z1815⟩,⟨(R u116 Z2693 116),Z6851,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3833,Z7664,(R u27 Z518 27)⟩,⟨(R Z1196 u85 85),(R (R Z4781 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1985 101),Z6150,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2879,Z6957,Z2879,Z2879⟩⟩,⟨⟨Z683,Z4072,(R (R (R Z7841 u46 46) u110 110) u128 128),Z683⟩,⟨(R u91 Z1391 91),(R (R Z4893 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2253 108),Z6390,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3117 57),Z7085,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3375,(R (R Z7314 u46 46) u110 110),(R u1 Z38 1)⟩,⟨(R u1 Z833 1),Z4486,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1620,Z5356,Z1620,Z1620⟩,⟨(R u121 Z2529 121),(R (R Z6742 u46 46) u110 110),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3668,Z7503,(R (R Z321 u5 5) u8 8)⟩,⟨(R u116 Z1033 116),Z4698,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u116 Z1854 116),Z6030,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u101 Z2729 101),Z6886,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z577,Z3874,(R (R Z7706 u46 46) u110 110),Z577⟩,⟨(R (R Z1248 u72 72) u86 86),(R (R (R Z4822 u8 8) u72 72) u120 120),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6222,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2935 121),Z6992,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z721 u110 110),Z4134,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1423 91),Z5071,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2269 108),(R (R Z6511 u46 46) u110 110),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3173,Z7135,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3433,Z7372,(R u65 Z70 65)⟩,⟨(R u22 Z901 22),Z4542,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R Z1654 u128 128),(R Z5734 u120 120),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2578 116),Z6783,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3724,Z7531,(R u65 Z441 65)⟩,⟨(R u22 (R u21 Z1104 21) 22),(R (R Z4737 u8 8) u72 72),(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨(R u101 Z1890 101),Z6069,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z6911 u46 46) u110 110),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z3996 u8 8) u72 72),(R (R Z7757 u46 46) u110 110),(R u108 Z606 108)⟩,⟨Z1324,(R (R Z4849 u8 8) u72 72),Z1324,Z1324⟩,⟨(R u121 Z2102 121),Z6296,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2953 57),Z7014,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z753,Z4184,Z753,Z753⟩,⟨(R Z1498 u85 85),Z5114,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2317 101),(R (R Z6578 u46 46) u110 110),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3231,(R Z7171 u128 128),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3519,Z7424,(R u65 Z126 65)⟩,⟨(R u91 Z964 91),(R Z4606 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1737 u38 38),(R Z5848 u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2621 116),Z6819,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z482,Z3784,(R Z7560 u128 128),Z482⟩,⟨Z1156,(R (R Z4761 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u101 Z1935 101),Z6096,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2852,Z6935,Z2852,Z2852⟩⟩,⟨⟨Z645,(R (R Z4026 u8 8) u72 72),Z7789,Z645⟩,⟨(R u27 Z1366 27),(R (R Z4875 u8 8) u72 72),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2181,Z6344,Z2181,Z2181⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7047 u46 46) u110 110),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z773,Z4282,Z773,Z773⟩,⟨Z1530,Z5170,Z1530,Z1530⟩,⟨Z2403,(R (R Z6653 u46 46) u110 110),Z2403,Z2403⟩,⟨Z3270,(R (R Z7209 u46 46) u110 110),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3326,(R (R Z7280 u46 46) u110 110),(R u65 Z26 65)⟩,⟨Z813,Z4442,Z813,Z813⟩,⟨(R u27 Z1572 27),Z5234,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2460 u44 44),Z6716,(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨(R Z192 u72 72),Z3633,Z7463,(R Z192 u72 72)⟩,⟨Z1018,Z4666,Z1018,Z1018⟩,⟨Z1822,Z5996,Z1822,Z1822⟩,⟨(R u116 Z2697 116),(R (R Z6857 u46 46) u110 110),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3841,(R (R Z7676 u46 46) u110 110),(R u91 Z541 91)⟩,⟨(R Z1200 u85 85),(R (R Z4787 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1995 101),Z6174,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2917 57),Z6973,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z699,Z4090,(R Z7848 u128 128),Z699⟩,⟨(R u27 Z1395 27),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2257 108),(R Z6400 u128 128),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3129,Z7108,Z3129,Z3129⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3382,Z7338,(R u1 Z42 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4508,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1626,(R Z5412 u120 120),Z1626,Z1626⟩,⟨Z2551,Z6750,Z2551,Z2551⟩⟩,⟨⟨(R Z326 u5 5),Z3691,Z7509,(R Z326 u5 5)⟩,⟨(R u22 (R u21 Z1043 21) 22),(R Z4710 u120 120),(R u22 (R u21 Z1043 21) 22),(R u22 (R u21 Z1043 21) 22)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6044,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u101 Z2740 101),Z6892,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z589 u44 44),Z3881,(R (R (R Z7722 u46 46) u110 110) u128 128),(R Z589 u44 44)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z4831 u8 8) u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R (R Z2061 u72 72) u120 120),Z6254,(R (R Z2061 u72 72) u120 120),(R (R Z2061 u72 72) u120 120)⟩,⟨(R u121 Z2940 121),Z6998,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z726,Z4146,Z726,Z726⟩,⟨(R u91 Z1427 91),Z5079,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2273 108),Z6523,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3193,Z7142,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3445,(R (R Z7383 u46 46) u110 110),(R u1 Z89 1)⟩,⟨(R Z930 u86 86),Z4552,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R Z1658 u128 128),(R Z5748 u120 120),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2582 116),Z6790,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z455,Z3754,(R Z7538 u128 128),Z455⟩,⟨(R u22 Z1108 22),(R (R Z4744 u8 8) u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u101 Z1894 101),(R (R Z6077 u46 46) u110 110),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2811,(R Z6916 u128 128),Z2811,Z2811⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4004 u8 8) u72 72),Z7766,(R u108 Z610 108)⟩,⟨Z1345,(R (R Z4857 u8 8) u72 72),Z1345,Z1345⟩,⟨Z2126,Z6308,Z2126,Z2126⟩,⟨(R u121 Z2974 121),(R (R Z7025 u46 46) u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z758,Z4204,Z758,Z758⟩,⟨(R u22 Z1502 22),(R Z5134 u120 120),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2382,Z6590,Z2382,Z2382⟩,⟨Z3252,(R (R Z7182 u46 46) u110 110),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z139,Z3564,Z7431,Z139⟩,⟨(R u91 Z973 91),Z4616,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1762,(R Z5869 u120 120),Z1762,Z1762⟩,⟨(R u116 Z2630 116),Z6824,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z497,Z3791,Z7644,Z497⟩,⟨(R u21 Z1162 21),(R (R Z4765 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z1957 u110 110),(R Z6100 u128 128),(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨(R Z2856 u120 120),(R (R Z6940 u46 46) u110 110),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z666,(R (R (R Z4034 u8 8) u72 72) u120 120),(R (R Z7803 u46 46) u110 110),Z666⟩,⟨(R u91 Z1378 91),(R (R Z4880 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2194 u44 44),Z6362,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7056,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z777,Z4304,Z777,Z777⟩,⟨Z1538,Z5176,Z1538,Z1538⟩,⟨Z2414,(R (R Z6662 u46 46) u110 110),Z2414,Z2414⟩,⟨Z3274,Z7229,Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3279,(R (R Z7242 u46 46) u110 110),(R u1 Z10 1)⟩,⟨Z784,Z4402,Z784,Z784⟩,⟨Z1549,(R Z5183 u120 120),Z1549,Z1549⟩,⟨Z2430,(R (R Z6668 u46 46) u110 110),Z2430,Z2430⟩⟩,⟨⟨(R Z164 u8 8),Z3578,Z7445,(R Z164 u8 8)⟩,⟨Z985,(R Z4634 u120 120),Z985,Z985⟩,⟨Z1787,Z5954,Z1787,Z1787⟩,⟨(R u116 Z2677 116),Z6839,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z507,Z3822,Z7652,Z507⟩,⟨Z1181,(R (R Z4771 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u37 Z1962 37),Z6126,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2863,Z6947,Z2863,Z2863⟩⟩,⟨⟨Z672,(R (R Z4044 u8 8) u72 72),Z7810,Z672⟩,⟨(R u91 Z1383 91),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2203 108),Z6372,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7068,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,Z7290,(R u65 Z31 65)⟩,⟨(R Z824 u72 72),Z4458,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1590 91),Z5297,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2485 u110 110) u128 128),Z6723,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨Z247,Z3642,(R (R Z7476 u46 46) u110 110),Z247⟩,⟨Z1026,(R Z4680 u120 120),Z1026,Z1026⟩,⟨(R u116 Z1847 116),(R (R Z6007 u46 46) u110 110),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u37 Z2708 37),(R (R Z6871 u46 46) u110 110),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u91 Z555 91),Z3861,Z7685,(R u91 Z555 91)⟩,⟨Z1208,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1208,Z1208⟩,⟨(R u101 Z2000 101),Z6198,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2927 57),Z6980,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z708,Z4110,Z708,Z708⟩,⟨(R u27 Z1400 27),Z5060,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2262 108),(R (R Z6471 u46 46) u110 110),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3142 121),Z7119,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3390,Z7359,(R u65 Z63 65)⟩,⟨(R u22 Z884 22),Z4522,(R u22 Z884 22),(R u22 Z884 22)⟩,⟨Z1635,(R Z5547 u120 120),Z1635,Z1635⟩,⟨(R Z2563 u52 52),Z6771,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z352,Z3708,Z7522,Z352⟩,⟨(R u22 (R u21 Z1097 21) 22),(R Z4720 u120 120),(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,⟨(R u116 Z1863 116),Z6055,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u22 Z2771 22),Z6899,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨Z596,(R (R Z3978 u8 8) u72 72),Z7739,Z596⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4839 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u57 Z2070 57),Z6274,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2945 121),Z7004,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z739,Z4160,Z739,Z739⟩,⟨(R u21 Z1455 21),Z5105,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u37 Z2290 37),(R (R Z6548 u46 46) u110 110),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7160 u46 46) u110 110),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3470,Z7400,(R u1 Z100 1)⟩,⟨(R Z935 u86 86),Z4578,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5764 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2587,Z6797,Z2587,Z2587⟩⟩,⟨⟨Z469,Z3762,(R Z7545 u128 128),Z469⟩,⟨(R u22 Z1113 22),(R (R Z4754 u8 8) u72 72),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u101 Z1899 101),Z6082,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2827,Z6924,Z2827,Z2827⟩⟩,⟨⟨Z621,(R (R Z4012 u8 8) u72 72),Z7774,Z621⟩,⟨Z1353,(R (R (R Z4864 u8 8) u72 72) u120 120),Z1353,Z1353⟩,⟨(R u108 Z2145 108),(R (R Z6326 u46 46) u110 110),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2979 121),Z7034,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z764,(R Z4238 u120 120),Z764,Z764⟩,⟨Z1510,Z5158,Z1510,Z1510⟩,⟨Z2389,(R (R Z6606 u46 46) u110 110),Z2389,Z2389⟩,⟨(R Z3262 u128 128),Z7191,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3283,Z7257,(R u65 Z19 65)⟩,⟨(R Z801 u8 8),Z4418,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1558 27),(R Z5189 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2434,Z6678,Z2434,Z2434⟩⟩,⟨⟨Z176,Z3593,Z7451,Z176⟩,⟨Z1001,Z4646,Z1001,Z1001⟩,⟨Z1812,Z5966,Z1812,Z1812⟩,⟨(R u116 Z2687 116),(R Z6847 u128 128),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z511,Z3828,Z7658,Z511⟩,⟨Z1193,(R (R Z4777 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u37 Z1972 37),(R (R Z6146 u46 46) u110 110),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2873,(R (R Z6953 u46 46) u110 110),Z2873,Z2873⟩⟩,⟨⟨Z677,Z4052,(R (R Z7835 u46 46) u110 110),Z677⟩,⟨(R u91 Z1388 91),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2250 108),(R (R Z6380 u46 46) u110 110),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3105,(R (R Z7076 u46 46) u110 110),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z35,Z3359,Z7297,Z35⟩,⟨(R Z828 u72 72),Z4468,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1597 91),(R Z5309 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2516 121),(R Z6730 u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3661,Z7486,(R (R Z296 u72 72) u86 86)⟩,⟨(R u116 Z1030 116),Z4692,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1851,Z6022,Z1851,Z1851⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6877 u128 128),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z567,Z3868,Z7695,Z567⟩,⟨(R u22 Z1216 22),(R (R Z4815 u8 8) u72 72),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6212 u46 46) u110 110),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2932 121),(R (R Z6986 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z718,Z4122,Z718,Z718⟩,⟨(R u27 Z1404 27),Z5067,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2266 108),Z6498,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3155,Z7128,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3415,Z7365,(R u65 Z67 65)⟩,⟨(R u22 Z894 22),Z4534,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1646,(R Z5648 u120 120),Z1646,Z1646⟩,⟨Z2573,Z6779,Z2573,Z2573⟩⟩,⟨⟨Z429,Z3719,Z7528,Z429⟩,⟨(R u22 (R u21 Z1101 21) 22),Z4728,(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,⟨(R u37 Z1885 37),Z6064,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2802 u86 86) u120 120),Z6905,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨Z603,(R (R Z3986 u8 8) u72 72),Z7746,Z603⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z4845 u8 8) u72 72) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2093 121),Z6293,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2949 57),(R (R Z7010 u46 46) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z747,(R Z4176 u120 120),Z747,Z747⟩,⟨Z1489,Z5110,Z1489,Z1489⟩,⟨(R Z2299 u46 46),Z6570,(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨Z3219,Z7165,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3509,Z7408,(R u65 Z117 65)⟩,⟨(R u27 Z947 27),Z4590,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R Z1733 u38 38),(R Z5784 u120 120),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2613,Z6803,Z2613,Z2613⟩⟩,⟨⟨Z478,Z3778,(R (R (R Z7556 u46 46) u110 110) u128 128),Z478⟩,⟨(R u21 Z1151 21),(R (R Z4758 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1904 101),Z6093,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2832,Z6930,Z2832,Z2832⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4020 u8 8) u72 72),(R (R Z7785 u46 46) u110 110),(R Z640 u5 5)⟩,⟨Z1357,(R (R Z4869 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u108 Z2159 108),Z6339,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2998,Z7038,Z2998,Z2998⟩⟩,⟨⟨Z770,Z4266,Z770,Z770⟩,⟨(R u22 Z1518 22),Z5165,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2398,Z6622,Z2398,Z2398⟩,⟨Z3267,Z7204,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,Z7267,(R u65 Z23 65)⟩,⟨Z806,Z4430,Z806,Z806⟩,⟨(R u27 Z1565 27),(R Z5204 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2445,(R Z6711 u128 128),Z2445,Z2445⟩⟩,⟨⟨(R Z189 u72 72),Z3617,Z7458,(R Z189 u72 72)⟩,⟨(R Z1011 u52 52),(R Z4660 u120 120),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1817,Z5986,Z1817,Z1817⟩,⟨(R (R u116 Z2694 116) u120 120),Z6853,(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3835,Z7665,(R u27 Z522 27)⟩,⟨(R Z1197 u85 85),(R (R Z4782 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1986 101),Z6158,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2881 u52 52),(R Z6958 u128 128),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z685,Z4078,(R (R (R Z7842 u46 46) u110 110) u128 128),Z685⟩,⟨(R u91 Z1392 91),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2254 108),Z6391,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3118 57),(R (R Z7089 u46 46) u110 110),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3376,Z7333,(R u1 Z39 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4498 u120 120),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1621,(R Z5359 u120 120),Z1621,Z1621⟩,⟨Z2537,Z6743,Z2537,Z2537⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3670,Z7504,(R (R Z322 u5 5) u8 8)⟩,⟨(R u116 Z1034 116),Z4704,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u108 Z1855 108),Z6034,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u101 Z2732 101),Z6887,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z579,Z3875,(R (R Z7718 u46 46) u110 110),Z579⟩,⟨(R (R Z1249 u86 86) u120 120),(R (R Z4826 u8 8) u72 72),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R Z2058 u120 120),Z6223,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u121 Z2936 121),Z6993,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z722 u110 110),Z4138,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u91 Z1424 91),Z5072,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2270 108),(R (R Z6512 u46 46) u110 110),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3180,(R Z7136 u128 128),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3437,Z7374,(R u65 Z71 65)⟩,⟨Z918,Z4544,Z918,Z918⟩,⟨(R Z1655 u128 128),Z5735,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 Z2579 116),Z6784,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3739,(R (R Z7533 u46 46) u110 110),(R u65 Z443 65)⟩,⟨(R u22 (R u21 Z1105 21) 22),(R (R Z4738 u8 8) u72 72),(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,⟨(R u101 Z1891 101),Z6070,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2806,Z6912,Z2806,Z2806⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z3998 u8 8) u72 72),(R (R (R Z7758 u46 46) u110 110) u128 128),(R u108 Z607 108)⟩,⟨Z1329,(R (R Z4852 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u121 Z2106 121),Z6305,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2954 57),(R Z7015 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z754,Z4186,Z754,Z754⟩,⟨(R Z1499 u85 85),Z5117,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2320 101),(R (R Z6579 u46 46) u110 110),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3233,Z7173,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3521,Z7426,(R u65 Z127 65)⟩,⟨(R u91 Z967 91),(R Z4608 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1759,(R Z5849 u120 120),Z1759,Z1759⟩,⟨(R u116 Z2623 116),Z6820,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z485,Z3786,Z7564,Z485⟩,⟨Z1157,(R (R Z4762 u8 8) u72 72),Z1157,Z1157⟩,⟨(R u101 Z1937 101),(R Z6097 u128 128),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2853 u120 120),Z6936,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z647,(R (R Z4028 u8 8) u72 72),Z7794,Z647⟩,⟨(R u27 Z1368 27),(R (R Z4876 u8 8) u72 72),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2188,Z6354,Z2188,Z2188⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7050,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z774,Z4286,Z774,Z774⟩,⟨Z1532,Z5171,Z1532,Z1532⟩,⟨Z2404,(R (R Z6654 u46 46) u110 110),Z2404,Z2404⟩,⟨Z3271,Z7210,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,(R (R Z7281 u46 46) u110 110),(R u65 Z27 65)⟩,⟨Z815,Z4446,Z815,Z815⟩,⟨(R u91 Z1580 91),Z5266,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2466 108),Z6717,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R Z193 u72 72),Z3635,Z7465,(R Z193 u72 72)⟩,⟨(R u116 Z1019 116),Z4668,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1825,Z5998,Z1825,Z1825⟩,⟨(R (R u116 Z2698 116) u120 120),Z6858,(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3854,(R (R (R Z7677 u46 46) u110 110) u128 128),(R u91 Z544 91)⟩,⟨Z1201,(R (R Z4788 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u101 Z1996 101),Z6178,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2918 57),Z6974,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z700,Z4095,(R Z7852 u128 128),Z700⟩,⟨(R u27 Z1396 27),(R (R Z4902 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2258 108),Z6458,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3132 121),Z7110,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3384,Z7341,(R u1 Z43 1)⟩,⟨(R u65 Z859 65),Z4510,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1627,(R Z5413 u120 120),Z1627,Z1627⟩,⟨Z2558,Z6754,Z2558,Z2558⟩⟩,⟨⟨(R Z347 u72 72),Z3692,Z7513,(R Z347 u72 72)⟩,⟨(R u22 (R u21 Z1044 21) 22),(R Z4712 u120 120),(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u108 Z1859 108),Z6046,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2753,Z6893,Z2753,Z2753⟩⟩,⟨⟨(R Z590 u44 44),Z3891,Z7733,(R Z590 u44 44)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z4834 u8 8) u72 72) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨(R (R Z2062 u72 72) u120 120),Z6258,(R (R Z2062 u72 72) u120 120),(R (R Z2062 u72 72) u120 120)⟩,⟨(R u121 Z2941 121),Z6999,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z728,Z4150,Z728,Z728⟩,⟨(R u91 Z1428 91),Z5081,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2274 108),Z6524,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3202,Z7143,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3446,(R (R Z7385 u46 46) u110 110),(R u1 Z90 1)⟩,⟨(R Z931 u86 86),Z4554,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5749 u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2583 116),(R Z6792 u128 128),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z459,Z3756,(R (R Z7540 u46 46) u110 110),Z459⟩,⟨(R u22 Z1109 22),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u101 Z1895 101),(R (R Z6078 u46 46) u110 110),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2813,Z6917,Z2813,Z2813⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4006 u8 8) u72 72),(R Z7767 u128 128),(R u108 Z611 108)⟩,⟨Z1347,(R (R Z4858 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2137,Z6310,Z2137,Z2137⟩,⟨(R u121 Z2975 121),(R (R (R Z7026 u46 46) u110 110) u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z759,Z4210,Z759,Z759⟩,⟨(R u22 Z1505 22),Z5135,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2383,Z6592,Z2383,Z2383⟩,⟨Z3257,Z7183,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z141,Z3569,Z7434,Z141⟩,⟨(R u91 Z977 91),Z4618,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1763,(R Z5870 u120 120),Z1763,Z1763⟩,⟨Z2639,Z6826,Z2639,Z2639⟩⟩,⟨⟨Z499,Z3792,(R (R Z7646 u46 46) u110 110),Z499⟩,⟨(R u21 Z1164 21),(R (R Z4766 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1958,Z6102,Z1958,Z1958⟩,⟨(R Z2857 u120 120),Z6941,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z668,(R (R (R Z4036 u8 8) u72 72) u120 120),(R (R Z7805 u46 46) u110 110),Z668⟩,⟨(R u91 Z1379 91),(R (R Z4881 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2197 108),Z6364,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7058,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z778,Z4308,Z778,Z778⟩,⟨Z1539,Z5177,Z1539,Z1539⟩,⟨Z2418,(R (R Z6663 u46 46) u110 110),Z2418,Z2418⟩,⟨Z3275,Z7230,Z3275,Z3275⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41409 ok41409)
