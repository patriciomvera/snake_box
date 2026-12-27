import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s28261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (node (lf 53328528777241) (lf 15436677222) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197695649) (lf 14765416540) (lf 141300197695649) (lf 141300197695649)) (node (lf 61030076833839) (lf 8781641049076476379150) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 110512261111941) (lf 14362894422) (lf 110512261111941) (lf 110512261111941)) (node (lf 26940786647049) (lf 9371954882630858309662) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832803989) (lf 8781289765007005958152) (lf 14832803989) (lf 14832803989)) (node (lf 16443547829) (lf 9445795896623801139220) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957885309074) (lf 1008913530458210348) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105564995944616) (lf 9298276029010826690656) (lf 105564995944616) (lf 105564995944616)) (node (lf 139103322218653) (lf 8781650052977196253192) (lf 139103322218653) (lf 139103322218653)) (node (lf 9408965512754617893054) (lf 990879885126320160) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 51129505521677) (lf 94568469331996) (lf 51129505521677) (lf 51129505521677)) (node (lf 1414197357364863026) (lf 9932529684) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 7852564517) (lf 1152998479011299340) (lf 7852564517) (lf 7852564517)) (node (lf 3195157) (lf 122060555403356) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3309929) (lf 1335435) (lf 1335435)) (node (lf 1008911880453079196) (lf 138553498501216) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 876635) (lf 122057803939910) (lf 876635) (lf 876635)) (node (lf 8657952817) (lf 6051252713483388846100) (lf 8657952817) (lf 8657952817))) (node (node (lf 1206988890263601156) (lf 864774700667502616) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 828759099802173576) (lf 1008916278968844328) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 15101255881) (lf 8117261021547782684680) (lf 15101255881) (lf 15101255881)) (node (lf 8523833403) (lf 122056126218266) (lf 8523833403) (lf 8523833403))) (node (node (lf 7895918115861830975622) (lf 954868683447631936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622741) (lf 98415418064904) (lf 12416622741) (lf 12416622741)) (node (lf 140202833862875) (lf 5903624713299868942348) (lf 140202833862875) (lf 140202833862875)) (node (lf 8658067521) (lf 96768029491236) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506840682637) (lf 117658348077086) (lf 121506840682637) (lf 121506840682637)) (node (lf 16980123821) (lf 10335182874) (lf 16980123821) (lf 16980123821)) (node (lf 135255904018598) (lf 5903624714399380570126) (lf 135255904018598) (lf 135255904018598)) (node (lf 3277089) (lf 8191345257408394657840) (lf 3277089) (lf 3277089)))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 125905424130211) (lf 6862945485923151052828) (lf 125905424130211) (lf 125905424130211)) (node (lf 8634058124478226382986) (lf 1112511168515915868) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 2023669) (lf 8707601874500905631764) (lf 2023669) (lf 2023669))) (node (node (lf 783713206178758790) (lf 109961632899100) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 15906218149) (lf 1026930677746794540) (lf 15906218149) (lf 15906218149)) (node (lf 1008923978503880856) (lf 8191093033839028895752) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 14020102025498824900700) (lf 1062934181703188506) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 88520954912905) (lf 139651399639166) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515671) (lf 1112473779751305228) (lf 1515671) (lf 1515671)) (node (lf 70925010329633) (lf 87970325725196) (lf 70925010329633) (lf 70925010329633)) (node (lf 1157564759124410560) (lf 1062939679261245476) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 52228882882575) (lf 126455112319016) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341791) (lf 12013797408) (lf 4228341791) (lf 4228341791)) (node (lf 8255299691) (lf 720654011073822734) (lf 8255299691) (lf 8255299691)) (node (lf 3522871) (lf 999920069864292432) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134560903) (lf 13087522846) (lf 10134560903) (lf 10134560903)) (node (lf 3154452519) (lf 9150539909450900865052) (lf 3154452519) (lf 3154452519)) (node (lf 14966972559) (lf 630578719320277000) (lf 14966972559) (lf 14966972559)) (node (lf 8389599349) (lf 990873288056553492) (lf 8389599349) (lf 8389599349))) (node (node (lf 46731190509587) (lf 954849991749959710) (lf 46731190509587) (lf 46731190509587)) (node (lf 1071961176731410574) (lf 9298167925027583557696) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967070875) (lf 8781442887394336833544) (lf 14967070875) (lf 14967070875)) (node (lf 9445872513900345131228) (lf 8781388857392947822624) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 120407194837147) (lf 1117015865977405536) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120705081) (lf 1071955127001006092) (lf 8120705081) (lf 8120705081)) (node (lf 17248821409) (lf 9395896332) (lf 17248821409) (lf 17248821409)) (node (lf 3178761) (lf 120958090969136) (lf 3178761) (lf 3178761))) (node (node (lf 122606218043535) (lf 13423198254) (lf 122606218043535) (lf 122606218043535)) (node (lf 70922862583841) (lf 90165322604580) (lf 70922862583841) (lf 70922862583841)) (node (lf 139104127639781) (lf 120955809267726) (lf 139104127639781) (lf 139104127639781)) (lf 3162439)))) (node (node (node (node (lf 286739) (lf 3178845) (lf 286739) (lf 286739)) (node (lf 10625756950164884652056) (lf 123159530176596) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1859779) (lf 16577822828) (lf 1859779) (lf 1859779)) (node (lf 1144045712696983726) (lf 9445795893325266255886) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 900812293645844612) (lf 15302418532) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 89462576903014139050622984) (lf 6862963506918730334248) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1761367) (lf 6051198663690790535176) (lf 1761367) (lf 1761367)) (node (lf 974951) (lf 8117288053041151606810) (lf 974951) (lf 974951))) (node (node (lf 1237015) (lf 954862086377865268) (lf 1237015) (lf 1237015)) (node (lf 417827) (lf 9372081032898448162936) (lf 417827) (lf 417827)) (node (lf 9298167940976811278492) (lf 5460875833932270125068) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023841377) (lf 1062937480238071840) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10805813403) (lf 116558702215196) (lf 10805813403) (lf 10805813403)) (node (lf 16845856923) (lf 98416223371284) (lf 16845856923) (lf 16845856923)) (node (lf 1099008066820260004) (lf 1071933684510752780) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375385) (lf 129757271130206) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 10699552943005363372067) (lf 138553901154406) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1794253) (lf 120952453726259) (lf 1794253) (lf 1794253)) (node (lf 892977) (lf 720657309608706068) (lf 892977) (lf 892977))) (node (node (lf 918820095354028164) (lf 1008889888743620632) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 59926672416805) (lf 1135017068535447592) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430052505) (lf 6051252706886319079432) (lf 14430052505) (lf 14430052505)) (node (lf 16980599003) (lf 792718201510559770) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143619751945) (lf 1116998270033264704) (lf 18143619751945) (lf 18143619751945)) (node (lf 16443154581) (lf 990890333439754248) (lf 16443154581) (lf 16443154581)) (node (lf 9371954918371161194702) (lf 8707529812508821061644) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926620958785) (lf 122056797306916) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 14832345237) (lf 136350046027806) (lf 14832345237) (lf 14832345237)) (node (lf 16979959965) (lf 98416626024474) (lf 16979959965) (lf 16979959965)) (node (lf 991335) (lf 666610815545278478) (lf 991335) (lf 991335)) (node (lf 3309861) (lf 8781650074967428808752) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 10000375941) (lf 10000375941)) (node (lf 125905692598437) (lf 9297915703657241051164) (lf 125905692598437) (lf 125905692598437)) (node (lf 1695823) (lf 1112519964609069148) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 9932685332) (lf 2007219) (lf 2007219))) (node (node (lf 7600842271574514024582) (lf 963877533110681628) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 61026184060943) (lf 9150539918246993887276) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794139) (lf 96766150443016) (lf 1794139) (lf 1794139)) (node (lf 16980599021) (lf 8707854079378573721626) (lf 16980599021) (lf 16980599021))) (node (node (lf 101715631349897) (lf 1008922877850550356) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564839) (lf 16577036300) (lf 1564839) (lf 1564839)) (node (lf 70925010214945) (lf 8191075021639542636556) (lf 70925010214945) (lf 70925010214945)) (node (lf 1157563659344150720) (lf 1153011673150914596) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 88521357615255) (lf 102266124582956) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341855) (lf 135800424022048) (lf 8523341855) (lf 8523341855)) (node (lf 16846266603) (lf 9445453619753585475598) (lf 16846266603) (lf 16846266603)) (node (lf 3522875) (lf 1071978764487606352) (lf 3522875) (lf 3522875)))) (node (node (node (lf 747680011046158471) (lf 13087637548) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 6912598055) (lf 9371954881531346681884) (lf 6912598055) (lf 6912598055)) (node (lf 14698586323) (lf 8707493781512778776584) (lf 14698586323) (lf 14698586323)) (node (lf 8389566549) (lf 990873288056635412) (lf 8389566549) (lf 8389566549))) (node (node (lf 46732801187861) (lf 1116979578335592478) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719405) (lf 1135023667752697940) (lf 3288719405) (lf 3288719405)) (node (lf 1810525) (lf 1062924286098456584) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634616894) (lf 10738073632) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8043618172539944263818) (lf 1144037463741677664) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526453) (lf 806229005224329230) (lf 12953526453) (lf 12953526453)) (node (lf 7181459491) (lf 130851279847436) (lf 7181459491) (lf 7181459491)) (node (lf 3178765) (lf 140749300564016) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140627843104918) (lf 123157785346106) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575601) (lf 1153057305299779620) (lf 12953575601) (lf 12953575601)) (node (lf 130307497500845) (lf 8117360104038119899150) (lf 130307497500845) (lf 130307497500845)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 1204357) (lf 1204357)) (node (lf 10625756967207516209176) (lf 139652204838996) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 178127595274244) (lf 135801497845808) (lf 178127595274244) (lf 178127595274244)) (node (lf 9372022478413690945710) (lf 84672327663636) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 106507) (lf 16912572540) (lf 106507) (lf 106507)) (node (lf 101716705222821) (lf 9297933724652820332584) (lf 101716705222821) (lf 101716705222821)) (node (lf 14430134423) (lf 8117233999950018412552) (lf 14430134423) (lf 14430134423)) (node (lf 2023655) (lf 738675006653104154) (lf 2023655) (lf 2023655))) (node (node (lf 10268893331) (lf 1008913530995081268) (lf 10268893331) (lf 10268893331)) (node (lf 1466531) (lf 666607515064238088) (lf 1466531) (lf 1466531)) (node (lf 69825498701911) (lf 639588117598289932) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023808577) (lf 8781641058972081029152) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 121506572230805) (lf 126454307012636) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980123835) (lf 990890334245060628) (lf 16980123835) (lf 16980123835)) (node (lf 134156258156708) (lf 8781641047976964751372) (lf 134156258156708) (lf 134156258156708)) (node (lf 3195163) (lf 96762392526896) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 900806797093486616) (lf 1351717) (lf 1351717)) (node (lf 1794255) (lf 122057803939920) (lf 1794255) (lf 1794255)) (node (lf 1056849) (lf 8781370836397368541204) (lf 1056849) (lf 1056849))) (node (node (lf 1171471) (lf 711654512359882780) (lf 1171471) (lf 1171471)) (node (lf 11068532859376786243596) (lf 9298113868637915480104) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15101239449) (lf 8191075019440519381000) (lf 15101239449) (lf 15101239449)) (node (lf 2072701) (lf 8707655920994969059354) (lf 2072701) (lf 2072701))) (node (node (lf 10330428896601853558792) (lf 117661167083606) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 466967) (lf 1112518859460280328) (lf 466967) (lf 466967)) (node (lf 9371954918370892693662) (lf 6493947545257412608012) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358969569) (lf 792723699068698660) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 18144022454287) (lf 95668786282536) (lf 18144022454287) (lf 18144022454287)) (node (lf 1135012671697289372) (lf 135800021450778) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 827433) (lf 8781316789903305113614) (lf 827433) (lf 827433)) (node (lf 3359023) (lf 129749620490310) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 125906229436549) (lf 9297942725255005323292) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436465167) (lf 1153057309192093790) (lf 5436465167) (lf 5436465167)) (node (lf 2023603) (lf 130851816718356) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 1116999920441557020) (lf 10134659219) (lf 10134659219)) (node (lf 105015240155279) (lf 9298276001523035996206) (lf 105015240155279) (lf 105015240155279)) (node (lf 6241869851) (lf 129751499767816) (lf 6241869851) (lf 6241869851)) (node (lf 17249050869) (lf 9445732849527552720922) (lf 17249050869) (lf 17249050869))) (node (node (lf 6789122479188201341064) (lf 1135023667417153620) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2023591) (lf 98415686582284) (lf 2023591) (lf 2023591)) (node (lf 141302345490653) (lf 90169349013516) (lf 141302345490653) (lf 141302345490653)) (node (lf 3252619) (lf 9445723847825856102436) (lf 3252619) (lf 3252619))) (node (node (lf 88521357582479) (lf 117659287601196) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114341567) (lf 1112511164489383968) (lf 17114341567) (lf 17114341567)) (node (lf 8389501035) (lf 8117306060842591354894) (lf 8389501035) (lf 8389501035)) (node (lf 3522881) (lf 8707863122861712195676) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740061028098481635332) (lf 12483387450) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15503532199) (lf 9371981903129110954012) (lf 15503532199) (lf 15503532199)) (node (lf 1744981) (lf 5682236760618164142088) (lf 1744981) (lf 1744981)) (node (lf 16980582645) (lf 8191345242015231868948) (lf 16980582645) (lf 16980582645))) (node (node (lf 83418980840616371656237060) (lf 783718703467708456) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362477613) (lf 1135032463845720164) (lf 4362477613) (lf 4362477613)) (node (lf 68725987057693) (lf 999873890375827464) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304358887615) (lf 130852622024736) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 18143888236565) (lf 1144050654123114616) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526441) (lf 990890333842407438) (lf 12953526441) (lf 12953526441)) (node (lf 15504007331) (lf 8117360102938608271372) (lf 15504007331) (lf 15504007331)) (node (lf 3293453) (lf 15838576710) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 13423345728) (lf 1318945) (lf 1318945)) (node (lf 141300197744801) (lf 573491) (lf 141300197744801) (lf 141300197744801)) (node (lf 1135037413930401964) (lf 990869989521670158) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (node (lf 123708011454617) (lf 138552827412566) (lf 123708011454617) (lf 123708011454617)) (node (lf 1468229558850871302) (lf 16576544838) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1056879) (lf 8191048004439824875540) (lf 1056879) (lf 1056879))) (node (node (lf 1171595) (lf 878287699444989976) (lf 1171595) (lf 1171595)) (node (lf 6789194545579406164104) (lf 900822191330246696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15101255893) (lf 9445399573259522048008) (lf 15101255893) (lf 15101255893)) (node (lf 17249018041) (lf 96767358402586) (lf 17249018041) (lf 17249018041))) (node (node (lf 14429642899) (lf 954865384912748602) (lf 14429642899) (lf 14429642899)) (node (lf 11363716797751741530132) (lf 720650710592782344) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 69825364418591) (lf 8707502790911056789516) (lf 69825364418591) (lf 69825364418591)) (node (lf 8658067577) (lf 9445732852826087604256) (lf 8658067577) (lf 8658067577))) (node (node (lf 88521223348365) (lf 95668115193886) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953493677) (lf 1062930883906732052) (lf 12953493677) (lf 12953493677)) (node (lf 108203214782563297027211302) (lf 8781713105571002810380) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440927) (lf 990888681219424304) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 55528894341157) (lf 8264852999531353325596) (lf 55528894341157) (lf 55528894341157)) (node (lf 1925315) (lf 135805658841168) (lf 1925315) (lf 1925315)) (node (lf 1007733) (lf 738671707447132180) (lf 1007733) (lf 1007733))) (node (node (lf 9961593105863866925062) (lf 810733704162213916) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879686285) (lf 9150620980841263448104) (lf 11879686285) (lf 11879686285)) (node (lf 16711950537) (lf 90169080578056) (lf 16711950537) (lf 16711950537)) (node (lf 14020102025499227619436) (lf 999883785980395546) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10268893333) (lf 126457260105830) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123072213014) (lf 1112467182681440268) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010329693) (lf 8707556834106585333772) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224751809) (lf 8707655926492527198244) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 52229017165839) (lf 116559507521576) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592303) (lf 1062947928685772826) (lf 4362592303) (lf 4362592303)) (node (lf 1925227) (lf 8707556835206096961550) (lf 1925227) (lf 1925227)) (node (lf 3506485) (lf 1071977664975962182) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4764852231) (lf 13087473688) (lf 4764852231) (lf 4764852231)) (node (lf 8412526037914533249156) (lf 954873082634993692) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7449862223) (lf 5239505895649074839560) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 8117360107336654782484) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 810734803673841694) (lf 14161207443) (lf 14161207443)) (node (lf 131404458745999) (lf 9298113878533520130106) (lf 131404458745999) (lf 131404458745999)) (node (lf 16846135515) (lf 792708306576998408) (lf 16846135515) (lf 16846135515)) (node (lf 139104664527069) (lf 738678305187987488) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85232590957989897477251082) (lf 1144031962425442390) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543157) (lf 999897532962947084) (lf 4362543157) (lf 4362543157)) (node (lf 141302345490593) (lf 8707601870102859120652) (lf 141302345490593) (lf 141302345490593)) (node (lf 3514795) (lf 9445795905419894161444) (lf 3514795) (lf 3514795))) (node (node (lf 122608365609119) (lf 136350985551916) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819226783) (lf 1153057305031344160) (lf 12819226783) (lf 12819226783)) (node (lf 8389501029) (lf 9445471634152094990350) (lf 8389501029) (lf 8389501029)) (node (lf 3227973) (lf 9445795936206219739228) (lf 3227973) (lf 3227973)))) (node (node (node (lf 110511187370119) (lf 1638539) (lf 110511187370119) (lf 110511187370119)) (node (lf 15503581351) (lf 8412490003615593103390) (lf 15503581351) (lf 15503581351)) (node (lf 14832804051) (lf 639585919246123016) (lf 14832804051) (lf 14832804051)) (node (lf 16980549861) (lf 8707863083279293595668) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516071190661) (lf 1008898684836642856) (lf 99516071190661) (lf 99516071190661)) (node (lf 864788446912544936) (lf 9150621005030519259220) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839492374438441861148) (lf 8707854069482969071624) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445881521099734106334) (lf 8117360113933724549152) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 51129237069845) (lf 13423018008) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622825) (lf 806229005626982420) (lf 16711622825) (lf 16711622825)) (node (lf 893029) (lf 76971183226892) (lf 893029) (lf 893029)) (node (lf 3244303) (lf 14898937936) (lf 3244303) (lf 3244303))) (node (node (lf 35736342749209) (lf 139650862661696) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953460897) (lf 1466448) (lf 12953460897) (lf 12953460897)) (node (lf 7449960551) (lf 1062927584633421838) (lf 7449960551) (lf 7449960551)) (lf 3342673))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 155653) (lf 155653)) (node (lf 53330676293661) (lf 16644636792) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197630113) (lf 14898937907) (lf 141300197630113) (lf 141300197630113)) (node (lf 140203773452463) (lf 9445723835731228196878) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 110512261243017) (lf 15033524320) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288670245) (lf 9298185920734395400222) (lf 3288670245) (lf 3288670245)) (node (lf 16443416725) (lf 9445372551661757775880) (lf 16443416725) (lf 16443416725)) (node (lf 16443416757) (lf 9445804903823055896596) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230218758660702340) (lf 954858787842981934) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466419) (lf 9150621013826612281444) (lf 1466419) (lf 1466419)) (node (lf 9298167940976811344076) (lf 9445732839631948070920) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2105473) (lf 1062937480237989920) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 95667980976156) (lf 51129237020685) (lf 51129237020685)) (node (lf 11585104751532957909018) (lf 12013699092) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 130307497681061) (lf 990868890010124300) (lf 130307497681061) (lf 130307497681061)) (node (lf 3227925) (lf 129757136912476) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3539307) (lf 1597579) (lf 1597579)) (node (lf 1008911880453079192) (lf 139653010145376) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1486246157188972554) (lf 135804584968262) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 7449747505) (lf 87970862596116) (lf 7449747505) (lf 7449747505))) (node (node (lf 1206988891270258698) (lf 109961364463640) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 828759099802157192) (lf 1026930677478359080) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 16711950551) (lf 8191047997842755108872) (lf 16711950551) (lf 16711950551)) (node (lf 8255266875) (lf 129752707727386) (lf 8255266875) (lf 8255266875))) (node (node (lf 1253401) (lf 963875882702389312) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 74772159815688) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202833862863) (lf 666609716033650700) (lf 140202833862863) (lf 140202833862863)) (node (lf 70926889394241) (lf 11006427172) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 14832378013) (lf 123155906297886) (lf 14832378013) (lf 14832378013)) (node (lf 16980123805) (lf 12013748250) (lf 16980123805) (lf 16980123805)) (node (lf 843877) (lf 6051198666989325418510) (lf 843877) (lf 843877)) (node (lf 3326241) (lf 8707854091473201627184) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436579) (lf 900812294920142876) (lf 125906229436579) (lf 125906229436579)) (node (lf 15906611405) (lf 1062970470351863900) (lf 15906611405) (lf 15906611405)) (node (lf 2056437) (lf 8781388850795878055956) (lf 2056437) (lf 2056437))) (node (node (lf 927828394254614662) (lf 109964250284060) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 130303739076749) (lf 1035937877001551916) (lf 130303739076749) (lf 130303739076749)) (node (lf 1117015867253227672) (lf 8707601867903835865096) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141304224768221) (lf 1071941381092147226) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10805780629) (lf 963886877818667092) (lf 10805780629) (lf 10805780629)) (node (lf 1564851) (lf 1112477078286237708) (lf 1564851) (lf 1564851)) (node (lf 70925010313297) (lf 6493974566855176880140) (lf 70925010313297) (lf 70925010313297)) (node (lf 9482770506747171569856) (lf 990882084149657636) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 86441664369572614550798358) (lf 136350717116456) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341883) (lf 16577200160) (lf 8523341883) (lf 8523341883)) (node (lf 13355992209000642732130) (lf 8117288046444081840142) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3359035) (lf 1062970465587003472) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 11275427880) (lf 11208302727) (lf 11208302727)) (node (lf 6912548903) (lf 9298113862040845713436) (lf 6912548903) (lf 6912548903)) (node (lf 16040714383) (lf 630578719991365640) (lf 16040714383) (lf 16040714383)) (node (lf 8121131093) (lf 999880487445512212) (lf 8121131093) (lf 8121131093))) (node (node (lf 29139004497941) (lf 954870333990141982) (lf 29139004497941) (lf 29139004497941)) (node (lf 1071961176664227982) (lf 1026937276695609428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698569883) (lf 74772159971336) (lf 14698569883) (lf 14698569883)) (node (lf 2089087) (lf 9445471644047699640352) (lf 2089087) (lf 2089087))) (node (node (lf 102815008776339) (lf 1135030260728823904) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825541145) (lf 1153019920293822476) (lf 3825541145) (lf 3825541145)) (node (lf 1153045214564941984) (lf 120955675049996) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211529) (lf 122057602613296) (lf 3211529) (lf 3211529))) (node (node (lf 122608365592719) (lf 139649654702126) (lf 122608365592719) (lf 122608365592719)) (node (lf 70922862469153) (lf 90167940087844) (lf 70922862469153) (lf 70922862469153)) (node (lf 130307900350637) (lf 129751902421006) (lf 130307900350637) (lf 130307900350637)) (lf 3211591)))) (node (node (node (node (lf 9518673074317735018500) (lf 3195229) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 87046201075363972919820312) (lf 125358553464916) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 21744091220) (lf 15972810803) (lf 21744091220) (lf 21744091220)) (node (lf 1076488969238724782) (lf 9445804900524521013262) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7379454317793297612932) (lf 15436636262) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121824421) (lf 900814494748737576) (lf 97318121824421) (lf 97318121824421)) (node (lf 52232641470535) (lf 81372987424776) (lf 52232641470535) (lf 52232641470535)) (node (lf 974935) (lf 8707583863400931000346) (lf 974935) (lf 974935))) (node (node (lf 2080579607) (lf 954870335466537012) (lf 2080579607) (lf 2080579607)) (node (lf 417811) (lf 806221308240166920) (lf 417811) (lf 417811)) (node (lf 9298154428528259072156) (lf 5903597691702104670220) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023841345) (lf 1071944679627030560) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 121506840682651) (lf 117658213859356) (lf 121506840682651) (lf 121506840682651)) (node (lf 1126004372998078618) (lf 81369229582356) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 129757741858980) (lf 1152998479011381260) (lf 129757741858980) (lf 129757741858980)) (node (lf 3408153) (lf 130857722298476) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 138555109113976) (lf 11208532131) (lf 11208532131)) (node (lf 1925325) (lf 120958292295760) (lf 1925325) (lf 1925325)) (node (lf 8657936465) (lf 8117288049742616723476) (lf 8657936465) (lf 8657936465))) (node (node (lf 918828891447050372) (lf 1008913529116033048) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 59926672416781) (lf 1144024267790204968) (lf 59926672416781) (lf 59926672416781)) (node (lf 16711868569) (lf 87970057289736) (lf 16711868569) (lf 16711868569)) (node (lf 17114816731) (lf 792718202181648410) (lf 17114816731) (lf 17114816731))) (node (node (lf 31337759285257) (lf 1135012668542779456) (lf 31337759285257) (lf 31337759285257)) (node (lf 9002839869819446395028) (lf 999873890375589896) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8265145767599913156766) (lf 9445399575458545303564) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8657838145) (lf 129753378816036) (lf 8657838145) (lf 8657838145))) (node (node (lf 14832345229) (lf 138549069316126) (lf 14832345229) (lf 14832345229)) (node (lf 864793395117523100) (lf 135800021368858) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 843817) (lf 8117234003248553295886) (lf 843817) (lf 843817)) (node (lf 3457321) (lf 8781713125362212110384) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074117765) (lf 3473789) (lf 11074117765) (lf 11074117765)) (node (lf 99517145063557) (lf 9371702679952213475356) (lf 99517145063557) (lf 99517145063557)) (node (lf 5436465223) (lf 1153042462899437660) (lf 5436465223) (lf 5436465223)) (node (lf 2056439) (lf 9932767252) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 1008892087766876188) (lf 1204243) (lf 1204243)) (node (lf 11142328850567662002214) (lf 9372062976718496792620) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6376104027) (lf 9127378952) (lf 6376104027) (lf 6376104027)) (node (lf 16980599005) (lf 8781641055673546145818) (lf 16980599005) (lf 16980599005))) (node (node (lf 10805780617) (lf 1035944471856726100) (lf 10805780617) (lf 10805780617)) (node (lf 1564823) (lf 1112485874379390988) (lf 1564823) (lf 1564823)) (node (lf 12987084341976450695200) (lf 8707583855704349605900) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162371) (lf 8191345250811324891172) (lf 3162371) (lf 3162371))) (node (node (lf 88521357615247) (lf 105564659515436) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575611) (lf 87966299349024) (lf 12953575611) (lf 12953575611)) (node (lf 16040943843) (lf 90169483231246) (lf 16040943843) (lf 16040943843)) (node (lf 3350935) (lf 1071986461069115472) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 13087653934) (lf 1122313) (lf 1122313)) (node (lf 11342766243) (lf 9298185919634883772444) (lf 11342766243) (lf 11342766243)) (node (lf 14295916691) (lf 8781280757807751200776) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 999880487445594132) (lf 8389566517) (lf 8389566517))) (node (node (lf 83417800140907063963435012) (lf 1134993976845107230) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719401) (lf 1117015866312949856) (lf 3288719401) (lf 3288719401)) (node (lf 53332555817045) (lf 1071931485487415304) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304358985967) (lf 120957017227296) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8043618171440365453450) (lf 1117018065000661092) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622761) (lf 9529876494) (lf 12416622761) (lf 12416622761)) (node (lf 15504023779) (lf 140746884644876) (lf 15504023779) (lf 15504023779)) (node (lf 3195149) (lf 655430) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627843104910) (lf 125356808634426) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575585) (lf 11811577904) (lf 12953575585) (lf 12953575585)) (node (lf 1135037413930598604) (lf 8191147080333092323342) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (node (lf 106113677910169) (lf 123159664394326) (lf 106113677910169) (lf 106113677910169)) (node (lf 178127595274244) (lf 1112510066051481648) (lf 178127595274244) (lf 178127595274244)) (node (lf 909421) (lf 6493947549655459119124) (lf 909421) (lf 909421))) (node (node (lf 122891) (lf 16913031292) (lf 122891) (lf 122891)) (node (lf 97318121808009) (lf 9371720700947792756776) (lf 97318121808009) (lf 97318121808009)) (node (lf 14967038103) (lf 8191020976244990836744) (lf 14967038103) (lf 14967038103)) (node (lf 2023639) (lf 8117306067439661121562) (lf 2023639) (lf 2023639))) (node (node (lf 10671562903) (lf 1116991672963498036) (lf 10671562903) (lf 10671562903)) (node (lf 1466515) (lf 806225706286743560) (lf 1466515) (lf 1466515)) (node (lf 53332690001951) (lf 639588118269378572) (lf 53332690001951) (lf 53332690001951)) (node (lf 8658083937) (lf 9445723845626832846880) (lf 8658083937) (lf 8658083937))) (node (node (lf 10537361549) (lf 136349911810076) (lf 10537361549) (lf 10537361549)) (node (lf 16980074677) (lf 999897533499818004) (lf 16980074677) (lf 16980074677)) (node (lf 1892455) (lf 9445723834631716569100) (lf 1892455) (lf 1892455)) (node (lf 3277083) (lf 990888681219342384) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 2483101701) (lf 2483101701)) (node (lf 29139809902627) (lf 900818891721572376) (lf 29139809902627) (lf 29139809902627)) (node (lf 1925327) (lf 135804584968272) (lf 1925327) (lf 1925327)) (node (lf 1056817) (lf 9445453623052120358932) (lf 1056817) (lf 1056817))) (node (node (lf 25840603750407) (lf 878288799225069596) (lf 25840603750407) (lf 25840603750407)) (node (lf 11879686309) (lf 9371900844932887904296) (lf 11879686309) (lf 11879686309)) (node (lf 16711852233) (lf 8707583853505326350344) (lf 16711852233) (lf 16711852233)) (node (lf 70926889607261) (lf 8781442897289941483546) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 10330428900450345598984) (lf 123158725222496) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516147) (lf 1153019920025387016) (lf 516147) (lf 516147)) (node (lf 9371950412022486253726) (lf 693631313126834188) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358969537) (lf 792723699739787300) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 52229017165851) (lf 102265856147496) (lf 52229017165851) (lf 52229017165851)) (node (lf 1135009372759752860) (lf 990890334647713818) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 8120999977) (lf 84671925010446) (lf 8120999977) (lf 8120999977)) (node (lf 3375413) (lf 130849266335814) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1543577607) (lf 3408255) (lf 1543577607) (lf 1543577607)) (node (lf 6641602578041397330052) (lf 900818891990007836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6375989319) (lf 1071986465699643500) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 140747421515796) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 1134992877333479452) (lf 10403094675) (lf 10403094675)) (node (lf 131404458762415) (lf 9372080992216517935150) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376087579) (lf 130851011411976) (lf 6376087579) (lf 6376087579)) (node (lf 141304224653533) (lf 8781713113267584204826) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269787) (lf 1144030862913814612) (lf 1269787) (lf 1269787)) (node (lf 2023575) (lf 135799081926668) (lf 2023575) (lf 2023575)) (node (lf 123710025212065) (lf 738667309400621068) (lf 123710025212065) (lf 123710025212065)) (node (lf 3318163) (lf 8707863092075386617892) (lf 3318163) (lf 3318163))) (node (node (lf 122606352326807) (lf 123156845821996) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819325103) (lf 1062947929088426016) (lf 12819325103) (lf 12819325103)) (node (lf 68726792478821) (lf 8191093037137563779086) (lf 68726792478821) (lf 68726792478821)) (node (lf 3547567) (lf 8781650099156684619868) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188972293469052934) (lf 13087752250) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11745419427) (lf 9298275991627431346204) (lf 11745419427) (lf 11745419427)) (node (lf 7852499029) (lf 5903597689503081414664) (lf 7852499029) (lf 7852499029)) (node (lf 16712114405) (lf 8707854076080038838292) (lf 16712114405) (lf 16712114405))) (node (node (lf 99516071190675) (lf 810740301231980584) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362477609) (lf 1117019164847833190) (lf 4362477609) (lf 4362477609)) (node (lf 68725718556701) (lf 1062924286098538504) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304358756543) (lf 140748226822176) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 18143888236557) (lf 1144052853146370172) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526425) (lf 999897533097164814) (lf 12953526425) (lf 12953526425)) (node (lf 8634112179769926238370) (lf 8191147079233580695564) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326221) (lf 15972810822) (lf 3326221) (lf 3326221))) (node (node (lf 18144022470681) (lf 123158187999296) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953526449) (lf 1466438) (lf 12953526449) (lf 12953526449)) (node (lf 9298226494919463764140) (lf 999877188910628878) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3211601)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 864779649745649816) (lf 139652339056726) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1646728) (lf 120958292295750) (lf 1646728) (lf 1646728)) (node (lf 909393) (lf 8707556838504631844884) (lf 909393) (lf 909393))) (node (node (lf 1269899) (lf 756688309610414104) (lf 1269899) (lf 1269899)) (node (lf 828759099802173604) (lf 7822257249148155150376) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14430150857) (lf 84671522357256) (lf 14430150857) (lf 14430150857)) (node (lf 1153058410315284664) (lf 10335338522) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10671546503) (lf 1135009370007896122) (lf 10671546503) (lf 10671546503)) (node (lf 93091568007182266614972436) (lf 738665109102297096) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 105785658228184424664186958) (lf 8781289767206029213708) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889590881) (lf 8781713116566119088160) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10805813397) (lf 98966650126366) (lf 10805813397) (lf 10805813397)) (node (lf 12953493661) (lf 1112518860265586708) (lf 12953493661) (lf 12953493661)) (node (lf 135255904018658) (lf 9445795892225754628108) (lf 135255904018658) (lf 135255904018658)) (node (lf 3522847) (lf 999895880608383024) (lf 3522847) (lf 3522847)))) (node (node (node (lf 106501) (lf 3473785) (lf 106501) (lf 106501)) (node (lf 88255274378863047984037892) (lf 9371657643955939688476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1925339) (lf 140746078945331) (lf 1925339) (lf 1925339)) (node (lf 958563) (lf 738671708118220820) (lf 958563) (lf 958563))) (node (node (lf 9961593105864873598986) (lf 878300893853155356) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 15906250925) (lf 9372080988917983051816) (lf 15906250925) (lf 15906250925)) (node (lf 15101141145) (lf 6493992579054663139336) (lf 15101141145) (lf 15101141145)) (node (lf 14020102025499227619420) (lf 1153006175592693786) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 88520954929289) (lf 136352864755832) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515699) (lf 806225706555179020) (lf 1515699) (lf 1515699)) (node (lf 53332690051105) (lf 8781343810401557757964) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224555201) (lf 8781442902787499622436) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 17044242358287) (lf 117659019165736) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362592287) (lf 1071955127940530202) (lf 4362592287) (lf 4362592287)) (node (lf 7449976939) (lf 6051252710184853962766) (lf 7449976939) (lf 7449976939)) (node (lf 3359031) (lf 1153042459476590662) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764917767) (lf 10470121500) (lf 4764917767) (lf 4764917767)) (node (lf 8412526040113556504708) (lf 1026930676673052700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989263) (lf 5460866824533992112136) (lf 6375989263) (lf 6375989263)) (node (lf 1859763) (lf 8191147083631627206676) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 878300893987373086) (lf 14161240211) (lf 14161240211)) (node (lf 855780697969049742) (lf 9150620990736868098106) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832853147) (lf 8117360100739585015816) (lf 14832853147) (lf 14832853147)) (node (lf 16980549869) (lf 8117306070738196004896) (lf 16980549869) (lf 16980549869))) (node (node (lf 85232590957988797898440714) (lf 1026943869671735392) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825639465) (lf 1112511163147206668) (lf 3825639465) (lf 3825639465)) (node (lf 17248821469) (lf 9445471633052583362572) (lf 17248821469) (lf 17248821469)) (node (lf 3358983) (lf 9445804912619148918820) (lf 3358983) (lf 3358983))) (node (node (lf 87421577519247) (lf 138550008840236) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325167) (lf 11006271524) (lf 17114325167) (lf 17114325167)) (node (lf 8389500973) (lf 96766553096206) (lf 8389500973) (lf 8389500973)) (node (lf 3260741) (lf 9445804943405474496604) (lf 3260741) (lf 3260741)))) (node (node (node (lf 110512261111943) (lf 1638595) (lf 110512261111943) (lf 110512261111943)) (node (lf 15503515783) (lf 9297942726354516951070) (lf 15503515783) (lf 15503515783)) (node (lf 14295916693) (lf 8117206978352254140424) (lf 14295916693) (lf 14295916693)) (node (lf 16980549845) (lf 8781650059574266019860) (lf 16980549845) (lf 16980549845))) (node (node (lf 117110136316053) (lf 1026927928699289640) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318457409704) (lf 9298276022413756923988) (lf 97318457409704) (lf 97318457409704)) (node (lf 12839492372788973043740) (lf 8781641045777941495816) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445881521099734106302) (lf 8191147090228696973344) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 51129237069837) (lf 123155503644696) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622809) (lf 1112473780288176148) (lf 16711622809) (lf 16711622809)) (node (lf 958565) (lf 990868890010042380) (lf 958565) (lf 958565)) (node (lf 3260687) (lf 15838576720) (lf 3260687) (lf 3260687))) (node (node (lf 53328528793625) (lf 14362935382) (lf 53328528793625) (lf 53328528793625)) (node (lf 17248559281) (lf 974928) (lf 17248559281) (lf 17248559281)) (node (lf 8523735143) (lf 1071934784022380558) (lf 8523735143) (lf 8523735143)) (lf 3391829))))) (node (node (node (node (node (lf 155655) (lf 3424599) (lf 155655) (lf 155655)) (node (lf 53330676293657) (lf 16913072252) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933327044768) (lf 14899634270) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140203773255855) (lf 8707863079980758712334) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 756688309476966532) (lf 15033983072) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 2751766537) (lf 9298194927933650157598) (lf 2751766537) (lf 2751766537)) (node (lf 134705007206549) (lf 5682263782215928414216) (lf 134705007206549) (lf 134705007206549)) (node (lf 991351) (lf 6051252716781923729434) (lf 991351) (lf 991351))) (node (node (lf 7822230220957683957892) (lf 864790093830291508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 434227) (lf 9298276032309361573990) (lf 434227) (lf 434227)) (node (lf 8265136760400524181660) (lf 8781713103371979554824) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023841401) (lf 990879885126402080) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88521223397525) (lf 102265050841116) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414197357163462682) (lf 792714901700608020) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 134706081079461) (lf 999876089399083020) (lf 134706081079461) (lf 134706081079461)) (node (lf 3277077) (lf 130856648556636) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3244397) (lf 1335443) (lf 1335443)) (node (lf 1008911880453062808) (lf 136354743648356) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1695949) (lf 129754385449030) (lf 1695949) (lf 1695949)) (node (lf 1056877) (lf 6493974571253223391252) (lf 1056877) (lf 1056877))) (node (node (lf 9887652997285959254020) (lf 954870333587488792) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1417261) (lf 1035937876733116456) (lf 1417261) (lf 1417261)) (node (lf 15101255833) (lf 8707556831907562078216) (lf 15101255833) (lf 15101255833)) (node (lf 17114833147) (lf 130852219371546) (lf 17114833147) (lf 17114833147))) (node (node (lf 13745439023113) (lf 1008911878976176192) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148056213) (lf 98415418146824) (lf 12148056213) (lf 12148056213)) (node (lf 140202833862815) (lf 8117234002149041668108) (lf 140202833862815) (lf 140202833862815)) (node (lf 8658034785) (lf 11006509092) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537312397) (lf 125354929586206) (lf 10537312397) (lf 10537312397)) (node (lf 12148121757) (lf 792718200235491354) (lf 12148121757) (lf 12148121757)) (node (lf 8121016421) (lf 81373390077966) (lf 8121016421) (lf 8121016421)) (node (lf 3359011) (lf 8781641067768174051376) (lf 3359011) (lf 3359011)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 99517413531813) (lf 8486258964412544385052) (lf 99517413531813) (lf 99517413531813)) (node (lf 14832738445) (lf 1112518865097424988) (lf 14832738445) (lf 14832738445)) (node (lf 2007267) (lf 9445471637450629873684) (lf 2007267) (lf 2007267))) (node (node (lf 927837190347636870) (lf 954848892238331932) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 15906218125) (lf 1117002670294368300) (lf 15906218125) (lf 15906218125)) (node (lf 1117010369560772760) (lf 8781388844198808289288) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17249050875) (lf 1153006175592775706) (lf 17249050875) (lf 17249050875))) (node (node (lf 101715094446217) (lf 963886881576763476) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466535) (lf 1112479277309526028) (lf 1466535) (lf 1466535)) (node (lf 53332555735073) (lf 720652911562194956) (lf 53332555735073) (lf 53332555735073)) (node (lf 1157564759124213952) (lf 1062939679261327396) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 86441664369572614550765582) (lf 138549740404776) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228243487) (lf 792721498770374688) (lf 4228243487) (lf 4228243487)) (node (lf 16040960235) (lf 8707583856803861233678) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 1071977664975962192) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134610055) (lf 13087604776) (lf 10134610055) (lf 10134610055)) (node (lf 3154436131) (lf 8265105201110486532124) (lf 3154436131) (lf 3154436131)) (node (lf 184724396580942) (lf 8117197971152999383048) (lf 184724396580942) (lf 184724396580942)) (node (lf 8121131061) (lf 1071938082557181972) (lf 8121131061) (lf 8121131061))) (node (node (lf 46731190542357) (lf 963857191004717086) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 1035944475950366804) (lf 1450033) (lf 1450033)) (node (lf 16846119067) (lf 990866690986786824) (lf 16846119067) (lf 16846119067)) (node (lf 70927023726687) (lf 96767761055776) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6862900449933387776138) (lf 1135030264486920288) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639529) (lf 1153057303689166860) (lf 8120639529) (lf 8120639529)) (node (lf 1859683) (lf 122055186694156) (lf 1859683) (lf 1859683)) (node (lf 3227913) (lf 129754184122416) (lf 3227913) (lf 3227913))) (node (node (lf 7010483411371519295630) (lf 13423296570) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11806492703664705568816) (lf 135800692539428) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 139104127590605) (lf 792711604440793102) (lf 139104127590605) (lf 139104127590605)) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 1106053) (lf 1106053)) (node (lf 10625756967207516225564) (lf 136353669906516) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 21743960068) (lf 15973376110) (lf 21743960068) (lf 21743960068)) (node (lf 1144045712696787118) (lf 5903651739295679725588) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 900812294652502150) (lf 16644137080) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 92919941079177) (lf 7822194198753371848744) (lf 92919941079177) (lf 92919941079177)) (node (lf 12618104422856248672278) (lf 6493920521460625080328) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2040055) (lf 90170288537626) (lf 2040055) (lf 2040055))) (node (node (lf 5838675991) (lf 963869285632622644) (lf 5838675991) (lf 5838675991)) (node (lf 1482931) (lf 1112466082901360648) (lf 1482931) (lf 1482931)) (node (lf 9298167940976408625308) (lf 78074720927756) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8658083961) (lf 8191345248612301635616) (lf 8658083961) (lf 8658083961))) (node (node (lf 86322065875085) (lf 123155772080156) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953542837) (lf 98416223453204) (lf 12953542837) (lf 12953542837)) (node (lf 134155788370084) (lf 8191345237617185357836) (lf 134155788370084) (lf 134155788370084)) (node (lf 3490073) (lf 140753327095916) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 139654620758136) (lf 15235063971) (lf 15235063971)) (node (lf 1679499) (lf 135804450734160) (lf 1679499) (lf 1679499)) (node (lf 8657936433) (lf 8191075026037589147668) (lf 8657936433) (lf 8657936433))) (node (node (lf 918828892453707914) (lf 1116976279800709144) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 59926403915789) (lf 8486457129393218813992) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101239497) (lf 720650712538939400) (lf 15101239497) (lf 15101239497)) (node (lf 17114816699) (lf 8117360110635189665818) (lf 17114816699) (lf 17114816699))) (node (node (lf 31338296188937) (lf 1144019867797536832) (lf 31338296188937) (lf 31338296188937)) (node (lf 466995) (lf 999897532694511624) (lf 466995) (lf 466995)) (node (lf 9371954918371161194654) (lf 5903651734897633214476) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304359002337) (lf 130852890460196) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8117288054694580748428) (lf 139648580960286) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1135012671697354924) (lf 84667764465690) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 8121016361) (lf 8191020979543525720078) (lf 8121016361) (lf 8121016361)) (node (lf 3375405) (lf 120952453726278) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (node (lf 125906229469349) (lf 9150359765465805717532) (lf 125906229469349) (lf 125906229469349)) (node (lf 6376005711) (lf 1153057309057876060) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 122055723565076) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 1008913529384468508) (lf 1812111379) (lf 1812111379)) (node (lf 97318524477583) (lf 9372080991117006307372) (lf 97318524477583) (lf 97318524477583)) (node (lf 6241869907) (lf 9127460872) (lf 6241869907) (lf 6241869907)) (node (lf 141304224719085) (lf 9445723842328297963546) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12416458905) (lf 1117009265149542484) (lf 12416458905) (lf 12416458905)) (node (lf 2023615) (lf 98415686500364) (lf 2023615) (lf 2023615)) (node (lf 12987084341976450596896) (lf 8781370831999322030092) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3195139) (lf 8707854084876131860516) (lf 3195139) (lf 3195139))) (node (node (lf 105014166282395) (lf 13423181868) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575599) (lf 98417028759584) (lf 12953575599) (lf 12953575599)) (node (lf 16846282987) (lf 6493992582353198022670) (lf 16846282987) (lf 16846282987)) (node (lf 3408193) (lf 1153051255569743952) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188963496369373188) (lf 12080734260) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11745435815) (lf 9150620974244193681436) (lf 11745435815) (lf 11745435815)) (node (lf 14430134419) (lf 9445363544462503018504) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 1062930883168305172) (lf 7852564565) (lf 7852564565))) (node (node (lf 83418980732527781374738436) (lf 1144001176099864606) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362477615) (lf 1035953272043389028) (lf 4362477615) (lf 4362477615)) (node (lf 68725987057749) (lf 1152996279988043784) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304358985951) (lf 122056528871456) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 8043618172539877081226) (lf 1135032459752079460) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622745) (lf 12013649934) (lf 12416622745) (lf 12416622745)) (node (lf 15772459235) (lf 792710504929165324) (lf 15772459235) (lf 15772459235)) (node (lf 3244301) (lf 14764703814) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627843072142) (lf 136351925076026) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17248559295) (lf 12013928496) (lf 17248559295) (lf 17248559295)) (node (lf 1135037413930598572) (lf 8707655914397899292686) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 123708011454623) (lf 125358687682646) (lf 123708011454623) (lf 123708011454623)) (node (lf 1468229559387799623) (lf 5369282611) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 7449976913) (lf 693635711844433940) (lf 7449976913) (lf 7449976913))) (node (node (lf 221195) (lf 17046790270) (lf 221195) (lf 221195)) (node (lf 101716168319113) (lf 7822203205952626606120) (lf 101716168319113) (lf 101716168319113)) (node (lf 122609976631447) (lf 8707529810309797806088) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872528070710259515448) (lf 8707601877799440515098) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268893319) (lf 1135006071473012788) (lf 10268893319) (lf 10268893319)) (node (lf 1482805) (lf 693629112828510216) (lf 1482805) (lf 1482805)) (node (lf 53332689936415) (lf 8117206980551277395980) (lf 53332689936415) (lf 53332689936415)) (node (lf 8658083905) (lf 8707863089876363362336) (lf 8658083905) (lf 8658083905))) (node (node (lf 121506572230797) (lf 138548935098396) (lf 121506572230797) (lf 121506572230797)) (node (lf 12550774941) (lf 1062930883168067604) (lf 12550774941) (lf 12550774941)) (node (lf 7449927751) (lf 8707863078881247084556) (lf 7449927751) (lf 7449927751)) (node (lf 3359007) (lf 999895880608301104) (lf 3359007) (lf 3359007)))) (node (node (node (lf 73733) (lf 3408249) (lf 73733) (lf 73733)) (node (lf 55528357437477) (lf 1008916277895102488) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695883) (lf 129754385449040) (lf 1695883) (lf 1695883)) (node (lf 663601) (lf 90169885884436) (lf 663601) (lf 663601))) (node (node (lf 9961448981879698046982) (lf 756690508633669660) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318390243469) (lf 8486529186987256873000) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295834777) (lf 8781370829800298774536) (lf 14295834777) (lf 14295834777)) (node (lf 70926889558109) (lf 84667764621338) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10330428900450345582600) (lf 123158725681248) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 417831) (lf 1153057303420731400) (lf 417831) (lf 417831)) (node (lf 1843297) (lf 693631313797922828) (lf 1843297) (lf 1843297)) (node (lf 141304358772929) (lf 8117360116132747804708) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 18144022421519) (lf 105564391079976) (lf 18144022421519) (lf 18144022421519)) (node (lf 1135012671294636188) (lf 999897533902471194) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 991273) (lf 6493947546356924235790) (lf 991273) (lf 991273)) (node (lf 3391797) (lf 140746078945350) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113757855906) (lf 900822190524940316) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7449731143) (lf 1112519965682810988) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 792714902975676436) (lf 2056403) (lf 2056403))) (node (node (lf 14161191059) (lf 1135014318951071772) (lf 14161191059) (lf 14161191059)) (node (lf 131403519221903) (lf 1008916279774150708) (lf 131403519221903) (lf 131403519221903)) (node (lf 14967087323) (lf 140746616209416) (lf 14967087323) (lf 14967087323)) (node (lf 17249050861) (lf 9445795899922336022554) (lf 17249050861) (lf 17249050861))) (node (node (lf 32437673631771) (lf 1008923973604081750) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361316282518) (lf 990890333708189708) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 17248821471) (lf 738667310071709708) (lf 17248821471) (lf 17248821471)) (node (lf 3326211) (lf 8781650068370359042084) (lf 3326211) (lf 3326211))) (node (node (lf 105014166282383) (lf 125355869110316) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325087) (lf 1112518861070893088) (lf 12819325087) (lf 12819325087)) (node (lf 59930565189677) (lf 8707601871202370748430) (lf 59930565189677) (lf 59930565189677)) (node (lf 3178821) (lf 9445732885811436437596) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1188972293469052932) (lf 12886040640) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 15503515811) (lf 9372080982320913285148) (lf 15503515811) (lf 15503515811)) (node (lf 6241820693) (lf 78074452492296) (lf 6241820693) (lf 6241820693)) (node (lf 16712114389) (lf 8781641052375011262484) (lf 16712114389) (lf 16712114389))) (node (node (lf 99516339658901) (lf 864783496760524840) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783081) (lf 1135043458961997944) (lf 106114751783081) (lf 106114751783081)) (node (lf 12839492374438441861204) (lf 1152996279988125704) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 140204578824415) (lf 792721500045443104) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 51129505521691) (lf 1144052856904466556) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711688377) (lf 1071955127135223822) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 8707655913298387664908) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 17180917830) (lf 3162383) (lf 3162383))) (node (node (lf 35736342749213) (lf 136352327729216) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953526433) (lf 2023494) (lf 12953526433) (lf 12953526433)) (node (lf 1135037413527748780) (lf 1152999578522927118) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3244369)))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (node (lf 1008894837821505688) (lf 126458870415456) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 745551) (lf 135804450734150) (lf 745551) (lf 745551)) (node (lf 909361) (lf 8781343814799604269076) (lf 909361) (lf 909361))) (node (node (lf 1155085) (lf 810731505138958360) (lf 1155085) (lf 1155085)) (node (lf 792726454291169416) (lf 9297996775047603634216) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16711868629) (lf 6493947543058389352456) (lf 16711868629) (lf 16711868629)) (node (lf 8523849851) (lf 10335420442) (lf 8523849851) (lf 8523849851))) (node (node (lf 14429708439) (lf 1135014320964337722) (lf 14429708439) (lf 14429708439)) (node (lf 11363716796102272647188) (lf 12013600776) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 105784551419033653416149022) (lf 9445372553860781031436) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889590849) (lf 9445795903220870905888) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 121506840682645) (lf 13423067166) (lf 121506840682645) (lf 121506840682645)) (node (lf 16980123829) (lf 1153019920830693396) (lf 16980123829) (lf 16980123829)) (node (lf 1108016365720846502) (lf 9445804899425009385484) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178785) (lf 1062946276331094064) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 6346436651858344083484) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1794187) (lf 140754065293392) (lf 1794187) (lf 1794187)) (node (lf 1007699) (lf 8117306064141126238228) (lf 1007699) (lf 1007699))) (node (node (lf 96217938911367) (lf 878304192388087836) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304007577741) (lf 9150422824656682041388) (lf 130304007577741) (lf 130304007577741)) (node (lf 16711950489) (lf 738665111048454152) (lf 16711950489) (lf 16711950489)) (node (lf 14020102025499227553884) (lf 990876586591518746) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10805780631) (lf 138551888011388) (lf 10805780631) (lf 10805780631)) (node (lf 1564857) (lf 1112470481216372748) (lf 1564857) (lf 1564857)) (node (lf 70925010329681) (lf 9445426597056309575692) (lf 70925010329681) (lf 70925010329681)) (node (lf 141303956119745) (lf 90165322760228) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 34636696870927) (lf 123156577386536) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523358271) (lf 1112519960179884058) (lf 8523358271) (lf 8523358271)) (node (lf 7315742819) (lf 87970459942926) (lf 7315742819) (lf 7315742819)) (node (lf 3424567) (lf 1071978764487606342) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79187223900077411688054791) (lf 13087506460) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8412526040113757855876) (lf 1035937875927810076) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7449731087) (lf 5682227753418909384712) (lf 7449731087) (lf 7449731087)) (node (lf 9224480056518695862450) (lf 8707655917696434176020) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7748434236364146507923) (lf 864777999202385950) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1071961176731410598) (lf 9298276008120105762874) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967070931) (lf 8191147077034557440008) (lf 14967070931) (lf 14967070931)) (node (lf 16980549853) (lf 8191093047033168429088) (lf 16980549853) (lf 16980549853))) (node (node (lf 85232590957989897410068490) (lf 1026943873429831776) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3825639449) (lf 1062947927746248716) (lf 3825639449) (lf 3825639449)) (node (lf 15101304993) (lf 96766418878476) (lf 15101304993) (lf 15101304993)) (node (lf 3383707) (lf 11811733552) (lf 3383707) (lf 3383707))) (node (node (lf 105014032031887) (lf 139649520484396) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325151) (lf 12013830180) (lf 17114325151) (lf 17114325151)) (node (lf 68726792429613) (lf 9530032142) (lf 68726792429613) (lf 68726792429613)) (node (lf 3293509) (lf 8781713150650979549278) (lf 3293509) (lf 3293509)))) (node (node (node (lf 92919001325701) (lf 14228217940) (lf 92919001325701) (lf 92919001325701)) (node (lf 1384489) (lf 9150539910550412492830) (lf 1384489) (lf 1384489)) (node (lf 121510330785941) (lf 8190993954647226564616) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549813) (lf 9445732846229017837588) (lf 16980549813) (lf 16980549813))) (node (node (lf 6641530511650192507012) (lf 1116999921246863400) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105564995961004) (lf 9372062998708729348180) (lf 105564995961004) (lf 105564995961004)) (node (lf 12839492374438441811996) (lf 9445723832432693313544) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445881521099733975230) (lf 8707655924293503942688) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 18143888187405) (lf 86871887822876) (lf 18143888187405) (lf 18143888187405)) (node (lf 9150449853405299277976) (lf 806232304161914900) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 827429) (lf 999876089399001100) (lf 827429) (lf 827429)) (node (lf 3326223) (lf 15972810832) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293663) (lf 15034024032) (lf 53330676293663) (lf 53330676293663)) (node (lf 17248559265) (lf 2023504) (lf 17248559265) (lf 17248559265)) (node (lf 7449927727) (lf 8191345238716696985614) (lf 7449927727) (lf 7449927727)) (lf 3424597))))) (node (node (node (node (node (lf 286727) (lf 3539287) (lf 286727) (lf 286727)) (node (lf 10625612834976808796184) (lf 17047289982) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1728707) (lf 15839158380) (lf 1728707) (lf 1728707)) (node (lf 1144045712696983758) (lf 9445732842930482954254) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 900803497552822404) (lf 15301959780) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288670217) (lf 9372080983420424912926) (lf 3288670217) (lf 3288670217)) (node (lf 1098999269653364884) (lf 5903624711100845686792) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1040503) (lf 87971265249306) (lf 1040503) (lf 1040503))) (node (node (lf 7822230220957885309060) (lf 109963243511860) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 483379) (lf 9372081023002843512934) (lf 483379) (lf 483379)) (node (lf 9298167940976811344028) (lf 9445795890026731372552) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658083965) (lf 999887084515360800) (lf 8658083965) (lf 8658083965))) (node (node (lf 88521223397517) (lf 13423050780) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325083) (lf 81368558493716) (lf 12819325083) (lf 12819325083)) (node (lf 134156258156770) (lf 1062926485121794060) (lf 134156258156770) (lf 134156258156770)) (node (lf 3326229) (lf 140752253354076) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 138553766936676) (lf 1335331) (lf 1335331)) (node (lf 1679555) (lf 140749501890630) (lf 1679555) (lf 1679555)) (node (lf 893009) (lf 720657308937617428) (lf 893009) (lf 893009))) (node (node (lf 774704907278172292) (lf 963853892469833752) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941055082509) (lf 1117002670025932840) (lf 26941055082509) (lf 26941055082509)) (node (lf 16711868617) (lf 8781343808202534502408) (lf 16711868617) (lf 16711868617)) (node (lf 16980599019) (lf 140747824168986) (lf 16980599019) (lf 16980599019))) (node (node (lf 18143619768329) (lf 1026926277485690944) (lf 18143619768329) (lf 18143619768329)) (node (lf 16443154597) (lf 135798813491208) (lf 16443154597) (lf 16443154597)) (node (lf 140202699579551) (lf 8191020978444014092300) (lf 140202699579551) (lf 140202699579551)) (node (lf 8658034753) (lf 120957285662756) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506572181645) (lf 126454441230366) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980025501) (lf 84667093377050) (lf 16980025501) (lf 16980025501)) (node (lf 6913040425) (lf 6493920524759159963662) (lf 6913040425) (lf 6913040425)) (node (lf 3457315) (lf 8707863098672456384560) (lf 3457315) (lf 3457315)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552453) (lf 9150341751067296202780) (lf 95119098552453) (lf 95119098552453)) (node (lf 15906480269) (lf 1071977669606621276) (lf 15906480269) (lf 15906480269)) (node (lf 2007251) (lf 96766955749396) (lf 2007251) (lf 2007251))) (node (node (lf 927837191354310794) (lf 954870333855924252) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1433647) (lf 1135017068803883052) (lf 1433647) (lf 1433647)) (node (lf 1117015867253129368) (lf 9445471630853560107016) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 139105067180253) (lf 8191345245313766752282) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10268876937) (lf 1008922874092453972) (lf 10268876937) (lf 10268876937)) (node (lf 1466519) (lf 12013633548) (lf 1466519) (lf 1466519)) (node (lf 70925010313249) (lf 8117288045344570212364) (lf 70925010313249) (lf 70925010313249)) (node (lf 1157564758855778496) (lf 1071946878650286116) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 86441664369572064459407374) (lf 139649252048936) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 87965628260384) (lf 8523341871) (lf 8523341871)) (node (lf 15906726115) (lf 8781370833098833657870) (lf 15906726115) (lf 15906726115)) (node (lf 3440955) (lf 1062971565098647632) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208351879) (lf 11543863340) (lf 11208351879) (lf 11208351879)) (node (lf 6912532515) (lf 9371909845535072895004) (lf 6912532515) (lf 6912532515)) (node (lf 5839167571) (lf 8190984947447971807240) (lf 5839167571) (lf 5839167571)) (node (lf 8389566565) (lf 1153002877057810452) (lf 8389566565) (lf 8389566565))) (node (node (lf 46732801155093) (lf 1008893187278503966) (lf 46732801155093) (lf 46732801155093)) (node (lf 26941189365801) (lf 1117009269243183188) (lf 26941189365801) (lf 26941189365801)) (node (lf 9224371956933029675162) (lf 999873890375745544) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138711704186634747966) (lf 10737991712) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8043492070650799079562) (lf 1144037459983581280) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120639513) (lf 806225706689396750) (lf 8120639513) (lf 8120639513)) (node (lf 6913040483) (lf 129751768203276) (lf 6913040483) (lf 6913040483)) (node (lf 3326217) (lf 130853695766576) (lf 3326217) (lf 3326217))) (node (node (lf 8191075032088930599054) (lf 116560715481146) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11806492703664705568800) (lf 1112519960850972708) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 139104127590573) (lf 792711605111881742) (lf 139104127590573) (lf 139104127590573)) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3342685) (lf 1138821) (lf 1138821)) (node (lf 10625756967207516225560) (lf 138552693194836) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 21744091140) (lf 16577839214) (lf 21744091140) (lf 21744091140)) (node (lf 1144045712428351662) (lf 6051225691885624573972) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 900812294652502148) (lf 16644595832) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 97318121824393) (lf 7895981175048344272936) (lf 97318121824393) (lf 97318121824393)) (node (lf 14967038163) (lf 666607517010395144) (lf 14967038163) (lf 14967038163)) (node (lf 2089207) (lf 738675005982015514) (lf 2089207) (lf 2089207))) (node (node (lf 5838725143) (lf 1008905281906409524) (lf 5838725143) (lf 5838725143)) (node (lf 1532083) (lf 1112467182413004808) (lf 1532083) (lf 1532083)) (node (lf 1826911) (lf 6493893502061884063756) (lf 1826911) (lf 1826911)) (node (lf 70927023808609) (lf 8707854082677108604960) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10537361557) (lf 125354795368476) (lf 10537361557) (lf 10537361557)) (node (lf 12953542829) (lf 135799618797588) (lf 12953542829) (lf 12953542829)) (node (lf 1099008066820260004) (lf 8707854071681992327180) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162395) (lf 140753461313646) (lf 3162395) (lf 3162395)))) (node (node (node (lf 872488965) (lf 3473779) (lf 872488965) (lf 872488965)) (node (lf 1017911383462019235) (lf 900805697581842456) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1695939) (lf 122052099571763) (lf 1695939) (lf 1695939)) (node (lf 7315529777) (lf 8707583860102396117012) (lf 7315529777) (lf 7315529777))) (node (node (lf 7527046286980775231620) (lf 1134990678310223896) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351139265060642852) (lf 9150539916047970631720) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 16711950549) (lf 8117288043145546956808) (lf 16711950549) (lf 16711950549)) (node (lf 9372081034554964132026) (lf 8191147086930162090010) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10330428900450345598996) (lf 116561655455828) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516153) (lf 1062947927477813256) (lf 516153) (lf 516153)) (node (lf 9371954918371161129118) (lf 84671790792716) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304359002305) (lf 140748495257636) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1302559) (lf 94569274638376) (lf 1302559) (lf 1302559)) (node (lf 1135012671697354908) (lf 98416626106394) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 991333) (lf 8707529813608332689422) (lf 991333) (lf 991333)) (node (lf 3457325) (lf 122052099571782) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 125905424130181) (lf 9150368772665060474908) (lf 125905424130181) (lf 125905424130181)) (node (lf 7449747535) (lf 1062971569863491678) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 129752305074196) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 1116978478823964700) (lf 1812127763) (lf 1812127763)) (node (lf 131403519221927) (lf 9150539919346505515054) (lf 131403519221927) (lf 131403519221927)) (node (lf 8255152219) (lf 120955406614536) (lf 8255152219) (lf 8255152219)) (node (lf 141304224719069) (lf 8707863086577828479002) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12416393353) (lf 1135023663659057236) (lf 12416393353) (lf 12416393353)) (node (lf 1368215) (lf 135799081844748) (lf 1368215) (lf 1368215)) (node (lf 15101321437) (lf 9445453618654073847820) (lf 15101321437) (lf 15101321437)) (node (lf 3227907) (lf 8781641061171104284708) (lf 3227907) (lf 3227907))) (node (node (lf 122606352326811) (lf 116559775957036) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575583) (lf 1112510064977739808) (lf 12953575583) (lf 12953575583)) (node (lf 1941613) (lf 738668409583337486) (lf 1941613) (lf 1941613)) (node (lf 3440961) (lf 1153052355081388112) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188972292462395396) (lf 13087703092) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11342766215) (lf 9298194926834138529820) (lf 11342766215) (lf 11342766215)) (node (lf 8043744303020015894674) (lf 5460875831733246869512) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852433461) (lf 1071938082557263892) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980840616371454885892) (lf 774711504212951080) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288703017) (lf 1117018065336205412) (lf 3288703017) (lf 3288703017)) (node (lf 53332555767837) (lf 990866690986868744) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304358887647) (lf 129753110380576) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1286173) (lf 1135043458626453624) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 98415820718094) (lf 16711622837) (lf 16711622837)) (node (lf 15369789603) (lf 792710505600253964) (lf 15369789603) (lf 15369789603)) (node (lf 3260685) (lf 14898937926) (lf 3260685) (lf 3260685))) (node (node (lf 8191210140077751713934) (lf 138550948364346) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691323553) (lf 16577331248) (lf 106115691323553) (lf 106115691323553)) (node (lf 1067481769849749676) (lf 8781442890692871716878) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3244363)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 123708011454621) (lf 136353804124246) (lf 123708011454621) (lf 123708011454621)) (node (lf 1468220762757849094) (lf 12013142086) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 7449976881) (lf 8117261028144852451348) (lf 7449976881) (lf 7449976881))) (node (node (lf 1155211) (lf 17047249022) (lf 1155211) (lf 1155211)) (node (lf 101716705222793) (lf 9297942731852075089960) (lf 101716705222793) (lf 101716705222793)) (node (lf 1108007568553951382) (lf 8781316786604770230280) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249018101) (lf 9445471640749164757018) (lf 17249018101) (lf 17249018101))) (node (node (lf 10671546515) (lf 1144013270727770164) (lf 10671546515) (lf 10671546515)) (node (lf 11363716797751741530148) (lf 806229004821676040) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 69825498701855) (lf 8190993956846249820172) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023611969) (lf 8781650066171335786528) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 14832345243) (lf 94568603549726) (lf 14832345243) (lf 14832345243)) (node (lf 16980074669) (lf 1062947928283119636) (lf 16980074669) (lf 16980074669)) (node (lf 6912794663) (lf 9445732841830971326476) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 1062946276331012144) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 55528894308389) (lf 7895918118056491204636) (lf 55528894308389) (lf 55528894308389)) (node (lf 1794243) (lf 135805524607056) (lf 1794243) (lf 1794243)) (node (lf 8657707057) (lf 6493992585651732906004) (lf 8657707057) (lf 8657707057))) (node (node (lf 9961593097067773902854) (lf 878294296783290396) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 130304007577765) (lf 9150611973642008690728) (lf 130304007577765) (lf 130304007577765)) (node (lf 16711852185) (lf 9445453616455050592264) (lf 16711852185) (lf 16711852185)) (node (lf 70926889492573) (lf 990876586591436826) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 84122774184073) (lf 125357748478052) (lf 84122774184073) (lf 84122774184073)) (node (lf 417815) (lf 806222408020246540) (lf 417815) (lf 417815)) (node (lf 53332690051153) (lf 8117261023746805940236) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224751841) (lf 8191147092427720228900) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 34636831121423) (lf 13423149096) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362592315) (lf 1112511164086730778) (lf 4362592315) (lf 4362592315)) (node (lf 1621361843396968488) (lf 693632413309550606) (lf 1621361843396968488) (lf 1621361843396968488)) (node (lf 3424565) (lf 999920069864292422) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764803079) (lf 10201686040) (lf 4764803079) (lf 4764803079)) (node (lf 8412490009117514285188) (lf 9150422815860589019164) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302181903) (lf 1153057310265835630) (lf 5302181903) (lf 5302181903)) (node (lf 2056371) (lf 792714903646765076) (lf 2056371) (lf 2056371))) (node (node (lf 10403111059) (lf 1144000076588236828) (lf 10403111059) (lf 10403111059)) (node (lf 131403384938639) (lf 9150539925943575281722) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832853203) (lf 792708305905909768) (lf 14832853203) (lf 14832853203)) (node (lf 17249050845) (lf 90170691190816) (lf 17249050845) (lf 17249050845))) (node (node (lf 85232590831888008332066826) (lf 1135024763170685014) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515577) (lf 1112510063635562508) (lf 1515577) (lf 1515577)) (node (lf 15101321377) (lf 8117306059743079727116) (lf 15101321377) (lf 15101321377)) (node (lf 3416479) (lf 8781713118765142343716) (lf 3416479) (lf 3416479))) (node (node (lf 122606352326799) (lf 126455380754476) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325179) (lf 1112519960582537248) (lf 17114325179) (lf 17114325179)) (node (lf 68726792478765) (lf 8781388847497343172622) (lf 68726792478765) (lf 68726792478765)) (node (lf 3195205) (lf 8781713149551467921500) (lf 3195205) (lf 3195205)))) (node (node (node (lf 92919001325703) (lf 13087801408) (lf 92919001325703) (lf 92919001325703)) (node (lf 11745419399) (lf 900812295054360606) (lf 11745419399) (lf 11745419399)) (node (lf 12544308438262509879316) (lf 6493893499862860808200) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114357) (lf 9445723839029763080212) (lf 16712114357) (lf 16712114357))) (node (node (lf 117108525703317) (lf 109962438205480) (lf 117108525703317) (lf 117108525703317)) (node (lf 864788446912544936) (lf 8486511196778003169364) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839366271999406669852) (lf 8191345235418162102280) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 140203773386943) (lf 792721500716531744) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15944730714125) (lf 94568200896536) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416524441) (lf 1153019920428040206) (lf 12416524441) (lf 12416524441)) (node (lf 827491) (lf 8781442889593360089100) (lf 827491) (lf 827491)) (node (lf 3211535) (lf 14764703824) (lf 3211535) (lf 3211535))) (node (node (lf 53328528793629) (lf 138551351017536) (lf 53328528793629) (lf 53328528793629)) (node (lf 17248559289) (lf 655411) (lf 17248559289) (lf 17248559289)) (node (lf 1957999) (lf 990869989521752078) (lf 1957999) (lf 1957999)) (lf 3260753)))) (node (node (node (node (lf 1204363) (lf 3359079) (lf 1204363) (lf 1204363)) (node (lf 8265006124671624773784) (lf 136354475212896) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 647179) (lf 122052099489843) (lf 647179) (lf 647179)) (node (lf 8657952849) (lf 9445426601454356086804) (lf 8657952849) (lf 8657952849))) (node (node (lf 1206980094170578948) (lf 878300893584719896) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 828755251310133384) (lf 954873083440300072) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14430150809) (lf 693629114774667272) (lf 14430150809) (lf 14430150809)) (node (lf 8389615675) (lf 120956614574106) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 109964048818240) (lf 14429642887) (lf 14429642887)) (node (lf 12416622757) (lf 16577003528) (lf 12416622757) (lf 12416622757)) (node (lf 105785658228184424664121374) (lf 5682263784414951669772) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8658067553) (lf 9445804910420125663264) (lf 8658067553) (lf 8658067553))) (node (node (lf 10805813389) (lf 116558836432926) (lf 10805813389) (lf 10805813389)) (node (lf 12953428125) (lf 1112477079225761818) (lf 12953428125) (lf 12953428125)) (node (lf 135255434215590) (lf 5682263785514463297550) (lf 135255434215590) (lf 135255434215590)) (node (lf 3211553) (lf 1071953475720052784) (lf 3211553) (lf 3211553)))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 6420223628153316507676) (lf 99517145063587) (lf 99517145063587)) (node (lf 1925259) (lf 999920075568562268) (lf 1925259) (lf 1925259)) (node (lf 111830139851395718072385586) (lf 8191093040436098662420) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 113811198828687) (lf 864776899690758172) (lf 113811198828687) (lf 113811198828687)) (node (lf 11611185293) (lf 9371783753541599313964) (lf 11611185293) (lf 11611185293)) (node (lf 16711753881) (lf 8117306057544056471560) (lf 16711753881) (lf 16711753881)) (node (lf 14020088513050675347548) (lf 999883785980477466) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10268893321) (lf 138551888470140) (lf 10268893321) (lf 10268893321)) (node (lf 1515687) (lf 806229005090111500) (lf 1515687) (lf 1515687)) (node (lf 53332689952801) (lf 6051252709085342334988) (lf 53332689952801) (lf 53332689952801)) (node (lf 1157564759124410592) (lf 990882084149575716) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 52228882915343) (lf 125355600674856) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 10737836064) (lf 4228341807) (lf 4228341807)) (node (lf 7449960547) (lf 6493974567954688507918) (lf 7449960547) (lf 7449960547)) (node (lf 3473719) (lf 1153043558988234822) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9597689991) (lf 10604339230) (lf 9597689991) (lf 9597689991)) (node (lf 1368103) (lf 1117002669220626460) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 76974940848136) (lf 16040845519) (lf 16040845519)) (node (lf 2007157) (lf 8781442893991406600212) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 109961767116830) (lf 1220629) (lf 1220629)) (node (lf 1071953480082833550) (lf 9150593972437638709312) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16846151899) (lf 8707655911099364409352) (lf 16846151899) (lf 16846151899)) (node (lf 16980484317) (lf 8707601881097975398432) (lf 16980484317) (lf 16980484317))) (node (node (lf 102815008792731) (lf 1117015862219309152) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639541) (lf 1112518859728715788) (lf 8120639541) (lf 8120639541)) (node (lf 141302345474209) (lf 9395814412) (lf 141302345474209) (lf 141302345474209)) (node (lf 3424519) (lf 11811815472) (lf 3424519) (lf 3424519))) (node (node (lf 122606218076303) (lf 105564793733166) (lf 122606218076303) (lf 122606218076303)) (node (lf 1581121) (lf 98417297113124) (lf 1581121) (lf 1581121)) (node (lf 13429788191944845590572) (lf 9530114062) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3342661) (lf 9445804944504986124382) (lf 3342661) (lf 3342661)))) (node (node (node (lf 110511187370117) (lf 14228676692) (lf 110511187370117) (lf 110511187370117)) (node (lf 2751782921) (lf 9298113863140357341214) (lf 2751782921) (lf 2751782921)) (node (lf 16443482325) (lf 8707502788712033533960) (lf 16443482325) (lf 16443482325)) (node (lf 16443547861) (lf 8781713109969049321492) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822122132367603810436) (lf 783720902490964012) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105564995961000) (lf 9372081013107238862932) (lf 105564995961000) (lf 105564995961000)) (node (lf 139103322218709) (lf 8707863076682223829000) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445881518900173848766) (lf 87966299504672) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 51129505521685) (lf 92369446043676) (lf 51129505521685) (lf 51129505521685)) (node (lf 1531963) (lf 1112477078823108628) (lf 1531963) (lf 1531963)) (node (lf 7315693605) (lf 1071933684510670860) (lf 7315693605) (lf 7315693605)) (node (lf 3178773) (lf 17180917840) (lf 3178773) (lf 3178773))) (node (node (lf 35736342732825) (lf 15302459492) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288670369) (lf 14764703795) (lf 106115288670369) (lf 106115288670369)) (node (lf 8523735087) (lf 8707854072781503954958) (lf 8523735087) (lf 8523735087)) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p28261 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x229a44dc01f001e03fc1d38102907b007c00780ff013602640f388bf1242228445488dc8f570f840f7801f001e1a3c3d586a5113615742a7850109fe149481880ff107a1c9c45f8921114222a60f980e51075226e0f783e10f5622a42ab872711c223d444d801f001e0e8c1ce88b511e603f43dd48e18b6a07ba457c09b012e06b445f81f306360d5a41bc909106e22e2454c6a50d1e40c42da872711e920f639388dc9077026c04c8da11c5a06fc70647ab8f5607ba41bc0e506ad149604d80990a4a079a415c09b10030c3c356838a8f9f039c46284ad11811eee07183568f67043408588e48f571c64448475d8f9e1ace41c883687c307bc2da83e103dd09fe085827e8cbf411441e43e18e4a23e21a5c7ab105220ea0f5c3cf03c9079e0f3834b03d50c6e18d818306b705e469643578136025c1ad8356876f1dac420879e86af026c04b835686b7412c8264357a096385a18dc09b012e351c71581771d1107be0f7888c862f021420d41ef83de0c5c11b890f0d1a0c6c34d83750e56241218dc6710e3e245218bc2370972241a131c68d0ce6229c19f869a846f1a3433b836f0d3507be346886304c61a6c33981ef097216c449b41ef80420c54007868d04c61a6c33982590cea19c432f886303de0d5c11b871f129d08de43181ef0d1a098c34d865f0ce619c433a8021062a003c12c8357062e190c11b871f12d908de216843d0a0612243468237097e24f4384894107a2418211bc23706b60c5400f800f02060c6c38f88ae86370c14345810d01ce0c6c71e87b30a721d741db4357885a10f4281800f06b60c54182868b003e251c4ad896308ce08dc49984bf020622a4073831b1c7a1ecc35985770eb10c5e1ad83050d160d5c3dd894712b608dc18b87b50eae1e2c49984bf20820434073812f02620f8413f47bb86ae0d6c391892f12da08dc3dd9041097e24f23ddc305021a039c102831b11c204ba1abc42d087a140c0078315003e24844928927125608dc276891f097e040c82080e71c79098e43c835704c51d663ae882b0c7d0ede4008fec86af01ac20d426383de21e425984b906f60dd4431835b0d1a240c832833f067a0cec1ad83050d16026c0868759128e098c1ab892f0e2e04cc4a987890d4a1d741c587bb12320edc19c4759821a0c1433780e70eb204c2481c68b1242249445084670cde039c08681310f121e2c3ae875710021fec7f6853908ed2386451878a914f15ac2cf47cd8f9a228e42387b48f1b1ab437e435786820cf404d809903e207e40f288e084c7098c130894b12061684301871512a509fe1ad8305050a09fc7ff831a83df07bc251890c83df1a343c6869b06ea07bc25389230e5625520f7c68d0f1a1a6c1ab88a712661a3434d837b09820dd41a0833d03de1a3434d8375123e1a3434d833d0e2e24c41bd88a2903f214440f49318216250435286fd0a4e237a0f7c09b013241040858931125623ac38b81ef0a4e25ca498c723123d24be4a7872312411e3633b878d004219dc007867304b219d43388863087a10b400f8931094e128c2558503020624cc4978943046e24da4a1c8a301ce38f4276893c926319c44ab890d0e3e2552486c4b912610d5e1ab84b3114f12744984357914e0d5c4a184a7125d229e1b7878d921a129c483435786ea19bc45380e706ae129c43c4357860a0d5c1a0833d0136026449183190f6a1d5c3c5812f03e207e40f288e48eb31e3418c87590f71229e1bd83751142229c25190658e5622a27fec12f06723ff43c450638ce21a6a830d05b0df9417e0c08e0ca09f21f442b801f001e216c07f904f01ca155c10a905510bd417632b8354a0b710f421a809b0132008c0108017001e14ac812821303c94166340832aa0af026c04b801f001e0e6c08181aca0ab026c04c8c6f192606fc6425053897a2232828c6a505761b824afc9290e56257a827c0e5208d413670681811a3d412e8248d2102ea3492824c17b02e638aa823c09b012e3214643817318b541163ac878c9fcb0c3c7f25043861e1a3c356865c86570c341955041915222bc39188a0a07f3c847b282ad1ab90e0618383809fcb1ab47f2503d90a22002170c6a50df50b7e16f834905c140ee2ae8143033a089281cc0ed206f1f6c3c2c8270f09164626d81668b13194c2c4458b8b1619142c85035867a0d2414f50338cfe161a818c73507a21bf2817c1991043025c02480a88ea71d4c410502d812e0b0c223804b0155209641287d990621f62815c4450092069c054502990721ef2813c2b501550a8e13885a0853b0a7419f82a2a04b044c088852b087a00aa811c099018940860b7850aa03f15e401a840ea03b02843a8c76d0ea21f64207501b8ede4066413880ca02f15fc80ac041081d404e019828500dd40462e28440a01f050407e48158fba1ea640a87a8a01b11d427d500b89ba1972804c2c90171401e270844081430244050500580820a04801c05700dd02e604980b8a0030104141857d047520b6246863f1006211c41647e1907e1f827ffc3390f663ff642887ba9ff70a4c0444ff980b202e27f5c3dd0d4a3faa7fbc7691feb20fc3ba4ff382760d527f8c83f0f1d3fbe3c888410eed3fb6233848c9fd71a3c292872d0df93fa622f860e9fcf1a4413883549fcb0f5c1c54fe388c6032255cc5a30b622ae27f0c2710b39) (q (ReplayFast.packedGroup 6 0x10fc21681fd071e0e7c43385f10bb63d923a1c43d086a416c1e885288a4b07c404d809903ce23821c7c38f0d62126621e842d10b6142439e41fd871e02640f888830d6210f404d843510ea1c8c00b81fd040a3da43a181e710ae12ac294438f8a4a21d442788d7071e226c0f8843d086a233c20283d10a66240c482854f10b6126482b490583e6215a481c89b087a213c46b8435071e07c4467840507a223e62528532919f0e3c7b483710211213e44d885e871f14941c788748e7b026c04b88f91a620f260c08eac871f1cf439a87031136217c44a888d119e1a1c1e4869d0cc21ba4427885310a2211c42187c5071d0e0e183815507050e3e35d86b90bb6219c1cf838f10b621c40ba88af860e0e0a44dc1f1013602640f3855503e2149443a870b8136026444d452583e2240c7b4870b115e149444a48af915e217a481c8af03e2026c04c885f0aaa079a47cc17302ea35c2474c851109d22be45783df03e2026c04b81af077623a438187b503ea06b406f80f501ee21b443e83590cde1f3618c87cd07c923a67b4871d035e414c3da48af8a9e22bc470c85f11af026c04c88cf1d5e06c46f548cf813602640d981b91b6922be0f8809b013214940f385511ed21c2c44a48ad89a606fc0ab48a9819a055a450c7c3014122763bb87d790821f5a44dc3cf080a0d040f2483d82ae20ee7f88768906f1f4404f47fb890214123e8c40d0f871dcc3e587de8f6f1f9441887788a4f1f443e9884c802f07c404d80230042003c00b8435013207f40f3852707ba07948128883040a215a0fec85f03fa220a3dac85f03f2215a370c147010d19ee41c87b689ff21443e141f590b607d442f43e184e2167a0f7c3e1021210fc21a842d013214040f784af0cf613fc37088368eaf0f3447c46e18d1e1a941e886e111f20b841d087b483df14041f083a3003e003c0f7868f0d4a40c42a78557073a0414322c13310b507be084850107c2229c1ce83a30ff6026c04c801f001e0414322855d0a9e079c41d870d0eae07bc476483b813602640f3894d122623a407481ee8c8b007c00783a3020a1fec21f8435013204cc2ab8219042a20ec4a688e907d6191447c860c9077085410c8557003e003c1d18105087e10d438689530eae23b431886330c8a395c17a860c906f238444647fb919e1c3446b464581361fec0f781f1106e191470a861f1c3919160df8644906f39ec30f8e6a8ff70394074889c8c8b026404b8da11a1215740bd8daa8a0319141f08109114e24a4386892d0a0219e42d789268a033fac46e86a50d1e140419e83770dfa22842a78557115e226c256891e8a03247c25684bb114214042a78557113622ba280c4ad0046007c21e84a108de12ec352868f087e10b437e883706860d2432e856b120a1574280883c8c8b0f84084843d0046007c39387fb0d1e1a9441d8907095a12ec250846f115a1bf441b834907ba23a445486450b3d22b604d80970a9e155c44d890291531a3c41d88ad129a1a9421f842d003e003c37e8837067a0d0c1a4865d0ad624142ae8501119e03fc45449058d4a241437049078d1e20ec49d49058bde0b04828829a920704cc48148378d4a1a3c21f8435106d240e0d688ce8ff71c543938109114e25c21f0c10907c2229c3fd48f984da0bd416d43e187c2042247ac6370c5a18847e548df8296021a1f0c37107c22366346906287c30f8444648c18296087a45fc4790cb922e613682da9163050c07e48a78d1a20ee1bc9062906f1bf413f882b87b6182a3fdc95f0e4e1c9449247cf86920cf4150469b8d1a0de434d47bb8d1a1a6a3dac60b0bde09c445343e18e4a220a084c10907c11ece33e832a8f57070c19c90290f311d5e48b80e912a50d5e2548878826704cc1ab431b87ae20aa18cc3050631042608484bb10f109fe34786a50df107d60fa887483df026c04b883b03de349c0b98e1883df026c04c81b90366367a09ac8470ff504ce06f809b012e0c6c04d8097117104263d5889503de042438288908213215c1f088bf07461eac0f7868502120e74099821510da1994431885b112a217c07183c904fd04ce45f8133073a0f841d1809b0132216c09a854f03ce21b407188f910bd04d645f83a310b604cc1ce81350f7620da09ac8bf02660e741f083a3095a241c3dd88c0826722fc1d1801f001e03f41ce88be821322fc00f800f074604241ce80fc82130f8445f81ef06ce1d5c09a83a3013602641ce81330262042408587b303d622c23d9c09b0132005c0078357208e153c04581e709421eca099c3e1117e07bc1b38757026a0e8c04d8099012e1ed40f383cf0a9e079408481330f9e22e60be817102fe34da3e7c7cf11711ed61b3885b01c6236408581f3026504d60f88217042a04d4099810b073a22c407188d88eaf07bc45f83e1002e003c3c587570f6a237c23888f5042e021482748f58cc60d9c1d1839d08e2007c00780ff0136026447a854f03ce23cc45c88a911b123e60f9883a91eb11c441b88f3860a039c18c48df917e237c47983a3003e005c00780ff118a0e7448480e3010a411a479c8df117e0f841d184ad118212b427f801f001e0e7407e87bb120d237e1f088df117d2386386889491bf005c0078085042a085c2ab801f10fa12b41ce890711be230407e80e320a922fe3d581ef10ea1c4444a48b58d22) (ReplayFast.packedGroup 6 0x25441e482988c6250a411c45f106d206e22f890e9023025445647ff82ee41223fec097204d16663448598891b1a2c24646e98d163fb234ac6850d291a1e34386e88dcf1a1c3734385860e0e120aec09502b9056e04a815a82b302540ac4157812a055a05dc09301750c76182831c816b024c05a40b7812602da04fc091013d028e04880a2814b024405247ed8fda24823f7c46112ad1fb6225891e8fa7117c47047c98fa61f223cdc7d30f351d7e41c875e8e9b20e43a647cb90721ff23aac7cb0ea91e1e3e587868efb1f2c3be47a790821e9a005c84100151fae40d87fe845320a411447af90521eba3f2c84710891f1642387c48eb721443ad405d90a201723d8c8510f611e5642887948e9f20c43a747bf90621f923d2c83f0f491d2e41f874a8f7b20fc408463f905e18fa2e1c8230b85108e3f784228f4f1fb421147a58fd6108a19cc7bf06711d7e3de833884531e9c114475b8f4a08a202ec75b00b91d363af805c80171d3400547558eaa002a3a7c74f00151d2e3a5800a9ff3061c054842902cd140622b80931ff10f1e1e3850087c31a441f042e18d1e0b827f1c68f2061164604d859085471a441514169813605a20b2c09b02c905ae04d816a82db026c0b640c1813203027f0c0991fc5032604c80c88df31a3c37c438b861e0e2a380c68f0e011bee34786fa82cf026c0b3446f880e11ba056c097015902be04b80ae814f025c05346ff8d1e1bfa06ec31301b9167e348859e8b371a442cd46518d223f822d0c6910b4115ce2048572845f0c4411740c38132030a055c097015502a604b80a8892f1a4c24b40c588c603122cec6510b3904263818108a057025c815482788e21412409c827102540a63eb87629a5b13646965025852e0a3c0e681c906a93ef60a0894b052e0a3c2988fbd0435403621284310a093f2616683549f7b14c404c83ef05ea0d5403280c09c5b0ffc4484e2b81261d8c3bb806d016e048c706c1af0439224603088909b3f0fbc16982fe9123018c1aa4767812e111444842d7812e11140d080430151023e3e58766811b0234006808e84bb015c427425584ba004c12a40c58132019c16b80c483b7076c1aa4d2d89ae1972490c92108a611547e447c186721f4c3e0479190821e42684c0250205255e04c84e103be255a4b8c287000125b63b1876b90821daa4afc76b10821d8c4adc02f1265226e04d889a901b203441387da92af059c00c80c292a71aac292494d87b60b724a5c05f008a02124a1c6f105b218323c7c6530b9a167c308470f93f227cc38789f48eff1e3c076883f0efd25061438035200524f637a85288ff7153c3fd4937852a05140424933850e400a498c049031a034c082492f82260f640f2492d8036095a3c0c471120901d601d8579203901ce4208780800301d40008072925703bc3c1c8310f0524a63c7883f0fa9201641c8804924f1e3c41f879c91d71bbc475435789aa0d5a492c55b0a111e8e3e587a2924717342e5865c818f02640634921923e3ecc22c8fae923f113c2268fbc923306742824917904e20348064915804e1102489c12301fd20de2ac8836921f1bdc297490d8dde1832484c4090cb922a629c84f8883f107c20e88a8920f050404347738f961dca482c0350819240e02f90228f43209c3d0480b9082202a475c5550a5d238626a86ef0aa214ba467c097119d237604d80d30b21235e04c88cf80be030a44dc0d309c2059a44ac445013222460d080a8911b00bc050487d8d261a3c29948718d261a3c294486d8af215f47ab459d868a196c2ce485f8346089242bc42d084a030a427c02f00dd20f60b9870b019a20f23c9c8270f2520de377852e8d8b1b14368865c8f9b0acc17b43f187e210041aa47b5884e10b43c6c313062200aa3bac6990e911d963fc880f08ca107427b473d807620da39dc01f0022111c057470b812200dc0be809e8a6307440ea83548a5b14c4218852c8dfb1a3c1eb878c8a4b1a3c37e437986f20a82280c69d0d0e1c1c2ff86e6893301b41ddc775107e1d821c7cd4302f63be21abc5530a110c6e3eb87f283fb00ec05081f588ca03de3b987cb0ff1005e00b80f71ed222440fe82170432085442f855d10b6026c0fa84f310fa0c6c43881551d310c6e18d88950e0a12bc44641f590b6026c04b800f003e35c4756817702aa07d472c41fd912203dc7b48017087a10b444181fd0a12216c2788f6083fb068c7af85431ec107d6438838d01f907ae418876481ef0ff400bcee503fa224407b83a3002d03de07b801703e20e3c0fa8357002e07c439781eb0a490e3e24c835783fa224407b801703e21cec0fac70b10bd03de46b80f710b607dc39e854f110503de00b81fd0746224200bc875013607c404c80f703ce10f400b843503ea14a41c7835710ad0e3e102888283df1c0c0f741f5813607c404c80f703ce07f4448855503de3da207bc01703fa03dc7b481f5071e07bc495438f9ed207f421e8435071e235c29984a50f690e3e0f788ea83eb03dc7b48017087a10d429788d711ce237438b88ec81ef005c21e843501ee14bc29240f790ea1ed438181fd03e2026c04b852510be07d44488551077606b439b80df01ee03d4446887d10da0d8433187cc802f07f400b88910e5a14047b44017802e21d20f5c43d013610d404c852f0a52124c0f541fd8d62))) (q (q (ReplayFast.packedGroup 6 0x156c8b151a78b721ac42f8512d88de43223fec04b0ff911ce02b84cb08e519b68968956824f015c0ee80350ec61f8c3f9806d082e1194093853f0402027c39e876d026a1f64336840ea34b075c11151a3887617ba8d0c4db0a09467e21d8504a33b154483941a78092069c05750e9806243a28cdc47908fe43228ccc4e1232f06344ab5195a32603dc8bb5193805e46460c0809ea31f45d4232414d8342438209ec14d027a0d52839c45f20e546368358760a317134427b5189830a073c4ab50c789c2431a8c3c39d04a946163a7876ca30711840eb80c2a30310ec2f5517f839e08828bec403060145ee2a281b108a245e4232477d8efa1fe28bcc7f11fea243a33fc0cd0cfd45de2a28464a2eb023c3fc515da2ba10628b2c44b22c945ce2018224a2e3015c0eec02f03b9458e3698502a197112c01790cb22c545be3df87f4a2db171416a8463018a42fc2f7516b81ee027a8b1c0570ec61f8c8b15167a2ce247a8b4c4610a55459e033915ea2cb015c04f87690eda1f840f59163883216ac12e516183ae22b26cfc1d71b3d457e45682d50a620ffc14882f6a2bb169c801515b9fea159a8acc4e103d9455e3bb87d70819455601a8457121e2274207489b83be226a11dc7dd0fbe1ea4047823b000e01ba8a9c1471295205640a823aa2a309f417d514f811e01ba8a6d081081d452e7e4914983c2030a8a3c7d7081d244e2b5865c905b01042bf84128acf016422b80b6899f1f5c80f44cd806a10342b3806c88e7133c2668035082e01b408684728acf11c44894473881a103c20b841908e6159c41647fb89aa069c3fd5145919e0f644815143a27e1032804c45d2011450623a9099227f2034888513d8592140489dc7790f7e3fb227ec6b70a8e13f289cc7db0fbe1e140479137a26e03b2898c03f00ae44c289bc00500d942b606690aca26b1ab41eb86faa267014401f9131a1d244be8149098a25b0f540b55099807e4262895c46103be233a894c2bd0155449e02b803121d244963b087e11fd9448e88890fb0efa203a890c03100a243a43b187610f223fd420f467f812a01640d8800b0cfd447e2a78502a23b06bc4ab511b829e04fc1aa480989a242b429d8ff110113f260618fc92045446601280cb04b20c54075511780be38b288ac4d50a9e1412889c1e103c60d527e4c3d91f913fee023805f1ff5444629d9086a21f0644069816aa21b1d8c885c76b12414426121802aa20f032c0ab5105850a0002881c33d03d142b60d984d302ad200e2ad850283bb05f485690e883b707740ed413588ce123423b81351005249e49382088f2713440d8879302ad440600d8258900f11c439e412d825a1f044034845828e211287fc191108943ee22d90fa883f06c420f80b6a1fb033407650fb837202da87cc0d321ef0114240814701fd43d6247846ea1e705f48764ff780b2115c0d881730db302dc7fb809e890b110c36c84850a15401e2e2809b200d43c61429002a1df014403650ed807615e4875c751013d43a6094806ca1cf14e427a50e5808602a2871c4470586012c05750e1888e0af405647c38f86411286fc7850edd43368668500a1bb116c0df80baa1b708fc01550d981fa1a0c07f50d783ae118446b50d588c6031429888d6923f118c48f50d3829638b2868c03b054e433e2be901ca19b1ddc865c76b014143262e485c70cb9431e0e78166a18b106416385930c15430e00d8084a18315d4207507d88aa41f285fc8b50c15429622d90a4a17b035423750bb853a26da85cc02504ad041e20c87b70a0104060838011020142de017828520fe40a442750b1888616142c190b0a16b1b1c32e44e389c61972859c1cb209142c669685090a0a1b1c45f506982ee41a2857c95b215b25b404f50ab8b8a0adc2f750a9854e40144b6888ca14f060c23a873ca14b06fc05b50a388c6233a850c47501d9427e41b8084a13b110c84dc6d30bd5426623a840c91c30adc47050978e921d1c3528700a12b0f5c35687009fdb11547f65093884a10cc2f75091818601941aa508f8b8a17ba829c45d20a5423602b87550fbe1032845c28700de40a42065089829602126cfc4610a5d056e268815a91c3011c14982fb1b3e0c041678ff311c1421e26584f69fe705247f950858fbe420e3b9809ea0fb15f483e50818fc21f5283fc57d081d41f620785950faa1f8420c507b8fc641e63b5809ea0ef1f843b05067a0ce41c283ac04b056a029a839c6ef0a5141c6066817902ad41be1aa906d822e046c015506b9fea02da3c9c7930ef602da834c0cd02ad19fe3bb80b68baf19fc24345d38ba613ea2eac475007e175c2ea84fb101a4112833c9292089419681887d4a00f117c8035063858e02e2830c0dd0055416e814840ea0af052c0464809901213da82ac8910109414e0289008a0a3100c10d504f8806088a826c5b100dd41260c2895690ab1f2442a5047830a2112411c4e11045411623a8412a0831bbc3a2413b827620da818c4d10f49409e26880cd02b53fb62ca84189c5b011c149808492af034c0b3494387de38b2490c02f013d247e16a9022921f014405b48e19c5a0212456c2d510a3118c063484780a202e2422c0d301fd21061648500907f06fc408883d800a02da41cc02501f920de147829706a920c602887691fea02e23c7c64b0f1d1cf6048873c905f) (ReplayFast.packedGroup 6 0x4b7601d830b060a473423a92dca4cf013493347c380761f0c8e652dd830624ae495876c904f493441391c691bb064446e52db80ae484a96cc44b248d4b5e22186df25aa07a488fc4d5223d4b5626d81970a1545060bf9140827706241c381cd02c9021e96a80870276022296ac06300c23fcc41b808ca5a7073c27092d18312059a967c2c50155241e0228906a59b0504716513d80b244f246fc05f11bd4b2e0b392c98862030a715c0511c554b1e079802aa58b113429b8464a58716c488652c188e22282955c44d25551d6626584f88d771d6442186baa57f0aac03a4909880e242295ec5a7248d4aee143914f203d4ae602890e8a15b05c48564a3381d228ca3c3c2c30be51d962a2803508ea04a40bf8765011e1e1c89b52b7831a226a87ec17121f945461639150a56b165450052b38996114c3d2518989c24622918c4f7089a4064918517988a245e48bb52b18faa1f7c7fa808f01720bac03752af8fbe023c4b851a1888a4682956c0e30001205640a840ea55714fc23252a988a245da953c45b016d4a9602480aea29f453c3ef52a380be247a950c45f0b35183e1e186a10702215437346098c1e10cc304529f888e02ba94ec0d302c94a6e249852aa5331a7c35d52978cce1a7c2ec86b8a52b144c37452938d420e02948c6b30d2940f681e884287a70e2c1e982f8a51f19ac18c492f813602644974665855a3c921afc66506bd41ae1498256906b114483589208fcb1f9441a475f84be1d7a946c6d70a111a1e3508686a21b00bc028910d00dd43161b58681049a0caa4b1c57521d5251e22b90c4918b23144b184f3128d3fe636a85f091a71b7c2f848c5918a13bc278894e918b231427688d288471f6421148e58a22145c4724883910a220c01548578396061c7fc80a90032215a370c0450dc14a2e339869aa513011c18f829504a54a1e0219268a50b06ac93f52838dba1972067c0cf0216055a911c45b244549fe025927ea50319744918409236549fe15f80aea4fb019c16e527b80b23fb293cc439005546368c6806ca4ef0034053492d801a24b2878c03321e141de2b5859a80e341dc0385275824614d4111512580ae4494801527387f2217a938c1cd043549be0cf82b9014d49b6222819521c949ae06b81c902cd49a60cf80a6a4cf0c941295265831e226a931c19b07fa0ed2930c28d0456094a92fc293060149762c285830cb9049e2258126a34710a48d1525b806a1fcc3f887f50fae1f840f5915d081d49660b790eaa4af017c2308fc8922b026c27283891229477622b91dca18b01647fa87e1218a02e292ac25704aa08b4193865ca4a70c541bf86b10765494622382c50159493e268817502ad493601d840ca3bb1f847fa805923ba02dc24491f4a4970b44166813d0a62088a924c051216d491e02b8418904f05bc41350af830242ba841c40d101a13d21f8c0c30446019403383f0901f13e4841880ea48b1b542f6524389aa458e22191628dd3043c374435f86be1a52920c02f246d46860ca91a0a47f0d3c150523d907e1da291dc1df02d90ede10883b70e1548e605c80b700de484c08583c504c20d8c7fe523780a211448c7d18f00d948d602b806ca46715f48754d09809a342412d447788ce11da918c7f708c948be0fa809ea45b263c2d9897e922b24540b55101801a4402915c04120fd48a60268103004a0962913c45723b948962288464a44706fc48752218b4a280290fc1a9020148763318694a43715f42bc8dd495e711140d580ae84e309c40444aa595e62a9c2d48aa4a4330adc8db521783460ec290ac03520b6484a901c0fb2405044608a81110055484e01a806ca42300ec050520f88a202e2906c4510933014424c80b8a417068c904c6d70a0d20fe7f88ff508b620fa903c579081d48168149002a1d700ec8754119823200aa901c683065502d602880b4a4031a748dd86bb0fca214a8ffc03f081947f627f884295e716d42d58af2914300ec450840ca3f710ec21891f98d221a3c30351f780a201ba86ec04d01f9422e01a908a9fdf4374408cfef1021022e448808a95472a8c2d885b515dd2a8e55385af154541ae028906b0ed147d60d7852aa3e70ff410f501b8306473480d84f6a3e345dc8f7c7f30fae42628f6c403029608928f5c76d0ed61f643f9840d08ca11c429a85068a1b016420c45078a0e10a4286512182e244828f4c03b2321479e0219128a3cb1b9428f51e383560ae405651e1802202a28efc3f905f9477602c84169c1b14d4706507189a241c28edc46311ad476640684faa3af15841fe8224a3ab10348e9c80d09ed427e06981cd03924744448909ea3a305148e7c32101f9473601b8183013d472e02b8416a39305ec8e3c03b013d174e01d84750306027c3b4876d0ede1e943ec90190ba6104a8e2c0870112044c41b5129888e44a22fac23704a517b62f6842b0be91aa6270816884e700ac3c6827306a91a9e35386a90881470e16c81d5018d470622281a10a0946fe35088aea37b19a427986baa3771a7437351b98cc604bc32f86948ebb1d745538aa50b4a2a8a3aec75d0b6616b4576475d95e6169c57743e78eba0f9a8dbc5c50be146d635285249153132c45451b389aa46c622f8440a35f00e415680a0a35b118c3054fe98dde3fa28d5c2b5015d45ae0c0916b22ed46a61ee8700a2c7)) (q (ReplayFast.packedGroup 6 0x4c16023805f03c24c1249bc04700be24dc0ed530b804a094a984c03f17894c1e192921ea60b24dc1aa50a182ea00d409480cd21414c0e265853b09e94c062bf8888a5ff0afc19281a507654bf619283ac85b3063402582bf014d078e16c81e31fc14bee1f1854104194be60cb855b24114bde2a7844509aa06ac28252f5857e499a979d0310fe144460bf9110a5e3034c0c790dca22311d488852ef89b605a25d6c09517594bb60cb850682c70f540b181e88dbb4b7428286dd1a594b76284850708fe34b2887c4db221d4af69158f24a3a7026402f80470f19417e16880c7079e0bf2744c7ff20be05f40c18e88a0bf1ffc82f8e16a213094488450b9802242e28c2cee91ef2392c8a08f7686470a441918254a29301948a45181883621ea8a5c3f907694476214843b0be13f260338fc8a16711d48e990988fa31f440524fdf85a207540604ceba13224a4838444f889e112c6754fd58a6e150c681494b8282252a08dc2d525d640042e284630c1a046c17e86570806149278cc2bb1de71b7c2f64cb7996e150c6574e858a6e150c78c4c3b888617ac21d8502985f110c7ef86d32302458a614cbc31782446a595c4251655300e779853d1dd92ffe2258beb80ae496a5e5c46105aa17144864bc5974e4aaa5dfce9d215a3de25d6c4d30f492e961928d0904aa048c13e800081d700140754ba18eda07ac3b487e108a64af412e4b8b80ae3fb25c2c29125d12e0688b814f16292dae26884cb1d7d2c8e0a3894b052e2c56230805f22952c4627c841d08c921162a285491f0d1dc62a2853f1f011d3e189830f02d51d3608b811321b9138e76d817b1d090cde026825504b609f401290dd020a048c23880012052241211ac53f0a923f5202ec337046a01721abc53d08c90cde01d805d054a02843b887a905820b943a7423585762faa02ec23500ba2daa19ac18b0396164400c80c286670a54042430581a6063c182432d831e4472181c0d3031e0c0a182c04d16290c0e0268b1080bb01745fb41c789ca138a02ec1c700ba15d401d830508861b7c0d1835706061134601430580ba15d40e3803b081e1f643fa8305174221145ff4305860a46245ff92c518050c0e36f8443081e1f643fa833308c9071e196805d17ee1b7c2218575060618d40e343338a6a142421d88d2838f2f140e38ba502e643aa0e3d2d508e212040e3432d80ba15d401d875117fe47a45df430596462ffa0e3cb85178a05f41824131885210ec2f9405d8bda01748d18131108a4b745d090b3170104c697685ec80bb1b5436f86b100ba30ec6148bcb108a4b748f48181175a2e2c3b7818f2032226c4548c2e80bb1ac411a92ed177e47a40c0854500ba1dbc8ca9019083a13e202ed2dd108a0cdc1968335066602448f481810a8a1dbc3b591850f4240643f984f92372132c3a6805d0f321e240e3813104114bb636f8bfe860708d41818b6aa5d711840eb80c6a5d30c7c12a52e5875a46b60c4838aa123190c329858c978f14c4848430386062f1c08dc2d508c617148d6891f05f60bf4063811b06e20fa47f34a578fea4b12520ca570b6a2902967c693023a0d520afc3ad02be0ed2942c6d523690a7e17d82fd06e20a7a938c4430dbe068c1ab52578cf216321f9d257106e0fcc1805261826e252a905c40f24070c6c96251e5864a095240ac041102919fe22b867e883f05c420f508d806a42323c9c1750f25419e01f9066a063025481851b9889645da8b2c02f22c941f61b391b89013010483e45d582ea2022210c4210ba923160b788c4a3a301148e851ad85aa46b2114c30904511d6e184875aa08b00fc82251e3888e4b3a8e1c04724c1143622b850c8d0f0f0c34351bf8abe482a87ac44523c5409e1e191bea003118c8e14c1f89ba43d23fdc4450ff5208e0e78822982b05e481341a7888a069a605c44525092f6e1b69202965710cc2f842358076305411a82a5058202843b887a90e9f0c245f5900117b508d611a86df088617c460a803b0b8a302c595874e982b08d45f885c5178d2fc636f8443057617c25e3cbc718151d3e3a78bea91a7110c4694be187f20c025e3c61b17ed2e9e18d840e9257064487c4235846a2ffa182c03b06160c1449591c6970f1b7c96a41c98392086a28ec4cb0a391d3e049830b06121d3a595c05917e12c8e96e8b80963714e48f2474f8e9e1de4804415b82f6056a58cc3f504492c562388b11864a0412422c17b239220ec0ad44cd808a241c0a08185010e250c9384235982a08d40c0817b030605bc01d809306160c245fb84cd249a11c427792250fe6002c02c8b87174e011442244cd81260c2c18487d50fb21d2c3fa8059258a2e1c5d380d3178e4b4c60f4235830205ec0c1816f0076024c185830916221d2c3b487610faa1fc4050924d081e13bc9128b8b175a2c8c06984cd00de013411a8be0962300ec0288b2316222c6458a91891656050c96287f30fae493420784710afa04041928b1a982b024c60a9185238e4b7402887690ed62c8c5888ff10fe61144962917702b62cac58c91891629305697292e923d21dac3f992a918294ba639e91c725ba11c43b48ff102b62e9c5c38bc725cf01140a0904682b70c2c183815aa5cb024c02c918586160c2401d9185238d20ae4158606a0d7011c83552e38ad61942970c55d029649ca96fc5530a09) (ReplayFast.packedGroup 6 0x2d417c52cba596141a976c6271bbd4b2e25b8748a56f1b5c3a25269838e05b2930c1af209d48260d78220a40f0acc18051a9a352087a05ac1af058e02d2902c1af043d22fe3b587d7104d11fe23f88be8fa300ec281850908e205bc3e851cf89b6065c284515d992e11d467d50a1864a4bc2833c177013d1d4605285750ea11d6629d8758a0031b5c976433380be0ccc86a4f658352141a619c1a9241130c601d9206800b3d940028f5e97df15843a2490383164bba46fc55d0902141a42bc1430aba0674283821f073a04022efc1430902177a410c28722490f8e204822d0055083e2a083e3041d205618681028ff730cc618911a800b001495f93288f370c7c1be45158b461d843f092d889eb068c28344c586d20d5222cc48106051156320864f0d1a108e24384c4879715f440a437f854e3caa190c53f03f90786268906682bb012c3fd40cf86420402065c82110ad02f62a984d5103500167b2800526564ca405e80cb019e003441080c31d56118c30b8ec2819f032c002932b10ae3d9474e40cb800a4cac05e93291eca033c006804b2306030c23180ca819f0254002932b26523d9444a80cf02ba0dfc26881e11e663e7c7c8901708aa1f521bfcfc50c2e3e620aec0050ff64caa067c0052656225405e93291eca07c40588463018600640278f77019e392c0a18199014e086c1cc80fc819f00fc0678ceb104a426428985150faa1f8420b8f6a817b00147b280bd03963a7205ec1af26563d9405e804911be4cac05e804b000a075c9948f6501963d947bb800526563d945fe8bf90f3502f600281d726524cac7b280bd0ff6032e0f08f9b1e663e7c22c8422817b06bc002932b1eca03145f78ceb017a00d41e58e4b03322ff426881d5035e14c409e832107ea03f40808225019611c429a840d0faa1f6c7f8901902ba13d41bf86b1075d0f2e18983ca91bf33ac72543cb861a2e340a1819901f902f65f781af19d6031448180bd199a052c46f808517f22ff4298836b06e20f2c7254b2583ae30cc61885309207031423181d51206408c5928b27191e00645e3813d0332473a5f7c8951eed2c6601a901f050e4812211c09509a616ec2114a318faa405a4b8c537104b4264406881c9043003400881cb030e4b2a3cdc0c52002118c3cd481d89a211d40bc84f68ff70afc93447b58d261a3c296479b978e04f42ae81a116310f2e0cc83ca8847108c80b45df833a03fa2eac14303360c9408044c780ae00d48ae42e18e5e0b82199c04702920cca1e5c225095a040216cc57913a908ee96780098d1a131a002c0091eca4cac0028f5e82c7103c41285de800b0014774415981a200aa002cccd1ef61fec66681591ef61e6c01a8c0b104208ec3ed87df009e001480c808f214211c47bc85d505b2428423881a524fe01243da8425057e0c946058bb11d7a4c0c35886b725fe0ed476283cb07ee25c409190dd25ea03440b1835504da03222eac5d51eed1e6e66692611ef5133e267876282b30564774423b806a2084814806f00da09f409192f4819f42643ed90190f0a1f547f8847502f203342688ceb182a03b427b84fb019e0f0435b81c50a9a1e6c40e4159999a3dec11d846102b22fbc74881df09c24adc71d812922723d0c2a78195234214ac24d849f146228d40fb8a2e97df05645f792b71d392fbe6668f7b1816407c3ef808f17de44e47254bef97de39a20accccd1ef605643fdc23b1e4905666668f7b08c249843fd8175203e1f543ed87df1fe2406404784d102a60afc0d28325214249fc238842909ee13ec29a86b125fe0ed41bf83cb02b20e2c0d786ad0a5d1fee6668f7b0ff63dda97ac1a5064a4bd4957c02521b949869308e4a88ab16ec22a87a48ff71fec957423b806a405c2bf82a9050208ea957ce4b203e1f7c04790e900ae3daa89cc0350252426423a817f2271428619281a5009604040828123004a000413e92f49043103c206857508e2208281bd099206e4282914c06d00de048c13e922888f711ec957528189024c1a367c2c70c111b0e36186cf25014c7602b812924294c5e3ea901ea61b18d46645305891e197224ec503093a1cfa957c0d5183d498609492af203d47464948762a257123c8394bef825225c249bc04b126d24a63eb922a9043012c15f8820919f15d42054821834a0c943a6c105004a096a004c00917fa00245f7862f181100267b28f5f1eca4ca4995800903c3185c7be400997f2002406290a308c607843a68821031a034c8e881da9043233c98f92608e9b2fe42319145018a428c021805f013220849868117262e06943a641e1a63a4612004cee92256118c8a280c52146010c997902b03c206bc02f8bf9260a0d540a2808504fa3c9474e8f7705524c9c26881750012055c4949016a65f428c89581af263a3ddc725932d99d63a72995cf651ac14ca67bd8f658c4e3d92993c57f1029208623190a3018a208446740d781ae00aa992c30d06220962991c92921594c8625d84b50a054c7e48188cf04da0d0414d4937857e4c62467d14503d2233a410c04300be24dc0c687b510414c76222931b83564392436c59510d94c660d280a69ecb18d47b25317847e09140158427015504de022813701a203fa98ac31b24554c4e14a828d06a94c460c7816aa61b4c1449b930ca61f044c1aa4163822e058a986d26103d1)))) (q (q (q (ReplayFast.packedGroup 6 0x186c3188d0505f21c5c683400b881e10342bb800a816b4cac07080b504ca429c7e14265a65639b205ac16f054a0fe4995803b1cda05dc76082650aea02d4207426580a2136c935838707f24c1c61b855d0eea095485c859125a605ac0d78fc70726116c27a80b708e2455a070c3f902de07c4118932b007602441728451240a103c206857700162e545cc883d1ce64d8c277922524821fd47fe81eb23ed002e02880e101ca4834877876300160994157875b0f5920f601d83f9240a103423891bf265618c4740477585220a2c1aa4717a69a1b5c3ba4387839a0e1c481431b81ea4cac795831a866f32540be8cb2863700ec6d78c7f1baa486c142922b216e43ac3ee87df000e1ea404792ad047903d618d804d054a0cdc149871721d615d4835892d04aa08b411580850b3e03d44bf85a71321207699585a30a1a3dc238bc2a502de207222cc1b1107a493a19bc2a526b60c6c19b932b0076116438b90eb013e1cf42ba876d08e207ac1818ba5194a32cc7fb8ce88e2f0c94026932b007605bc81987170ec61f5c3a6c40f081a15d4238874ca06732cc0c08cf888b34cac01d81a9268a40cc3ef827d0ee6023c8fb809f196605cc22c8ca4866f0a949ad83370635201e995803b21d6027c3b681eb0b6247dc6684337a656066c40e903304fa0cdc4038cf31f8644340bd814321423b02403c19b265600ec9a287df011e1c5c67943378336207419283f9265600ec87c833719f2050c8508101100e329219bd20521820cda87cc14325013d062d18f4086374d6c18d92c324561f7c3b9857d21d64cac93a90f91f0647a477750f982de3bbc0b990f89867120461952c3a6564d6c18d803b1dbe4b0c04f873d0ed611c43f98f45269648947a685350a9230cc7ac52c3a6560c6c76f935b24ea05bc0c0817321f23d3293ad2752492334293accc31dbe07cc7bd4f418a1a3d020f9c1f3220f4b0c875509f8afa3d3218dd35b2656066c1fc9275008a050410d81af0636427c88390eb0e7a15f423892e71d29427e01d932b06360fe40cd8141043606bc9b8853502f64e041fc819b0282427c10d5381a6c648942b387f30fae48ac7a0431b82824dc41fc853520763d347e1831b245549d69ad8f2ba656334499592491e5502d63ea87df1fea023c05a481d852640ca076d0990fb640643c2847519d6033440e81af24ea03b29bfc40f0aea17b29bec44b08c94dee22185ed223a258c28443b782fa0eda9bcc4d50a9e3ec47fb91dd1d82065c8065377992a429c67c5375a656393a902c0510faa1f7c3ec8ff5011e1fd4902537381ca10327fec36300a2211c05b82611ff94b7e26a819d25bd4dc60cd936f87f20892263c44b098d4db615d9244a6d710ec2854ffd82160f147fe536988b646324b1c16f12c5121636f8f1917e244742e384850b1906160c280fca6cf05ec74350f9a1f23a8a883c4d102f6472439e876908e23fc488380fea6cb0c949338025028e03f218dc31b24494d8e3bb8ff50fae1fc420684ef24494d869958eee83e7114401d81f308ca07dc100918ca2a31f543ef8ff5011e4542403c17b100d1c5e01d871704fa47da902d0ef08a2489405b81230a6a48129afc6df088617ca8a8d1f722a2211a904c451244a02ec29a9208a6bb01448fb845122a202e29add32b1bc5456e0d7915aa6b306e42b346cf8b261b3a9abc3d10c194d36167934c902b0c4c40a4751856600ec81992f502de1d429aac1af02c94ade37783fb256d255e0c78956a6574cac03a535387f60c029a8c30d0622094a9a7c1af0acd4cae9a7932b007615e420787df0ee61c2c3138e4aa69f46943138ee8a65700049778293054a173c9959032a69b0b4c1aa534ba5524d2607b91e8a68b103c206857508e24d129a3c5010bfa14329a2c04d05660c940d4874ca68706040be8c909daf0ab476b5341821a04d299fc18102fa38f2262c30d09891c5e01d92f5064a499c2ba8025081e43743ef8123011e43ba000c627199a407c3ef808f0ee6189c2e790ed00ea05bc15287170e1605cc3328e4b206609f4000812321423a725d2c2b317494cf62aa9072a067013419292f524ce0094116903302094cee0be8e509de3186c77845918566065c85c8590a6731f843b4405b80b604d299bc3fb05f107ce22887f30fe21fd43b58ff503d6248448781f321dd4cd61fd82fc8e2f469477447118dc61c3c3888717143d4bb60c4821aa34b4bb499a91a500e9303e6078c0d0a614cd630986271ef9469616a82a523bd2e161598b8487ff4bac168855703ae1ed48c1806708c204f45e383ff23492ef61fc87cc97772eec5de83548f671ecc1d55333855a3c8a869c293125a434a998c47102de1cf2976d2ed0c4e18947bf5065a0ca4262997c12301e14cae0b790ec816b0144877884f024609f405a821aa31b01448c653298d1e1822981c32526054c9e012801302094c7e2ae84f4a60f0c3418783aaa6074abc93352ffa36a183297ac2b323c9481e1fc9206a03b15d480e52f18d1a1a3c3a352eda5da01d4977c2ad0c4e3c9284fc04502822ff45fc909f1d394bb697684030566497a976c62725da15e401d840f0fbe023c3ea8ff5080601d415292ef0ab2333401d805100de09f417c82c70172116c7bc52ef999a15e401d840f0fbe023c3ea8ff500a201b4876806f024605bc13e821f016b) (ReplayFast.packedGroup 6 0x1c043a284b90e8112160d4848482b310bc8498b2b0cf21634326856f02b20d5238bc6df0886017c09f84b526424b5c96444338886135436f854f0fa10f2e15d93528477156c369874481030024995805f2546408c212843104760a9404087170526020c77786650de20f2c28e8f8308660bf228ed349237110ce24081a90a160e7490f43cba6560f2c48341178aea4a2c20784c30faa12243de851c8103002402f90230182118411d871710da10cc0418081022d1d6e4bd87f303fe41e2219c2a5086600ec48c8b3121262cac2ba86df21d62f140c08e708e2f1eb411d4321971e1fec8a08c2c8477017c8118461085e1124995803b2546026411d9117008e0a4c091875b22a60c84777817d014a1db43c187d9081e15d488c802b04561c5c61b861b18a91d6e11d8293056e0bea11dc05f2046118499592a30eb608ec7bd803b08aa241e30d8f56847708ec774475b80be408c2308433089200ec43682bb120e2c541c8c75b0141045e15d8431022e0bf459580d307224c4258ac1fd11a608d2436d2a310d9045e15d82fd16560f3c1d1839d03d2045c07e490785764cd2370d22b1e9511562be861b178a3f721e5d22b0fbe1dcc11d870b0c3639fa11dc61b1e35002695186e100be4a8c7fd83cb1fbe415c14b828f08aa0bd40a590d7120e002411d821b0a6a15742b0816f100e3cbc792861f1e59201e91587db2032201c30d86311f1d201e7258f771ef211d484344558796415c147829700be241c7ef8ffb2546026481180c1085e07440e5845500fa0024370cc0d0c362fe222ac78d238a1934327822f20c100260e8845506aa4b3c2ae800887974a8c7fd83cb054621b402f86e1100e2e6450085a31749201e7fd83cb25460a8c4038f47256a3cf2403d2a307960a8c436805f0dc2392c0be8bf9052e48ac7be8bfd1ed61f5458a85951fe2461452e8197177d0f2e1e582d1059a3fec9519153172a023440389b71732167450085a7174b186c875817d1c851676348859c973315f430d933b21d5201e5fc8806972b02341e582d1059a30a2403d11b0d221904326868d0b1a1d723a6cb8f171a446a1e5c05f20463fec95186e107961d341518807054a21b450089e11662390c2ca8e38966305f48758575212527864f08e490b2a39424f0c17d246524665f8918490db3bc4774483d8c363b82403d2a30e9a0a8c02f86e1204611842248ffb0076201c77889e1014207f4500876d0a7e17f43ec922b1ea9201e7748e4b007605f4403481d8dbe473a403c0a50eb71db43ec92bc8e9b0f2c15d82fa8797017c370902308c211247fd932b2546162c3ad827d05460f2c37889ff10da28021e5c3210e9a3b7c78d8f030796001c404474d807605f4052876d0ed61f643f9874d08ca14fc30d8fdc87970f2c76f475b80be1b84995875b0f5b0a9417d475ba0461184224803b06423bbc0be80a50eda1f6420787518b6226da3a6d22b1e890c867368e2f064239e238bc05f204611840be80a50ed61fcc38b80c122360f3c17f4717989e4aac61a459d8b3a446a365c6cb25051bc69998f708ccb19947bd42358a8a08d22c8c5471f8114c60be84f5830239a223ec64b20b908ee17a82230476492a22ac531259e11521eaca5d0b52297a1c3c47d01aa03fa07ac32501e90cde221891886371ddc3bc87d703d607ce826840e81eb01343a640b583361b7c46f400b801603d49ad8337070e0a4c3a882b3265602d40f98e2f0636060473941f385664cac05a816f02fa05dc78481f31d150c6e995803b1c5e39b405080f706350e1e07a80e1066f002c07a82b308362732132d15902d508b61d2810281eb03d4005932b007602843b4876d0fc21f64207922b1e8103d6005932b0076433c6ea40eb80b2202205cc293125a09547168315265d002e07a803b26b6002c13290eb013e1da43f0881c816b00ec04f876b0fe61cf423890eb0afa15d49958337214e02d47a68f0f188a310c149906b217208b47e192250c364aac31885351fae3f447ec86ef183e0fec3628744816b1cf401d809f0ed21f847f8847121d615d4995838701723c249bc80b51f8e065c07540b58526011c9a88ff1265600ec61b9379016a3f1c075d0ad1d8102e68758575265600ec04f87690fc21dac3f983870526095418a8b850eda1e0c7fa8451244a16c42d185af0a1a3c0c1ea839b05f20b1c05d80b903f603aa1ead1eb148e1b5c46c43878afa3d0219bd32b1c5e0cdc739934b1cd90cde9958e6d06374cac912861b255618c429a8e7f1cf24adc7404265a6ea05f49b041f38526011c9958bd317aa429c787803b016a15d4207861b0fb23c6c3fa92250c6214d478e900107f61b5c96587490e8a1a6425986f1011502d6149804709b616448358b85217208ac0b5838907aa4954967847908dd002e00580f5054a4cac05a90eb0aea15f413290a70aea4cac86981f284cb0a948698e40816b002c9ad816f01ea4dd405a90a726563f0c970800a816b038415290a726560fe405a922b03e74b847a640b58faa1f647fa87f5016903861499206816b482416382fc80174d6c40380f506364d6c05a932b001639b40be8eee80174cac07a831b26b602d419b8231054a00ec04882e508a207cc7179151001502d640382a5265605bc05a8c9526ee05dc6528cf326562cbc598838709b649ac3ba83f90aba)) (q (ReplayFast.packedGroup 6 0x1f5c5ff88270a6a1192597cc25165e2ee4592c1732216049a58ac34506860cec1a383ca8f7b1ef458a8b5500122c2c5a68a7122de46e258ac7bd162a14745f94b15987e310c58a8bcb164718c462549798dde15543a247bd868a0d0c19d834726560f2a23ecbed0f7a247c006897908fa2e0a589c44b25e646e24bccbed00120d1c19d80df02a22c74094841b12f107d65f681f516252c56623800118352c4e1a183470a1e07a445687bd97e6000460641f597da07d460087bd22822e0a3decbed00121ef458e4af780122c72538cb4d16ba000496c8b610b2624c616a84630b8a182a3decbed03ea30042269195258a1fcc3eb830d120a11c44988beb169907d6004830f0626443c26d87bd02da05bc0ca81af0a7e11340fa8a1d161604a410487a10fee4aaa50ec037245d07d65898b3b03ea24824f0c1950f79275e270816c8cd719ac94c4991865e0e024bdc2c5253d20e606687928f7b136c3a7438981a60e24988477f85664bf23adc77f20e11d3630d80011dd119960048cd08003186c000459d8fae03d2000c0010b3914c60178325009a015c12e806d04fa048c038c83924cd000630d800100e2012489486651ef5000630d807112f62644000874d0f7a464a000c009000214c43ad497b80ae0acc4bd8d608eb71d6c7a249cb809211f2298c2bb0dbe0e4429849918eb635524bdc6f1064a00d4207840d01ea15d4238816f245225b48e34977806a015c036812325011d363ad8f428a631f8c5c540718c3614c4038875b1c7501c60048ccd1dd204a4018853100e23c92298c531001240b43fe84450e9a323c3328e6c8e9b1d346798fc310db1bc484c474d8cca3332298c0090c3614c46a28c63224e348a298c61b0b3a186c436800900ae00043a68b8b056e1f8c3b587d70a621b7c1c8453192ee14c48e349779c524264782494b89c2077c8b44919801232aa483c7f30fea1dac3eb81eb1242241407292da90db0024436861b1c763b6465e91711aa921b630d875a903b156c36984431876466c2f54807888620723fdc57518751ef63b487e117151ece88f8c1f0d951eb669191391b051d6e309859c8e9b3c246c381dd1cd91d0606993108de342045c5466580ae3fb4840901e8c27015c404459d80123332038c057050a01c47f6456f8eda07ac878448587160ec223ec2b9263110ce5cd8b9706a9002621992a31efa189c219800925463e2a219c6130865115623091488867002430d8f7a87e72d0459f835487972d245a3835485a3102421384390be2495c2f742a3808e4d42040c5450a6e3522004d1e700124a8c6b4861b1ac10026995808100120a8c6038c0903363ef2151c0090102052c151932b0076393c7c183f9030607fc0768ea285474b84040400980be02047ef90d700124a8c1688141259a252c14b828f05460f2c1fc82bb25c2066c2b781ff260e086c7de86ff164a30e460c8bb1185a30f4372859502f629c21e5c2d10102252c147829702824a8c1fc819b0436186c60742d180be02047ef90d700124a8c0a5911705a20fe4970856f03fe00ec7bb8e4b1ef23dfc0c180ed0a72201c74842d18102052c88b92a321ae002402f8fdf07f24b842b781ff0c360b4401d8f851d4a060c07642d18c623a0a0ffc1cb25d905660a58561209d045e34984c28103056488b811701020b44166932b254607fc30d8c35186e446a0ffcc5318aa446a0acc11701020b4499592a303fe454c77781590cca302460386f1106e14740688f83064306a487b41ff822e0204168932b25463bbc0ac82a50cca30246038e4f0e161dac3f992ab03fe11848a483f283ff4cac01d84551ea5056601d8f7b01421db43ec922b120d045e04082d1059a0024951886d03fe0a9408b9117008e0a4c8a9935106420f2c25d84bf0b3a12d488d81590e9a30b461c8c19187a11d42ca854715ed05660ac85450a9231320acc9bd143e16b450e411783fe0a94436808105a20b34004805f254602642198045028e454c14b82f5090a11f45fc8159018606bc967811717fa2c8a08bcf7703020a9401d87ed1ef215bc29d91430ac611c42618117114e17b223ec08105a221b42198045028e00248a9848505ea00ec02f92a308fa118406181df0e2e027c39e876d08e21f6440a8b232456186c5f3471782e6060474f447d8fda15bc2b1823513e61d6c232443380be0c842198e4b1eee461423080c3035e077c99644338642020416692a3001216840ff82a510da0b4404e805f086611848a480c303be06b474490eb132215d42d3897f052e0bd423e85ed07161eca219c43307f615ba219c7ed0076158c11a8465143a1fcc4f0876b267e027a190c00903fe0a94190439180761f5c9bf43218dbe110c78c911d26f615d4256902121d507fe004809d00be07fc88b804705260adc8a993510642118406181df170212ec43884d50e810c860ff8293056e011c9a8808122a6445c43682d1059a002425d911b0e2e0f2c3de832083ff21b404082cd00be4a8c1c884610186077c2d082bb08661eb40a3915305ea275c4bb89cb03fe168c87546e1888644521c8c86d00764a8c3f686e10721121615d84848f7b08d44e946e1807602840fe876d0a8a14fc3de87d90dc11ef601d88a1014207f4238876d0a7e15243ec840f0aea186c61747ad813a1d0674481ad130115be36a936d2122) (ReplayFast.packedGroup 6 0x244265845b0ba523c6046808900c6446a476c447058a4a92360ca7102f648f2293d1d123ed0f9639083e50a4e4a5a35ec69f0d7247f445746398d7a18e436048e7879e08540f648e591ca259c4aa851911cd239647289590a2623b2477c8ef05de0ba447848ef91de0bac47f4927a5561df487d41b38366249a000c1f10001215e240885696df151474245538aa62dba219c19f086519b6069866c97130f0c9494b21888e2c8205ec1d90179237e0ce88de9703028c5e64b79861e30d2138c27b04e12dde018913696eb4c9492a41278a3a049a5b9c05121152dc606681791fdd2dbe26a91c096db06bc0b3410780b21bbc22f860d0c0e0b1c2c98106924f42b429f81710252249a486c45f12192da62018bee96cf1da43b687e10fb22d8628685a3081d2d76816865a893b1fcc24e87f08f57103c40684f886c716ac96c4125878a0d8c13081250f552d660cc907496ab112c8c74b4d90560b6a076c03f01d90dfe155837e8f6f1edc9134b3f8022006404440138036004c0444b3b854e0aac7a64b378a420b72598c03b210a104a597c5790afa3562596c4470c912ca626d81910a090e262728388907700dc834883b20cd24963698924964b40ec0ce83ab073a237a579c45f0c151b0e1628af2893b1e447fa8458891f154426a90730dde123c361849c9647159c0a592609227156482046cd89ba137c21d845f0dde46dc2f786070d9a244a590c2c50daa46da58ec04323c515c613a85710b3d2c5e0d8856696230134192825a822b044c08a80c296171c445114523a3a2404a290d02307b2030a1b5c5230a42110206bc04704ae0dac989889101ad2bde22186d3236d2a060cc90e494e305ec04f49d788964652475c45f11d5270602591aa936b156c94649b180a24a9a3c0c9b505da26c21d5c19d02860eaa0c2c045061a0c4c0a0818485870d1419d82a105851746186831311610ece022900e87571204080430f980e1e044e080a3075605bc0cd82bb061e0c341fc83ad0d620ecc2e88b230076027c3b587f30ede40648538b110a862e721d5c30f061a0fe415d83aa87670aec1d949c1968e028c487c19f21c10c46223902e85870c44186804b0586094a41ac19f24a1209e2e2844323651e360bd90ea8f0318d45f647598536021232dc009000910ce187830d057210ca324c18721c91746187830d0576275a23ec5a90b6a2702219c3f907550f2e1878313039606240b243b3861e0c3436f81a307650e8e03e807700550a8e3eb91fe841b00ec87580a102de47aa051c635014507d62a2803f23e211d420e91d4834f112c8f840a397da07d45e080a316da002c32d8649034e0f2c04b83a3041a010c1518433009e01643c68c2517be163c980443388a23fd405b81af21f610cc5d142a3856a0a8a219c30f06261742106c3a31fea08340d3845108fa2ca40288433121d11f61d1845108fa1d6402c805116411d667fa830f062602dc87d81af0ba305b42708c0488fb069c1e58b170eca11f21d1c7f1041a0f2c0d385d1074606343ac878123722e223c0c45123e11d663138c428ba32ecc8dc8ba8841b0f2c0d389e11745069e0d3820d0797189c5ae420d8c4e08321a3c80b08a2024c2a2817509a213e42e887a6841b310c10689cb172d083622880cd0f26016461241a7a1ea2c52051cbc103ea2fb41a2834306760d1c0d3820d07962db40b981b10eb21e0415280a30ed23fd457b478185462f7401c8ff717e51d660b981b1106a2c72106c1a717da2f040fa8781104e08345408ba30e161dbc80c817d035e0c3c189816d09c20aec5858b7116e629c43ac4b0b899205f40dc8c3f0a8a29c427c4a81835e0c3c1898b37167e06e40b684e116b108361068b1494e31ac488e420d8f0208345d183a386860d1c187831302ca45643a7420d8e161dbc80c87a102fa037c1a28343061e0c4c0d68a7102da10a426484e1041a0b8c15d911d07460bf2106c2bb068646dc35886d5250a08d42b1820d09f22a0438a8c4a94e30aec0be870b0ede1e843b48ff514e217141a1834703da1c2c3b587f316162dc48dc8b6e9617117c38587691fea114405d8567058e1834377870b0ed61fcc3b790190f4205f460d8c270a8a2c44390820c94e329c457bc56717e529c6187830d16e22dd42a2861f041a2ddc1ef89d78daa0eb2413c1f51782069c3c0830f06262e8c26d816d035e2fcc5b6803f0ace1ddc7fa876b0fae1fc4385840d244a11c42a4916316c51ef615b82a28f030c3c3c08b83221e2e8a3c0c34506860cec1a383cb16da4d2c60041a797da2f040fa830f06260af48f38b1d16da069c5d189e118021d948bc878126a9069e890917b1706069c6004433a1f606bc2194781861e0c4c0c68b6722f206bc0dc816d09c22e4a23ec545006a2da45bc92a9246e01243f981230fae1e0440a4433861e0c4c5d989d7187d0a8e14982a283eb2f0423e81f517da1ef4413843315ed209e1878313169a2e2461090a71836135491d8b2e8867015c2198b3b21d21d843f0862714e110ce1a2834306760d1c99591710a3a2e4c2198b910886135441347bd88fa07d45f6830f0f7a443c0048b2516b22c2c5a6800108962d843138b5d14e22f2c3df8b630fea15242324b2589d200245978b2d18422c945da4b2f801213a49958b2f0886135457b8bf3104f13a422581270ed6))) (q (q (ReplayFast.packedGroup 6 0x15dc26283cf07da14b44d681651d163b1a2bbcc4505562d5a193c9d113b627244e98647064e27744218511188502b61ce839b0976282438484a901ba35241cc838d06da0d24056807f080a029c38188ef07c627544e889db1392273c34584670cce0c1c34f85770d7523be03f839906da0c94613808302a102b61a4839d073612ec5048709095203746a48399071a0db410983fd0296050c056864311ce31946c78b191af5239e1558f828c8727444ed89c913b226044e789d3132e1a7c38d91bd207a4a52056c15d015a0cac21284290c8614ac29289ad141d1d7635987cb187e11dc14e8a8e8e1312ec06e839b073a28247b0407f86da03e403f81508ca70ab47c146478e361c2456543e39676363c1548d56864f276c4e489d90cc24a6200bc32901e603e41cc838d073a0c343488aef098a09d4125829b0d5e242453288ef002d0a6e21f9278849710f421b802a81bb0e641f1824b04320e6c1c6836d0536004401280f3097a12ec2ad854f064e194c0b480dd0c8e19641958c3d04ad194e1e788e700121012193c4db09ae037214dc24b094a0f8c1ce839b049612c4481829b0ca6109c1934653873a092c258839b07c60a6c481850b086e0c9e346864d0c820d441b6814709760cac1378c348537092c10c829b07a20f8c1b68735080a1d74186883707320db40a384bb1e550a6e1f1824b043235241b686530cee0c9c14d475d864e0db46a4824b04320f8c33b829b8976156c14d800921ea002c59789fe853710141a4829b1545194e1ce839b049612c41f18c2107320e341b6830d0eba194c0a3832a86ff0dfc81f4ab584d613141f4829a920710b448146538ca6102432c804716ea3cb41378903887a142a3aecd2d16050f8e125821906da12ec0a884bd061a0c942ad83e3154515ce26286910eb90f8e1f183e91fce2ad21f1cba50809092e1cd838d073a0db4186850717b603ec1f1815108f212dc25a849f04260fac1fe890301ba2a8c11f824b1fce3d041a88c5519d215cc96e4f41869613142968bb687c70e6c1ce850717b60e6402383e31e5f0a3461343e387360e741c6830d06960f8c10983eb1fe60ff448187b5176d0f8e1cd839d0a0e2f6c02380fb073211e425b84b51e5e10f421b84db01ba09bc1f14f2f87360e7428380fb096a12dc23c849f06962f6c6a48399071a142421285291e5e05ac0b48025079e07b483580049e5f10b4023839901ba3cb41f1c92d07c630d2796c427085a09be023807721b508be192822f04dd3cae1958c51808e24b40444bb78d1a1a4c4d68bb718a23c0e7428a1091f323e42b14ef186a23f2227ac4f51c5130360338d86941328246064e8b94223a149168e8b02f605e46954e8b9b2605dc73b4e859d0a3a2c0aa898d0e362652745c9ef0e3627a2742c9a30e3626aa508c99313da05544d449e7931a1c6c4c949c79092210c35984ff13ce409c51689c7187e28424f3c9ed136630fc4f34d8786920d446c34e839e1a36340b98ec69b0f026413990229ab3019c06140f18306473486f80f09a930e741cc85ec88d711ac2434ce9885a109c1354c55887e10e4135438387820e0a629d2911091313e4c486631325030602f80c098970b9c4bf4c478cc619a45394c4391d21a1a61fc3652439297e4c985af131d16b62d68a5e987b0f8455a4c3b8a7614dc77b4c358b3e1d7255bcab714b5306e02580a6941f3f043178fd0941305bc5048a0e94371094214852e935b306c50d89ad0a22268250dc5130a2e286a617c21318530f3c0f44277879a09dc2624a5d84262972613c22b04ad30966c18d930c56363a523d29d02d6084c5238a5c984310ac9b54c1b9446284c28c89a294db1a3439fc68f0e7d291e2188fc8948b291c2da85a91489291e52385ab14d92bb62f8911d225929761e78aec948709ec2cf45ad948616b452e4c0f818e01a2581c46f0d5e19721a5c68f07a21312144c36505120d2c34a4aef879a1a4413c84c495db09940f248fd8aea16bc47e4ab98012002a55bca430b66297a55acab515de16a45764ab58b462802132c26502c9299613a8a6491fb23f42d8896a94d32ad455c8ab71605299e27984f11291299613d826e941313cc2788a08947717c42c34a37946e28e4532851914d128e628b851314cd28de51c8a370a2228ea166c067059a0302606ca0f131a13b44c44a0f932a283c2778a2084df03e4963426b84de09aa604c18322c9301e5e0922a980b17342204bf382fe448a41dc1bf10752fbe5e0924c97cf024c7fa87a5016e13248fa4bdf83724da25eec05724b64b125e9c5a700dd0d1e22881b1016e0d1c3bb4bcd808602aa5e0c4510faa1f647fa87e10fea159c913851308c909ae135802a977f110c26a86d324864cc42844bb988ea406a5dac09908c64042076c17901d92a1e215919e85070a0c79a8287197d0a0e141828519b51626321858894f729ec2ff8a86976740d417f4ab78b562ada55ac5b50b5216bc55a4ba98ad60f82476c1a511d92e961a4833d05312e8e0288b9d806a4aea24ec451093a4aa25ccc03b16ce29c25cbc5670efa4df25cac48125bd2e4e27089569723074c0ec9312971f00bc83d850c91af072c46b4b5580b2249a529c05716a928ce21d8946945f11c487e496780da22fc3b1495992b203945194959945e039c5294955807e23fe5b3809e8ba7) (ReplayFast.packedGroup 6 0x3c607891fd204d14ae1938153158e03c429585b5157903c633480f08a57210c27f85b5204e2b2a28cca4d0b6a28f21dbce591ae20edc77c44f186da0a0c1cc807d20b209441cd80a68507156c19280f301f20fec1cc836d0506051c14c886710d209aa141c32507f60e640a38283135d020e25e808284df358c7b082a71e4d020e13780fb07360e745048082891b23b42c7409b83024d9a041c30d0d1a09bc079839b01f20e341b6808301360c341ce839900fa1a04346826f01f603cc19284ab09e2050c1cd850701f20db42468425085a10a42958f81135a0d2c1ad826b05f512361ce86810d1a0e641868aed0b1504d61e88524813704d4186839d073201f4340868d04de03ec0798325095613c40a1839b0a0e03e41b683cd04e6025c04d842d0e8623144978e8315da23942c487330a4904d613780fb0956123428c80df07360e744be8989132a262c4c6810f0a2619a409a4519873a0e6c13780fb141109ce1e6827704e513c6204842715da163a246c30d071a0e6c13780f301f21a341b68083879e131452e8067079e12ac0a1868d03b6020c617835b08c214a421b8d8684df01f425f836d20b2199c137815086b70f443998404840f15d4103835b030626421adc35b091a13c402c913b1082391a278ce610302389a246cda1030236aa1adce75030238c2103c03b238e1da43b6876f1fea1f643d08413040e0d6c8228e251b42389c4208e3086b7370c77c8f1110823c02103c211040e06bc51c852d06b611d46fe8fa11fa621047db435b9cb636b473188411cf50c9e744835b1a6e34940b88d4684df0944862868d061a191c47840dd85563d82056c6ab201501f603e84b700fa03ec5ed839906da02b41fc83e902a20f8c14984b50ae502b603e8bdb01f611c46a4839907360e341ce836d0246306c19380dd02a212c425a849f03e2084c1fe80ac8387043c28981c2815b0c54056826f144227bc4d58a1908d7144c0aa83c1021e070e0e187990f2e20143e2848d0c7a0e0a137c4f113f902b64c78981132a264c4c685dd0e363a040568d9a81bb0c9c1cd839900fa2f6c07d868301ba0e740a584b1096a3144322846b00ee08fc023826f11062174278889287c7011c797432781ba352419383e311ce3d821f1c39900fa12d44e6432787360e6403e8bdb183603746b142d98e36274a0fbc237154501fe1e783d107da23e203ec2d900fe07dc07c832501e601f46a4839907360e341ce836d061a029c1f18519064e076c3208a05130e17740ba8d388a330e6c16c839d131e282c2798a2687c714640fb80f907320e6c05382d900fe0c9403e8d49073a0f8c52d8ae309e62bc228cc39b05b20e7410c8a0887c7352c2bf8d3e864f2d7c2bf8b4485b301fc4cb89fe83b74a743a08a5d03b610c421b8c0c855b11448c641f78d3a15e415682d907360e641b6865302a21c2406e807d0ffe34946a3807f0d3a0e341ce81f713fa129419383e30bb629aa1f1c1f713fa05c450a8d3702d21aa42728fe31b1a146450343278bb62a0a0fbc9a503ee263a156c2d907360e641b6865302a21c2406e807d0ffe2d5c03f8d49061a0f3c1568d71064e0f8a16cc39905b21a723ffc39b07320e743ff8640855b0e6c1c6836d055a00240088a5c8fff01fc34e839d0bb628121adc7ff06b634823ffc17f02ea347a329c39b073a086450486528f9705e469842a9a07e0aa46a8465387f21a7403e80dd0f96358c0ae86528f9701fc1cc89cc8d3b03746a4869d04320e6c1ce8a091f051a7603e807f01ba35241cc839b06da054434e87098086029a34ecd4b1b1e34a423a817f14b1194e7b082a91e4d190e3f2929881e34a648de869d157d02b601b80f080fb01fc6a4839907360e741b68709043202b4320807d02a20c944c381811dae3bba03ec39d07360e6405686410e120864321807f1a9201f40a389870302060c71282ab1c5d19064ed898109e6273a03ec219028e00241f480dd07360e341b682ad002201f41328e89156d03061e783cd01810ab61cc830d07d223bc1958641106e23c2056c7090432190c04e807f01ba0e641cd838d073a27344cb898f144a282c4f58a270cc21a7c32982ad015a12943ff8a15070a1f1c3e58477132305f477540ad81ba35241928991028e02b24cbc39900fe27341ce8a050bba194a384c07f073227341cd839d14121c224c8c3e31e6923be1498c508e13190c03f838d073a27f450286530bba289450589eb0e36198434f92991092210c35984ff13224872329c0dd1a923e0a321c36d0c86194c0a8866787fa08da329c39d073601fc32184bd14120e644e68325013a03746a4837f1f060ab4056464380fe190a323c3ed046d190e1b68677028e0cac3468399061a314411b83ed26250c9e9898c5080ff12fc1cd839d0976282403f408386a2291c2bb82cc80ff020c1fc807f07320e6c05384a9097603746a483270012002c6c786271b050c9e05683f906da054407983990736029c1f480dd1a920e341ce830d0c860d2c2628327188a0ab45ab4643814e0d4452385770c86194c6b1457794ba07a42308ef0815b0fe41b68151064a03747934083895212ec06e839b073a2824056834b0106084c1f5852d135a31042624083873a0e341cc84bb09520e6c50480ad06960c9c38480dd1a920db403f80a707c60c940a880832172)) (q (ReplayFast.packedGroup 6 0x3092105c36d00fe0e6c1cc8069183601dc192807d04a209ac000838d073a0c340998265167e12d42838a090416364c3188d828417082c0be8e770c6239a2105cf130c623c12099c3270a0e12d404488f100c60a0c138407786da01a403e825104d600041cc839b071a0e741868077093e12d403f8089167e29740318165069614b451b813307d22edc4784133880a0f347b1898318962602060c407084e142424340af919a232c884401784a2090c340830d22120a6c125801680ef09ac041839b0b1201a4118826b00d60004041839907360e7403b407f801203042024077930625fc4ca8c4f132626344c082e704c21c6c144406980fa0db40a39058802f1abc4844001800201f4099824d0b15000603e8133218a0e641c6839d223a1d041ce839b07320864258836d00fa005c09980af223a2cac86280f301f223b429a83df02460c34034842b19d201fc2b1834b098a10147f384a5028e181c29981af03ca000403b8b48800300045e7407780ee2f0c105879f0ed6464c58f4069873a0e6c1cc821909620db403e8017026602bc88e8b2b218a03cc07c88ed0a6a0f7c09185f1236e01fc21f85b9087215b462a8405028e08bc26282f5181e01a40d7829900ee2f0c1a882b1000331240008c1c86a32eec0008baa8563082c3cf879d0ed640c48c9844f164d0a665ab8b4116862d3c5898b5280ef0a645ab807716810a6604d8717179d0a0e141817302ee2dfa141cb7b02fa2e7a139c27302e605dc71142739d0e05f4708427187e62d0c0b88b3c826701f434083bf0ad604cc192858c826701f42b5821906da41640a88251097609c42cf40f1920604ca057cc2111a5005e13980f10506005c279873507f61c0c10c84b101060e641c682990bb60ac41a880af0afe2a6a057c3810cc22bf4057902715f21f145778853078e2b3a1c0c6bd07862bf42da8ab286a305d40bd81791a863bf44768e2485630bbc1748ab315362a54577860f0bf62ab214cc573151909ce1fd807d049a0a74135c07d028e4312057c3c30bf6409c42a91ba80ef05d40bd8b42802f0fb41fd84b100fa0e741b68017129e25440578ab1049a431407c80f304d6131414c864d00ee08ba057c39d09621c0c1418017071a2b6439a8aff09e220cc04182b115f5005e041838d073a005c56e80af0b6a2a72057c39d071a005c48e891b07f601f41b6824d218a03e4079826b04e5005e39a83ed07f6020c1ce8017161202bc26286910b522c1a139c147053102be041839d161201f405790c50b6a2aea057c351073a25cc4ba8399159a0db407c80f314ca09ac1398b071576182456985fd05de3d9a00bc28301e21cd41f68703043201f41cc839b07861a841c0883307061b9c42987c5204e05d40bd8179002e0f5426283bf218a09b407c80f30c1233a40578d4c87ab1a043268b7f16860c9424643bf810612ec5524017850603c40bc84e90e6a0fb41fd821900fa1a041cd836d061a1a442b58fe7098a09ec00b90592096438c2c3438381060e742ff85fb070630fc5688aef16090e0e1ce836d14520c345778fe7152d0e0627f88e907050ac61b284bb0d2a198c3308ae885070c341b6839b0732020c1f68283149a16d41df8a3c85070ac4186836d073a0e341cd808309621c0c1f687350506146453a838110660f541df8a4887031a841e184ff11d20e043738a510bf62bbc53745198d3e176c35c8c470cc22982158c38d0736020c141884910861acc27f82b104fa0f5434f85b50702162452743d58e0612c4041839b073a29cc61f8a628563210c27f838d07361cd414182b1061a0db41cd808307da0efe7f384bb07a90a0e25d8a5481e3020c1cd838d0a320a0c52082830a3203c439a83fb07360e7429587c510a61774577855b077e292c52483c7147d1776141851901060e6c522458995de2912295c2830a3203c439a83fb0736156c15883bf85de3d82158cb8914950a0e07883fb0e060e641cd82830a56162433485dd2532212c3d782b087030efc1c042b185de176c15880f9064a156c7d1929f04dd0ac607883fb043214d403e83df06da048c82c82310ab60ac404e83b68bbb1624141851901e21cd41f683fb043214d4041807d07360e341ef836d0246177434884c504f6005c82c855b05de0edc87185db1f4517762da85ab15b516261418083071a0e742c485b515b9162614187350e06162427f88e90706020c1ce87350b6a2c221c1c39d07861a841c190270d0e1b9c0a9850f185e29ec57785fb1509162629582830e06020c1ce8833187e12ec57a452b850612c4041839d0a5616d457d44f18d4213fc4748383204e1a1c2788a7e8a570a0c2588083071a14ac2bfc5b515ad14ae14180f10e6a1c0c25880830d3e14ac57e85db0c72210c27f88e90706409c34384f114f914ae38183650cc2314c94c42838a321cd438184b101060e341ce8283155e2acc54d8ab10786198490085fb0bfe2ab45778a948a3303c41fd807d07320e6c1b6824d218a03e4079855b0a320a6467480af04dd0a0e1c6839d05051466384826e89e3054c2878c2e85071cd438184bb0aaa2a64141815302aa30bc53b42839556409c35087c9109a46f455440f18e6a1c0c10c84b1010601f41cc839b071a0e7414190c50976156c2788519064e054c2958a8d15222a240788a928a5714ac2b9c5b51591) (ReplayFast.packedGroup 6 0x9e41aa43f38c0e09e4306437f8ae2167c204802a86bf1b4c22182b7103a17c488e8585219211e48b142a985520dfc6b342a986fe0aa2064c5370996113416a846306be147c0d780c9009e10648b792c486bf204c1af43e98b8a110c23191f9121234b45da43cf8daa0c94160926282ef09b40ed4131858217b203ac325264e0f0a036c06d02ee04c416e817d1d0e05bc03a83cf19490f9e2af928c879f4afc8d28c9c826305dc17483cf1d5604c43148ec082630ba40bb816f02fa3a1c16e83cf0dbe4c7c238855d02610ba617483cf82fa05dc74392e105b90ba617492bf02ee0f3c75142e9879e05dc17443d587fa244a1e7c16f02ee05f4743807505b904c64508bb1175e0a9409883ce80db01b40bb8e9c8263110c36f90b1026214221e9d2dd0dba11e43654385830601b40bb8ebc85bb060c0bb8e9e80db05dc03681831d3d01b60be81771d0e05bc03680758dbe110c2ae850908760eca036c17d02ee3a1c2ae806d02ee00dc0be8e87000a05bc03a82dd05d3189c75842dd806e05dc1558db905ba241407282e9241901d600280a10ed60e1403a8db880db05f40bb8e87006e037c0b783d3054a02843b681eb0aba49cc091806d00ae3a6a1e9c3d307f20f54995861b1da50f5600582d505f90f4e1fc82bb0dbe452c90b82bb17e23c642e490c507a50e1e40a8d2d08860e1c85a850a879f3aac1538e90845b08b407f41a5834a49fa1e3c3bf0be10f0e1608b10877f1b2436d89088777132c35b90e6876f17c42f786b10aea1eaa1d9c03b0dbe234c2f582a520390e6e22880b70efa4aa21c6c7df011e1f547fa935c870b1144715438390161e9c8d384f8870313840b3436f806a0d8e02b836300dd0d9629b84cb24610d7e3fb92c486a3117c3ea8a33056106460c884db11ba19b40f642e78aea41aa16ec05108a200d495842d98fc2131a158c7d50fb247743fa853526f90a6e31a8ee8853315445df42898a4207a2141c03520b647da139c575213909c602891f707764022135c5c517e109961b1825c8497408c03282fb20be1dd2117c0e3025e197c1af420b8e52082a109c3750f75082e1b0820307ce4872103c3d920dd076e1ec930e823f19dc1b7832a8233047c08c41c3822200020b2c1ab24a10546192810280f316bc501406980f22fb40a88b47234a01a20a8c43317d904ce2d48938821f12cc256874881f707ac2ba8471245103e61878c1681e720c444640c785ba031a06ec2dd25d5020e017882080ff00bc050896d04b901f61868313076501e60518bf880d30c3c5fc400180fe01a4000808307320e6c1c6839d06da0c3403b815101f203ec07980a700f20fec1f48a0901ba076c262807d0aee34dc7818d9281bb1a3c5e78c4d185a1524057ca1f14421c14511407d861a0db41ce838d0736020c000807f00ee01a40a880f901e603ec504832503b601f438b8eea80fb0e6c1c6839d015e216c42e8ab480f30e641cd806906da01dc0a880f9014e0c9407d80df00fe0004041838d073a282413789cf13b627244ec810f0cc64a64424875d0952273203bc07d07320e6c1b6807702ba029c07c905880ef084c03f8001010601f41b6814320b201dc349849f09520ff41cd838d073a01e4781839d07320e341cd83f907fa01e40878a09061a358c50481331d5a05940b480db01ba139492e8fa282670aac50281330e3627f2099c9ed141a1a7c1c2866923fa1afa087c9db05b2276203cca091f0d01de03e8143218a0ff410981f100fe0004041839b071a0e7403c8a09015e3e1c0878a21145628644f789ab1d0a01da087c133143e26f44f489a314261a141b287051d0a0c1c1e0869f021e288c457834b0ebe1f1a099c71b13da285c5088077135102be11789e7132901e610981f100020e6c1c684b500f101fe034800107360e341ce836d0a0e03ec0a884b5093e084c0f8807993ca27ec4fe899d08d6261a03bc3c1038501a60a58001010601f41cd838d073a005c03b8069064a01e4057807f085a10f44da8644815f093419287030d02009c2138437136a03040b58327015e231c46888d5117a22dc6238c3f09da190a03fc0170002020c1ce873f06da0e741c6839b00fa020c000801707da01dc034832500f2090c128802b049a1c0c340830d040e12d4254820b141208bc099815304961a142da89c5137226ec4d9866108ce0c1c34f929900fe1aea125c1530e0608bc5048a2b13da283450b83070d3e19a434584670d7646f403fc56500fe271a117ca0904c9082e1cd839d00020db4034832500fa094410384a9002e0fb4262839901060fec03b824d061a031483b822f1296082a117c4b50a0e0f7c0918a09049608ba132c98912fe26546278993130a4a643f28c3e8497092c23e89c2849716d417789d8845f3e647d08ef90a7e0eda105c1331489081e03e806900f20944126808881e33bec61d8ef880ff036c32e84e50dda07b40b4407986da01a4192807d04a2093403b801707da0004041839b071a0e74186801900f2017c44882650d2204cc2d6407787320e6c384401780ee0db4034832504d6000403e839907360e341ce83df183601fc105834d06920f3c1e883cd07d2005c00c8165064e141c24f82730a5a26b46b2401798360944091830d011212d425488b50a0e03c4193801701b605a4218843b09ca184492e8a09040e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe54636805721d206cc09487631b2e01cc51787b2872b15440b683951a3a362c00483978c6a3da21cac55102da36046c584c7041206a4695803f16ca2d8c6a784270812009c02c8527124e10346cb84710f65082620484070aa205b45b28b630d9610dc21385090a16131c6a782091a7a12b42408d2b02e2230a104c409080e15440b68b6516c61b2c21b84270a1610e421785ac82db08241d4816c86b30f84445420986b210dc013816b072e05b60b685a70cb60a94908876d0fb200ec21c8427081e15d42f5416d8b4e0d642ed83a51a062ccc59a816d035e161c15292110ede1e843b687d9002a009c45084710afe33f40c090990a7632641ca82088aff109c20484070d964b521d2c5a706b2176c7ba8587054a48443b687d903d600ec00a802722e248d4450840f024611c41168ba11cf90d661ac85a7054a228423883a50afe3da495f90d11daa0b0474b43a586b23dd42c382a524221db40f5803b002a009c8b892351c3e0e56091822c86b30d6415292c086b3161c0b985a7054a48443b787a10bba17ec2f08437084e007421780c310ba21fc0d783a9074a0e7c1ca8503112621bc43b88730a6a19a41ac866b0412212433d88f28bc3154426385e08bf7154426384e90bc306b442e45dd802a009c11682a524223dd401d876d03d6048c91a814719a9176e0ef816c8b5b245423f45a79eea0a94908876d0fb2169c2d682c1245637622d6c5a7054a48443b687d9186238222d3c587054a48443b48ff500763fdc2b381af1d4e05b621b816c8b0f131c15292110eda1f642c38c311e3916268538f128b0f131c15292110eda1f64160922b1dc515fe15d80092656341a2bbcff50fc24d1a24cc02f093115ce6b585518aa23dfa2b6c427002a02aa2b5c8fb0b6a25aa2a8c6350aa23da22b2c5b5111d15462138015057202aa27fc439085e13fa299d10d171e169c875452b807623fa174c439084e10bc48a82e8878f10e421382bb078d149e6c08437085e2f041588d9689ff47e462b44c78812005400e918121120f8444585a30b522224945888e84e30a1c13844b188c2026426f8c0488930a1429344139a6a348c0bc8d82870f18ac30f8faa870b1f643fa937c82db009c0b3839502d90e0e0e786a886af1ddc3eb841280e3013419282c1033601c20cec143090206741c3431387061fca06dc31301b6497219dc47516e50bee2658539210509e6226835684cb18c47b4400f8962093c36a800f06760d1446c80ad916a2a92007c6c9049e003c05684c7002249742958aa5095e307a056c385001e14d436f804b005a1ac405682791b0609946c24279809a012c69140ad870a003c36f80ad04a2011c127802d0bc215d420790eb0faa05bc3f0827905f613fc2c9853308a6112467792471f5914ce2c1859a89ff2a9425784bd12b214ca17dc6df009a39a213cc575005a103c3ef87732422179c1c2804d049e1f0c27889b704f20bbc17d8e5688a70fcc45a8606870b003c12785e70cf20e1213cc27911690e164db86310c6a16d4501873708fa0c047b44265899611d4841400f801e011c2e7830f04ca114c1c2804d009600b42ba84ff081e1f643fa92c519261f0c63344ff801e099427f8384898f1a4426344ff8b9e0c3c229804d005a15d420787d50fbe1f643f0808f0fea4b141b784ff0f86398a27fc453009635f2229c0ad0bc214ac27f4265801e0e14026804b005a15d4229861b081e1f543ef87e1011e09941b78d7e84cb1f0c1328e6488a7003c1c2804d008e012c2ba861b18d61f0c64b4385801e1b7c023802d070a15d422985470c363ee22a3c547081e1f7c2d5808f2005151e8a692d888a7186c67d43858b9e003c18786df015a0134023804b005a00442c185e10aea114c2c9852b0b3e0fcc2188463081e1f543ef8ff50fc21dcc2a392d91af639847db8df1124226c40b78b6d0709114e30386090892117c23182c7081e1f543ef8ff50fc2023c229854798f633945e08cf688a70dbc4238df0801f1b7c0568047005a17842ba800f0a8e114c30386090892118c1638df719de103c44e884688a7003c36f8047005a15d42c98c2b19de14ac2078fc10faa1f847d68453248d151e00786df008e00b42ba8cef1f8a0edc7d6400f801e013472544ff88be181a1dbc6f1081d003e36f804d049e012c00a800f0bc2179433c84ff090e11a422083b70aea151c22f87c31b09151e83b84f0876f17842f284ff04a2093c025802d0bce15d426584710d620edc29c86d51b1641140c191d8876f2a8456a85b515d612dc51a80e3076d14ce57285ab153d13fe1278475153e13fc2d58ae50daa098a295c691002a003c2c185e10bca4a8422086a70a3f137492e451989be497227fca9f0b6a2b9a272c4e5136d13c650085ab136d13962da8a02898f1a3455244c5894e11ba25ac547101d02b605684b1808e106a056c04d009617842f385750b9e12c42f2824f0b06178433c80ac89630c3c2588b50815b1b5435280ad06920cf42cf88d9154902b68da8015001e1a3c37d80ad236112c65c188d30f863002254cd931a7a05d46a744a585a624320bbc37702ed0b7616e87cb1ae112360738466811b0f7c179878080270a54023808d00260db4129447d8e72084a23cc4d50a1111ae70b806d1a6d119e1ae928e889f13cc70b443d81d2039444f44338d22) (ReplayFast.packedGroup 6 0xd6203fc07f04da22240e085a311150706204859e80ff10bc21c807f0c1a03c444585a311120b44060c5a9111d01fe449807f01821ccc0e042ed9ebe0b246ef41c1911e070421c8409085e0dd20e0c35b01e3102432840c1912601fc18a84390052005400e842f004e21dc43582ed01e207041b080c10e62182c44588830bfa3e7c29f8fa886c321ac17683b908721024217888f06c20dd61f0860a86c30d8484a887307ca2224971835b8b52222a0e0c87705da01a403f868f0812101c0e040f190d621dc1768069112601fc3478409080e03c40e0c6ef0dda19742aa887705da01fc18a8437084e00a400a801d004e1d2444180c10cea222c281887f0bfa13b47d240f190d621dc176807f085e00748118315087210dc2138029002a009c07881c111060304305888b0bfa3e7c7d4853704be3e920e0c56100fd03c66de83151df610dc2138029002a00740138ef710f607043a488830966140c07841c19dea21ec5e087030a6a1cc42ad84ad09762e5c4478ef910fe21640e0909920f90c5e1a0923e823b101c08e8496840b00a400a801d004e21dc441820510b10b4621c842708120b44339824914750c568c08409062a0f8444582930b52168c44782d111110c561838155111d0c1e2da886485d306e48aa42d188120b42170c637070d097e0d183e684730b14779407785763fe200bc077002d08b62238786843300ec20742178ce211f210ac3d105c101fe358807e83eb107423940d7861a035a083c457020d06ce21486cc830b05fc0fa4151830a1332074c7bd11c1030620483e080ff01cc38c888f09f201cc03f84bf096601cc06082370e3e2442060c315018211641ba807305d213fc1ad868d05ca01a41e38437084e0054013850302061c7c4a488ab01ce06cc53386b7119a0e7c074822d02a2390411c895c83671894739415590f6005400e84bf062d042e0df8e8681fb11dc3f587b88183116425c8437084e030425782170a16042c07e86570aae3f8a085c2e9112d03f61f58217004e12bc10c8437042a059c1ba868d003a128c090835504be20044398237004e005407f843702ce03f446d889f1176242c0aa80e5089d03f61838027002a03fc21380a9086e059c0d9843d073213cc45288e3128a0d740858467078203f21ccc46b02aa21820d9c307118e22cc44c88c907820d74085848d01fb1a2c7ff40c187f212e4060856d00e603a421c84270be2131c15440e98e3e2402060c4b9086e109c1cf83990a1203f4060837500e6084c0d986730e3e2334074895d14ce176473944ff8e3e25a2263c2370459116622c88768973223c38c807285d312e444982e900e512e603984c709721c1c03944c78e0e1c4c4b244b9897224fa22cc89300e6116426384f9897221ea263c0730e3a223a254c4070d06121a074c91101d2252221ec43d1216038c45244598e421cac4b2422d80520054116825a82a31024339858e818310dc33a80c081fb01cc00a802701fa041410c84b702a10efe21c842f076f0f349ab43b391fa15aa1d2cfe5075d0e5634786a512110c86453888e85d31c1444742d18ce61632116d28b04a506ce21c842711b21eec33985ea82db446c716415182a2258438c896482a31c7c392896e80ff24d438f893e80e705442a8807f18da00d40d98d9b16ca2d8c7ba80730872109c203842f0bde17c4168857524ba1a9422983b71b3901fe0a8822d1ed200ec7ba80730872109c03f85ef0be215d420787df011e24cc59a8b33077d01fe0a8822d1ed206cc7ba8d07050e05b403f422d807605440d98f75098e08b47e68d071e3a45c44eb8057216e049c7408fd91eb21f5c9a2422d85ca01a40a8807300763dd421c84270bde15d420787d50fc208b45c5861b19e908b603982d10872109c2f885ef080e10bc27f925d0d4a114c7c741b383664cac2b9420983721b620d9cf7502a215447b481b3163231b20d9cf6900e60aac434415182a23dd20b6c2ab1f19054626385511efe028c0398439086e109c2048407004e05446a78bd902da3c4c19086cb1c6606cc0b782e908fe142a0d9c52b1b92234c32d416d9efe154426381511a9e2f6405180730872109c8538e3302da3a1c0bd8b9921d608b46e441519efe112c2638551014601cc21c8427002a009c1048b65072a364c0d98545237234ac3f987f1028e05b440587910fae3fd469e84a908b2134468e84f709f2196c23886b10be605442ba90151ab50e567bf855104122d9426380a300e610e42138409080e009c19086cb1a560e543bb87f326fa14d48e788d31a7a196c58b8d1c872b154401f8b65098e028c2138409004e1e443eb840d08e21ecc2bf8d97215a34f2104c02704120c847bf851d0076082426380a300e610e42138c4d02da3b340b98ff721d6380c116c5750bde196a104cf7f00e610e4213851d045a05f44aa90eb0aea17bc32d800b04123822116c439084e39dc1d9865b1d02002c104c62f1ed105b600a8027028e063c1c490d9121101ce0b6855100e6364c6c084c71a9e005401382091b1606cc69591b9045a1fd4091814703d64b6c636420988e205b42a880731b2636045b28b63098e353c6c581b30a8a34ac8dc84830fe6242440583891a7a12a48c541b39a9e069c6c540738aa205b46c08b6516c6131c6a784270812009c1048197035234f4695803f1b16)) (q (ReplayFast.packedGroup 6 0x548e9432d802a1a9a139c015236503fe00a84408057005401540818c4e0202064c34f0002470a040c08106c209cc1df8361078e0d8413980c900120aec19685c5072a03fc1e483e50c620f9c9b686d50aea2cac10c89470fa90f9e2c48e3287cb370c8538da087930a4c15d92f50aea43ac0b780f681ff3b6c07f90a71c410e562e282bb24561f543ec86310fea4df41ca83b90daa2cac4a38dbc87732dbc789439586a236f207fc045007636ec295816f09c618c40a380d31dc603fc1ba84711dba2f04206432d86c209cc064800900760ee40b78395076620f42be922b0c362e9c3ea8f111b8e4b147fa817b1e2e159c74384e106590ece15d829301ed0e5630d8f11214e38c207bc04526c9032601d82bb01020ecc2e28bf1195e429c64380c918e60e54295922b02de03d465440c98b8a2fc465790a7190e00ec49882d508c6164c30686e3019232c45e59265196e3a1c9be80f714e10f1e36f820d88960f1c15288a103fa083423885350ff50f1e1c887f326fa14d49bd43bf957232ca1dec7e30fae08621dcc52b0c36371a1d9c0810c3632d21d4c9470a861fc49be436186c235021d0c5752126251a1b1c6f70c210d861b1844526360d821ccc81121490d8e773836100860e6489483630572272c38480ab032610942148e8707520d9c1d08e228753189c78743a1a1320ac477643999dca0e643178eee87332c741b0439586a22f04658438f86a2405a1c3c47509ed0d8e1b18dbc870320fc3f843758b8a041a1b3c1bf01810d8e040891906c5045600a926d08c6451402f80432146031404b902d104e07a41a081150eb10d8e1b0804323c600120b0c0152146111c5da816121c90d860408caa86b71a44994427588be13542a791dc826b1b1c2ba840f05061f5413e8275128e181409a82f886b3144c8e5408181020854773432180661122183c7f10fea1f840f5836284eb015c7fa87e1241e1b3c96c4081860e09cc040936104e90c2e2d192d884eb189c6a54081860e09cc77382750c3600d40408443061642ac2ba8546862b1f543ef87e1011e0dba185c44b1a9a18c45f58f1f08ca14d4101408180ae0c2c04083150b56168c427902904310c5602b92d90fc61fa43eb808f061b413410c40818b8a112c6a3863117d6353c23280811796041c685430b856e112c7888d4d22ca18c45f58c0902f64b140b78f1f1c623a1c78b83fb0daa0c94069815f070109d67738273060e34fc865861b0c620a947708ee315ee09d2184c43f0856123a183c273060e0c2c22287fd06110c2e7738273060e0c24186861b06150c36313830c86270ad416a846304950c3601a80570896028c5ea8f0f0c622fac18d8f1d258a3c5422f830d1b8a159c08381af087623aa186c2b505aa092a185c6271e350c263138ede860f025c1398ee7057a0c1c18480150896028c30d863117d61194185882715ee300a185cbd706be3c7a184c2bd0c3618c47708af71dc50c1e22382731dce1ff413a42efa58a14dc189427588963b6c30d863117d63b8477192c50b8a3b740838bcb1b7509ce31a8ee4845f13548ce4215a45640a4878420ba2ea4b12104c3c31752499a102c30906161d2a101c6d308864dec15287d1041a10ec139420181a606347928203040224ac7934203835e06e41c08f28840315145cb41f980b2115c3c980031fed070600a827504f600aa056c0ad1545047608e8173079104761c78e86822f16ac286410387fa1d22073c1810411030629b8b968153112c9be916f083101fe1b38201045d01ce136860a8053329467c8cb3093a31fa013cfc31e1233cc89c8e6c8047064c4bd401d859200ec8664015804601cc00e80c100fe005401380a910ee21bc01487271fd6223c43084af0ce212f443f839510b2040c1a180e703f246d42ab8b7c815301fc186867d072a00a60118073018221dc38a8896804700a42d480228053007403f8737111d008e00e807f0e5a008c445401d8052005400e802711060854039807f0dae02a2078c68d022d02a603f8015084e03c405583a9015103c6060887701e201fc1d480c1038201cc978807f0812101c08e80690d89070610a8884823b0bc443440f180fe070436881c1018204741028225170201fc21b842f072a221444b820301e221c45e842038812101c36241c1910a0854039411d818201fc21b8029002a0074013887710ba220c101821500e61b5408e80690e9e2e045bc85d10c5e104c0368b8c823b00a40138015003a220c0e0821500e6030443b885d040601fc21b8409080e10bc36283950d1a21c444b888f077a03c41058bd110fe050c254811c842b030439588768383030443b807f0da219c40398729111d047600a8407004e22c424340238812008c2cd40c180fe0474352868f018209f420484070382197433c86710765070603f806905de0e84434411d823a01cc03f88970e1a085c447411d818201fc39c856481e304740e040c180fe2194183821501e2225c44583150e72030218ac07f00e61c34190430790ca008c1df830706e201fc21c8409003a10bc39791b5080a460c3ab8374860f10e4204842f05ea0dd208ec50f0a22047444042d18c2a35da0aac7e1248d01fe03f8155111d01fe03f83068383145c430402388720054011801d085e009c1f9837f0c0d05560aa807f881201fc168888f0b52) (ReplayFast.packedGroup 6 0x69424e8e1085df043404081a505de0e341c784170c4e186c185841d23ce00246ff441d834a105c31384cd08390c2e02b90e902521d8490a87e10615133667c843d19f510766e88c7b0afa4c7220bcdab0c36189c73a843d1ce50e3e30d82ef099a18d43188fa516423da21c6c2ef021a02040d28059124e186c279838d1c2e3a4c7638ecb007e11241c78ca123ce0c0a1c6c1a5162e1ddc3bc86270fae07ac181922b23ce1072177c10d010206942259177034e1fcc5f587d72456383c644849d0086368c8f1865a857f2d746d2410d8c4e0afc7c1902d02190afe086804b24de04340d2902d000a0afc75885111b72188c5e08ed306a23b3a15fc4d1055a00fc84c8475019a05e43ea87db1fe21e1480c819f057e3054077925309f50ab60d28e4e821b043428b82151e4d099e066803507322f040df890501ca0ab2086c517021a0f040d28e11061e069422582671c820c846d783ff17ba39e2133c30f034a111c15e90e102de099c177838d042a368a1c6c3ff1c990bbe15e84470896134404a82ee84cf00d41c6840f0aea423c30d922b1c85043628b810d04ce0f0618a909884cf069431a8e12821b00d402b844b012a15cc84c8475019a05e467590650faa1f6c3ef908d1fe21f841028785011e15a460a8419082e2ddc35183c10d1217e4133810d02561f042e1457f8c6a39722b9c1a50c6a149e10a8e368a2f145c2938ccf23ce00241818dfe8adb423c1a890c0873301641cc456b9ce6479c64845278a2e0c3c29390990faa1f647fa87f526fa4b1429a85430a8e15ac1ff856d23ce052c6dc8ed5269e413a2b6c7d518e215dc1a88ca68ad7328c8f38ece8a8f0fe407645278a2e06942938c8523ce386a293c30f034a151c1ff852723ce36bc720922b0c360d4473f4547834a149c8f380091b5e0d9c73c4517834a18d428b854721ae15b42b58e131b6a42643ea857706a23aca2b6cf35040237a22b5c565104a03b42a183fd1ed115960d28e468aa30dd47b44547906a337a28bc635034a151c7568e130a2e3aba2a3cf610a8e209429b88351f4d151e0d28e5b1c6e14ee98a92c48a4f06946454517a3de4b12288ce1b21323b220d2d02b034913fe02c89270c363cdc1df8f3a89f3061c86344f78faa42620d2c9cb03490d8e7eb8fd1269a0d8a181c61b1fae3d349158bc106a23f420d2c303034a1332279cf27040348ac5e082008607069418191e70981080630d863524563e841a88fa4834b272c0d2830311da196c26341a59396016430d88ed0606112c27980810a8a45dc1cd849d124e02a43f987f1035e164c3eb8ff5245614041638201034a10a421591971d422bcc75242018402119a279ca8109be0574276c62709c718d479c44df8852109431a922b17820ac43138fa688e71d84826430393960c0a234c081089645dc5f58cd086070c0c23484bf126e11ca25fc44b010213348bb8beb000a31fc25f8059124e33fa181c46908360c0c2668b590b1611cc84f89fe899b18d43138fa28607272c23480050606131e31a86271bd90c0e234844b0c364c345f586350c4e18c49628fab1f4e0c0c7b44469809211a489484c18c6a3d82234c3110102112c8bb87f30fae48ac5f5902d19710f7e0028c768697320c4118c7c8607041c215902e81ff117c07f42778a6a38aa134cdb1162e3872108c2c123c9018634780d324d2410c181846912ad006e14987f10ff23fd43d18501058e0bdc1ef8211024638b400d806100c624b412988b5069618420dbc01b00c209dc12941b59f02041c7c340ff89be173407f412d8a8a016404981a7237202a45cb89270fe61fc434481af036a06dc3eb8ff50fc214049138269025a329c64b91991a0112fe2a28c7f172e069c0d78029233232520c6d0e31b4a06346d944bd9ca206347524353806a2f121a6cccf034e322a0f2c353069a079443e449389264d32254c5c521350d1e222809704e6113c2e585cd08fe4bda11cc4e9068e14fc02b809709520efc11c876321d2401472d423980821f5c2078575047112a600284a91b5d12ee02186c289731b4c536881c89631d3400244a98082015c87481290ec6294c3eb853f120a381423892f68947135423080fe887301ac2ad844b26fa294c3f987f102461f5c3f08905239611c4244841b09810d1e019805701524df43fa843903d62f4c5e242d18c5e0b42100c059068e069c74682011c69123632d8dca88fb0ae40c9870888cf01642a281a7172e249c24e81af08cd11de32d8dd488e715e42c5846b883627fa233ce411d2a46647a9435b85aa0d6a22cc6890d161052227c45f23f621c2220c12917bd04b601a8a53120a081409686e8887f46e40208ba6826f171421f8d15026e249c3f88d8d26fa0dd42a48d92887f24c42c980a90a9214fc6c98bcb1b1910f622382bd22d910e601a805708961fcc3f887f50fae1f840f58905081e472c96d90e90b024d020a2c74d1f0904de02c8927128e117c6c640cf826e0d540a280ce886f3d3c3118f34885f117c8fc900b01fd109e6f0877106ea211220eccbf1c7a04a496d408181023b9a209c2b326a5102615d86c9236d005600a84b0880f00548364207802a081a0e1c0150385046600a8118874700541d14111802a04421f3c01517690f9600a900686d700541b540d7802a035a1dfc015104d0e5600a910886c3))) (q (q (ReplayFast.packedGroup 6 0x2048bb81850fe23fd43f08161031a36ba0b0c1a526b249ec72790e3088e054c25e83e51c99047e096801b0c4e2cb408f814d8c6a0b9a08fc01b025a19242148425165a189c0d28635023d04b60a281a508960534313816101021514232801b0fe2054c7fa87e1030a11a45f5844704d24d6493d8c9307ca04b20b0c14520ea061c00d414d829a189c0a2902d097d05363138145034a006c0c390e30afe426431a831519bd05160a681a702c205140048de0828b058413381a7029a00b41a580cb08360f0421e81448783162c1c7c57d13fd0d2e10a8c7a82c3069c0a6802d1bc20d2c00281610c6a186c7d2434b805a05340d38de1019602040d286351cb20c2c66d42679e4e069e22581a707a6069c133814d005a11f4016818721c2032c0d2834b18fe36bc84c87df0fb2023c3fa92db26fa4b1409185350a860e3a1a5c02d030e032c80b86150fbe1f64315808f0fea4df49628535071e048c96d834b19010e3e10e8225039e100c70341a784ce053401681a508960e3c04091770fe61f5c1e08009034d0e3e0658187078243843ec8dd50fea185431592c51bae37644118dd284cf0534016844b071e099c1e980cb165a131a133c38f005a112c13380cb07a7020415ed31522ed099e313838f005a099c31a844718ee0e941f282bc871f00b40d2844b071e0f4c23b8b2d010245dc3f987d7213218d471b43d3871e173c24643c1a132368a1c7c02d034a112c1c780cb010245dc0d3c1a717d632221c7c6351b990e064118dea857b43c40f586350fea4b146f542678c6a37b20a6c02d034a0534040862704ce0c0c22383810782479c15e838f0c360c2c67d43c1840210da1c0c14d0c4e02041338303088e016401681a5070208041f291e7124e39c41858cf687030534040862704ce00b47a683811e96111c1f24267889645dc3f987d70c3648ac22591770fe61f5c02c8927005a069423384472132099a1c7ce750c2615aa1c0c1a51c7a189c7a6814d010201649ac86350ef23cd40f591e721d232fa15ec059124e186c7a583e51e9d099e7218e4107ca38fa0a6c02d034a061c0a690e10c36189c15e826708fa3412133c02d030e05348708627034a0af4181858b04ce15f44ff847d0835099e01681a51986099c72042bd8b1601ac20d89ff057a3d341e08e40857b016428a9012829b189c0a64267a13219243ea84250856251a0a6c14d0c6a105a0a6c14d04ce18d41908f3884cf01ac01681a5088e0f9431a82670062112c2248f3517ba3cda0a6c02d029a18d466f8f3909be19220a6c02d088e0f9459686351976301c66e411f9cba3e8c84c8bc105623e9a016c627005a0e3c1c0811f00360694751814d057a0f4c04042bd887a36ca016c381023e06940168081057a0f4e185861b1c390af601680810702047c0d282bd0616386a15ec02d01020e3c1c0811f0036069404b82bd077e2bdc708803102522f7c3188ed0805b0e3c1c0811f003611140d08767029a270401684491d290e3e31a811f1d310e061c0838f23ce047c751438f823e326a1c0c01b0c6a047c1c08eb1193a18d400d811f0102025c1e98db5022a0e3a1e9cb551d5e0efc1c7c61b1d650e0616b81a1193a4384652436f888a1ff2151c47105450ab62e583d2823f189c00d811f07020dbc15680cd02e20e3c0048de3162e0e643bc87bf24f6489c3188f8b1f123e34244822e871f047c1b782ad06163342156c2ad06df0dbc1c091e7023e07c41c7841d099a1d341858cd2899b0c2c8f3838f0c36320220ec2bd23ce006c2228097087a0efc847857506164c2463e436f8702047c0f8801b034a0dbc20e84cd0e9a3942266c61b1b61107615e91e7088a025c21e83bf211e31bc6d6857506a50dbe1c091e7057a047c00d81a5162e1de40f587bf24f618c420e836f192d107657b8e528703047c31a81a507023974173838f807e0e321c0d02d07010e3658b87770ef21f5c3df8b608703047c31a83810036069404b834d0c6a006c08f8097007e0e341c784178c363d9a1d2c61b1bdd0e3e0f88097022a0efc6e68deb0afa2f121c6cb1709fe24a43bb434d9c6e010430d857d1cbe2f141a64381823e18d41c0830b19910e0631a8564869b0efc72d42ef997600fc30d857d19c22f141df8cdc84cf149c646411f8036020487a826700360b5c31a82ef069a06840d2844b17d618c49be8f690a6a1b5c1fe87450e92047c1d2434d906a0f7a177c26700360b5c31a8cc906423c82133c01b03420b5c31a8445034a012c4e090e3112a337c72e8ded04ce3e9c2a98471062a47fa173c0051bd90afe8168004844f067c4bd410d86ea331a014c3812589006e086808105de006c15f834d0616189c014822716ba479c6ff422798f61d342664029821a0204177801b057e0d3401f8627056a0164493802923ce1ff47648fd1084a10a433f82b1044e0b9c2074029821a016430d8081124e02c4177801b057e0d3401f862706160ad40148cf719f6111c2b6434d834a40b43138e72857f130400dc2ef021a02040d2844b22ee069c5f5838d00360afc0d2834c84d309a45ae91e71b5d09a664a84470ff9006e15a844b22ee1fc43f08ff50a8a012c0d280b100b2249c24e927b04d23864642845f20ea1ff40b7842b00350e3608681a505de02040d3844b22ee2fac1c68635191a2d746d3438d834e) (ReplayFast.packedGroup 6 0x135c92e86311ed2110c25442018c6a08e20e9c32503364374080802508e2233c1e141c98c3604da065c1c106fd028606580a1003635420d2cd97077e364a065c2150142006c0658c5e826f006c6b440cb83a604dc1348201034a032c09b80a10a861514040922b0faa0d2c0ca40cb839218c4050801b0c6a032a134c61b0142006c915857d034a0aa43ea843f0c6214d47fa8081164636720e9c1c904d2171409b85cf061e028400d82010562002468b857d034a117c21f86310a6a020468e814b121a1bbc82784a50806181c0e987470d3210ca158c201026e0ac4040854503490ac6050801b0c6a343c86b8d7284d3028400d82a90c3609a2100c1370a6e06961c2922a826f006c09b80a118bd04de0d280590392028400d861b0c6a080404082b11ae204dc6c842b18402020430d81a500b20724050801b08960104915838d124e1f643fa84650a6a0ac41a88d648563201c69d42018c36069431a863103e2112c91587d50fb22f047fa87e10fea159c280850d08ca0f142cb854b102e1ec416541a58142006c10081c90b9e0c3c050801b055218d43188d711696343c7b484430132123c020857d1ae62f1404090d5029610040d242a98142006c30d86351aed09de00d8d6684df080462f426998d6002468d423980363572117c7d3045e06bc24487b70acd08060048d0c83930724050801b0c4e31a40048d190c3648ac0a98d988393028431a8238836b072c8ed410d85a60d547f981c8814304348b2802f08960284183846502a313bc18a924c8143043486582a5005e028430d844b02a206d4318830708ca14d410085c517e23d4492282038aea0c5410c42019e9e080c7ad41b582a218d405083c71e69054608691650142080431386311e9a3d64005855b056202048b88c331c81043605081b5060609dc1528627055209a4853851d010209bc2958b9902de18c40a88cc7021a49141a6cbc10aea08620a8c14b069a2fa47228e97008a054482384ad26e10d662b0917284df0a9408d8dca810f033c256808684d30c0c0da80a10c4e0aa41378269197e0164295816f0c623d441ba8f4b124e02041a6c56123d909de18182e500d209bc050803b0c4e484415486310eda1dac5b387d90fe609a410c92c5237215d413b808107fe4db46ec434ba2b60562181c63104de028431a8f3519763da4853851d1c6e0204173c14707fa066c2b0822484df02841378627055209ac0da42a99572330a137c3c70403028427641b58142186c2258cc5007606d47a7916b0102052c31a86311e763d6c00485610806375c112816f0a5506d6050861b0c4e0f1c7ab40a18142015c85b40a18142112c01c86270c3609bc02c82010102249c8b5863106063e142e281b4840309bc05882010142186c22582a919a648ac00587d50fb22f042e289470fea0d44212846519ee01dc7ea42a984de052c225922b0a561f543ec816f1fea1fd42b38e0d08c909be10080a10072186c225826f010245ac15480090afa43ac5e2816f02e64d0c64d889b19ed0aa62258039010245ac0058e0124561f643fa842708c909be10080a10c4e0c3c30d826f05520b9c91587df0ee64844152811b18e90b9e6408cfb24560ffc3ec8a571a010aa62be82a884df112c0a5922b0afa1f6487587f502de119429a936e8403028422586350072186c137820122d60204664844b0c6a052c915852b0faa1f640b78ff50fea18c42b384651ed206bc29a91f284df18d41a5826f05ce3322137c44b0072006c040916b04dd0b9e31a82e7069a118c46b8f611d3215f43c6434d8c6a37a4915857d0fb243ac3fa817b0c624b146da83811ed10b9e6f78fa521ae48ac9018fa88143028431383c70cca002a154c00b0b16002423540a185ce006c05083c70551028601c8b6701410b9e313834b054e0f1c173434b8072433a1a3c7af0c7d0cd620186ef020e1d1c21d85cd0b961a5c982907286173fd43f083590acd0bbe1ba845f075231b2168c2e500d20ffa158d32b05460f1c5928e40854705bc02b803b120e01b49be81cb066a136c29a821d084a048c4b342779ba6002466042699ba2002465f42678576477a11cc01b1aea001480b8d0f05a22f041a88d72834b157c42f419580362f041a88d9682c303341cc415380362f041a88d94828b04247b4413f835e412208fc5c512190436661810d1981032e2a88d72805b09dc040401b805a43d400d402d803600b49368635003600b40ca81a5012e04fc871811f019602041a6830b05dd047e0a28635023e0e920a2c01b005a49b431a811f003600b40ca84db088a0694225813f0b9e438c1f283e71b9a37ac63b8da7124a08e47b48dbf0a7a1574232850505461fca09fc11f0c6a189c173412d8aba201a08fc01b02ca006c605801b005a047c16b808113c2069431386351e72397401e861b0afa3eac5e28fa70a9e0d1a08fc01b005a0654222927f0c4e18d4271832119bd006e0d28145023e006c313830f02c201ac09682b523ce054c00482930ad6311404087fd1bfe1094214842b00b2249c01f861b1fa20ac4207857520d60f8c49682550ae238b41b6813f06c6446a0d3c447179906360028dfe82c3189c00d811f028a06940968153010240b4739830b19f1054e0c39074825b130408fc12d023e11f400d411f8c4e04b40a281a50896006c0a98b5d023e)) (q (ReplayFast.packedGroup 6 0x62e0028c7e82a7054c2e7801b001e001431783df1bd2429c0c281e51b4d054e0a9816f0036003c050803b033a07940c682c101ea1f7c047853103150796007803b02de006c050844b0a3a05ec0be8081054a03d43ef808f0a62326c0d9c143214106760a980a1033a063416081a5036617b436a81c98c6a09920d9c203001d069600d8cce833b003c00d90a7191605440cac44b17d64df20bec8a109de07f20a9c01b001e028439e91c721d611c43b585750fe64df40a980810baa0284007801b21d615d40ce817d031a0b042f686d5219606520cec00f003643ac2ba82a502fa06342f686d5030a065666d863719f9062e31a8cda830b4594007417d801e429c8e387690eda07ac875801b05b218d464641538a3a049c2a4818d026a33f20a0c3250336437200dc627003504de0d183eb043d006e30d801a81ef06040be8e728037006c00780090016016c09b80f702a605bc0a0415381420adc0078153010202841498be082a706040be8e7481ef03dc05085c5056e234a07bc16f01ee05061d980a081ef028400780e1010206040be80f700b2249c738863106ea39da07bc16f056e002414980f71b5504de00481370282054c007820d0c621b4c7054141826e003c05082b70a56002400780a11c02147431880811c16100c92f4137814204dc22190ab0aea05020a9c52b001d0506875800e826f003c29580a101c202040048de10a3a003a08ecb3720450306199864b018103c60cd83c3064a050495740c18666118c1f390d70c9e235c273409f8aba052c0c5821c8037006c04f805b001e18d47d580c10102003c3188f69045e46fc7d3847117dd0306295803b1fee05f4758892b1cb9027e00d80c100b70f1c007401b80b6020400d809f0c6a003c0508fa31732429c75880f11cb9027e00780a1013e18d47d28b99214e3acc72f80f18282428204fc6351ec20994050800f0582429c1ba83cf248a0d3472d405b801e016c00d800f0a3a3e0c0078059124e147431a86310aa23e8200dc01b0102027c31a8f66813f0c3c04f80c1800a378a04fc5c5013e18d46ed409f81420ccc23191f88037003c00d851d0319006e00d800f00b714747c2401b861e171431a800f0142006c225803b0a3a37a40608e59028e03c404f90eb0e7a1da43b5857b0b461f843f9841508324aac02d40f183e2428408e40c18c6a18c47b4882908c6003c28e8c1308961c2c0be8769143a43ac39e87e10a6a14fc2d184711f42105437784890a5a0fcc88d80f0801f186c00781368147110c5c3400f814601640c2800f0036030431389271b29030605181850182006c11781528147006c6868195014600240c28627001e006c2258d9518d22fac95540a38c4e065416a8099030a030400781f10146006c5af8153091e10ac4864195803634340028185833a0164060844309d2003c0f880a30142006c3188185056e42ac90c8af70aea1b1c5b2925d032a249c20581a51b2e11c400f8c1e830b18d40ce800f003606145aa8d72830b003c0f8819d0162030422180a30142135422f83bf07ca21e40f283bf003e117c26a85c5088606142c187b30a9e126c49e847e833b0304221800f03e2028c050801b033a0adc855921915ee16142c186c707d208e20cec0c10886003c0f880a30142006c31a8214822719b40f6811321410616160935e8183072400d8d63001e030402c801b124e359400780c1089645dc3f887e10a1a164c7fa8501058e06147f4801b02a5061600d8d6301820164007801b093a0e6c49381af030a35945c98d2e830b003c22591770fe2030402c89270b8a006c4a3845f030a349a060c0c10036358a0b0c6f50f1d030600780c108962fac8dc41538c4e0672078c55501e2130c34c9112826b0b0492240c1803609bc100400f8c4e08040e4801b0366003c060813504ee003c01a81b304020724060813502a6103c00d819d006a01642258439061611ca09ac0350142171415b844315ee42ac90c856d02690306007801b0182363c5ff92c526fa36542a182691b3503060508201056e07242e2800f006a06cc02c8315081e15d4849894708e5003e0d981c900360304007816104ef3654117819d8c62366a0b0c0a10402006c0078c69052602040238b5f018206cc17280690aba052c84480191286177c1128d2902de062c0b08d38801f030410081c90102028400d800f0886486415b8af70aba0674074844f16b506766368c6703de0efa007c1c9014208040608443215615d40d9808100362f04205840f08e200fc22192192156003c2c185850aba0674074814b01e10676586819d18b503060d9820105ca01a404080a1003603045af8c691b1e09dc6ca82691b36150c5cb937d035e1fcc3eb90991a524b340a089430336086a134c01b16be06cc10082e500d20724134808084ef02840d9808100362f041b390991a72052c8508d28818306cc10081c90102028400d85c501c2319406082ef18cd03060d98bc103921714040801b18ca03041b392c5213206bc62e87f118b6251c218904884d3155c19a41b38402072404080a1003609dc15b811b03662bdc11cc6311a3906ce00d80a1010207241008277056e046c59c80e918b2171417280691a2a2ffc962937d1a2e14d42a1845f1a3a100c48686ef03661294167852f0a521d1c34c92ce842b2d2c68783e709b2) (ReplayFast.packedGroup 6 0x479c691803f213211d40b387d50fb610c422f8ff50fc240646c285010ace489c28684cb2222429428982c7035e164c6a28d3523aa18240ac816f0dfa05a2037c00f1ebd0176007802d1ebd00560c685cf002a00b400781b501f6074c03782bb0236003c02e857d245643ac3ef8181011e43c4656405d8076017415d800f17c632f476c818123d243ac3b4876d0aea1f840f587d926da17b40fa8f490d6212d20e9c00f0012377a07dc2bb001e0c941e480a9126231e401d805701f607946e041b580d2003c6f381d31e6615f491590eb0fbe05ec0c0808f1d563bdc87881b519b1074e01d800f064a0b040e98cd900ae03ec77b81e58336076e298808f0fbe03d207dc03b030247a439e90eb01f61db20e9c00f18220ccc77b81810e7a43ac2388575028e069a0ced22b1c7506362e78015001e429c7254185a14e395a016c00f1eee00b401381850315028600780a08317003c0c54185830a00b401381d3033a06320e9c00f214e392c0a390a11d3a47240fc876d1dd21f640e9402d801e3ddc8168185005a010c0c284470b8a003c16288ed004625ec8db816f0d62392c024c00f02ce012422f8b6a805b003c0168321199906560078f76830b003c2e780150316003c6ef85cf002a06540ed85c508c647e41b083330b9e005400781850aea04d20edc00f03b506560ce819483b718cc7bf41a785820c9468441a5854e3c920cec00f199a3ddc4ad90a70ec6392c3eb814303a506562e78015031b003c14d8ccd1eee257c8f4418ba1a23c920c2c2190fbe1dcc14d91e91eed05f643182f310e9059e4a384f682ab2d34305411780ea254a00ac015001e377a00ac015022d054e14e8127883626da00dc2950482081a00ac015087a009a00ac01b002a009a07bc9bf0b5e270a050c41b00b642ea00ac4470b8a003c1628b21179a106c050804b21c600541168ac10db60e9c12a825b0d3615c456285a51585005622382c5179a0b0c59085c508c602648fc91b708a601d400a832d0a49028614e8a8b00b7016c666404988ea476484c401b8036012407b89cb014101be6e7857d00dd03de15280f7022f003c7bd40f78012003c21e8c6300ae03dc2918d5481ef24c4054c5710411012600d80491bc6006c476801b1a1a012600282a5004e111c02480aa80b70a1c1428f32804f003c6b0401587ce005428f401b854a006c013800f00b637e41528d0d23ce111c847857500df003c63c8dcf00ae01ba02dc00f0012016c2c5841b071e3d12013c00f004e37e481680a1801e344a013c00f0012016c5bc8c37018a457c013405b8012003c08d843d18c61eb46a2402d801e3c9200dc01b001e016c016406f850a00d48a7840e80b701ac02b800f0836016c035829d1e660a144db405b850e3ddc7258031225e01ba016cddf1ac200b432d8cf2805b0a942238bcd1999006e00d8057001e016c6fb8da9005a379a03ac349116a20aa02dc057001e0afc6b78d231b0600b623a908a8037003c1528ccd1ef6069c6b0400f8c4e006c007805b016200b400580a9022e1d8c12e402d801e016c295816f003600bc22580750fe6049c016937c80eb003c00d87d7249a11c43b59211054a016c29580a90c6a05bc0178075014203d407b8e5d05c201b497c8f6881ef11c4007805b0a5605bc00d805700ea18d472e890701ca4df490985350ec2403454389468153006c00787d7043215d43b59211054a015c03a8443234622fc29a85a30151016e007801b0142016c07b87df0fae023c093825d010209f490340f782a6006c0c2816f001e00bc05082b300ea0f1c005830f04324d142ba8b8501ee4df429a815507f2481c151927304420bf41458b9b03b5055604084b122e239fa0a9c00f00ea0f1c005801b01420b540a987df0fae023c093825d010209f45de4153801e01d41e3800b05aa118c00d818502de0284159830f249a11c407b937d0a6a2a1c0a6d1f9049503de5ff801a80b7003c03a83c70299006e00780f70162016c005801b0c4e18d466f40f78036016c07b800f2656006c66840f7831a062a02dc05b00eb01d407b800f0896045c12e82830ec2168c0aa4117801e045c2d883bc81ef069407b807482a31f8428685931fea159c0d78501058e17144a386090862424c595868f0d4a036c0b340f7801e14ac853801b03ca322a03ac15305ca01a400780a1265605440be818500ea002c07b8c45001e028430d90cb1fae0a948b340f782de4cac01d808101ee049c159859c80eb054c0be81511bc2028415b82e5030a05bc03480750102046c5ff937d0a6a186c3188fdb1892100c8be8221044a05dc17e4075801e06140b780a122e2049c3eb924d043211c42ba8bff26fa152403a936d1ced05f60d2815182fa06540078151030905f600790a702a64cac00d819d03da05f40f28c9483db003c853801b03ca31ba0bec00f0896054c0ce817d054a006c0bd8c9b02de147404081cb02361fbc20d82cd0b4228040f692c5001e1fcc3eb924d0b2a006c0f2915c83db003c853801b03ca324a0cec00f0a3a020499582e500d2006c8e3876b0fe64b140ce800b07fe33fa0cec00f0122112c8e387690e7a1dac3f9937d09d61e942dc85430a6a4b1487585750a3a0204853801b01420adc8d1861b033a31bc5878c83190231f4191890d092641ca0cec11b07fe34020c6c62f07bd)))) (q (q (q (ReplayFast.packedGroup 6 0xc5c1508fe704da1842043c3f9075a0f5c35683f9010d005600a8f7e804f0144013922281ef0044985404f8f9e0dc402740cf819e1c9c38a8a2c80f301e44ff40f581ea2c043938ae081eb1c8438f871915bd038e2418100819f27d438689f880ff0cfc115804f04b101ce07b85b50b62289202ac3f305b61832027c317009e0a82029c3dd07b21832027cfe700e50106875840b1b06361489f8d4480671bbc2ac8746802b08d41dc4007802a001c01985c501e900ce0018f230082000c66580071642072400382c50066111c2e2809708be0f9447680410006243c21e908f08a6020420d836b009e398475b91211be1013e2a289fc80670104001803319ca14ec6734033800e2c8400180331f6e3eec4768e6104f21fd40f59105025220d404040338066001c59080410006106c029829d009e0a0441a856316de2a82029c2c511da111c487908f010215d41a987651cc5013e7c981591f2900e61ee91b4800f001c00ac0031ed5001e0018007002a09ac0b34027806a0c6a003c041019e04b40018007002a09ac0138041053a00cc01c844921a237aa01cc3bf0532218c1408144800f17dc003402781320efc8688f62802b00540018f22800f0a142268039245615f485b87dd0fbe1f648758bc5000e014c02a87a90ea6023c3fa8631047a4414232835d01c601fc09785b70f121e2c40f88a30b3218ec18c4015802a000c7b64015825a00540208027009e0a140a9404f8006434466b4027804e033c16a8003216e05440278f6f03be3f82013c027019f000c665402782da013c48f40158082000c06781830082000c067818b023e000c01c907f0afa1f7c875877302f600543188eb9004e3aea0c5c11f0006060c001857d21d606043188081031649246f988231be9062e673882319d9047e001811f030733949248df0823f00e40ac40e780a2039a067cd111af631840288451202605b43b080cf1afa3fd4831811e82db082c8094041800601047b541698512030a020c003008218d40048f5c82b3480c83f404180063dac00180410c6a3d72020c0031ed601040018ddd0102479c001826b02b2354c9a58f3e82b309ac228800302b200e48b58f6c82b309ac8f38003057a35ea067c6311b0101060168040816b41144068386808b060c0674041800601040b4815900060104022816700061574221927103461b7c98f80b5100e142423884c911420a9c6f28e551f2a20ec7544159800601040ac81699f223cf48688d7882b3000c020804502b2059e31a8f3082b3000c086c03b0afa41fc86890eb0fb23e4c0c1817b0fea395475492c523123e52022c6351ad90106135800317ea052c17280690006357c15d83f904ce2f8408682cf052e01040a88f3f1d1e03b471c804526e105462be90eb1eda05ec74d404187f2010209fc8b50c1104b60018d5e82370a4c02381b702d904561fc82b726da1b541268b2b0215043616983ef05f9042e16085c5026a1b5422983b5075a1bac8d640fb856e046a067c539099642ca050c14b23ad021e972914a808b066c022808680df224406c802a80830624167810c804f1b541ea402385824ba2001c0230b8a2fc40014023804640b403780268047000c050802300de003c0138ddf05ae0452011c00f1ebe110c03780cf07ca028402080430045010602c800f1aaa3614020857d025a351487d87770fae104423880a2819f110c00785c501f60a7402d80cf10c609ca067c0cf01f701bc25d8026819f003c0678f7881eb0b1446940cf80b2003c06790a50ef207ac792800f200a3332067c00f1d3901de0dc810a80df000c037818b0dbe1714221805d858217c2025d1c7100e01b2024c0ff085d00b602182268007000c0ca401594e246447434003802a01740248003005a012c01d800f0576066c295807702f6327c22481db1d2101de0cd803b00b217140078077019e1d843ea922b0432413465e40cf9fea251c2b38431027d01de15d80f502a21f52016c003009201740168069002a012c070800f05762f840cd8267051e0b1c16985010eee1f5c915924d17ca11c4067404b8b8a0aec0258ff5128e159c218845f212606bc2ba895721d601dc9b3404b8076003c3b487d523d229c4915924d1d0e0c1476c40038092000c18880268007000c02480150b8a23b4025407780b2003c87d8b171d7d012e02c800f18c6351401a804b0ec21f540f940038092017400a80590b8a003c8f380031a8a03846aa922b0faa3fd44a385670862117c0d78d852092429469a4003801e479c2e2804b0faa48ac0018d54809701640078ff5128e43ec22f8d848007003c8f3805908ae0a4c1d992f5031e15d469a8b170f261ddc00191468093012c024805d002a0aec02c800f0076429c64780770a6605bc0bd8e1502a21d843ea830c8097012402e80150096038407d87770a020b1c13340fb801e1dac3eb91cd0339012e15d85c5001e429c27a91c721d60e843b4404980ba00b4034801501f6012c48785c50092003c03b909902ce1f7c22f8159011e32b48788ed882b344cc8a08cf080ef38ec1908c8e80970aec2e2800f1a4600fc23a8167084a117c59580771b0a1ac417d8d8a80930aec2e2800f02b2025c223804b21c6008c204908f236e05bc2ba85850b061ac421780491cd6323c1748e2882b3348c63191331a8903ee02c85c5001e) (ReplayFast.packedGroup 6 0x402e80c901d2179406c814b0bce16142c185750b9e03e436f86c9250e052403881b502ce00a40c481c701b649ac09d816b06aa0e4c8e14029805218cc05740e98b9e000c07c80010bca036402e80e90f9e2ea48da88b90c1103a62e285cf000603e4000805d0192030a06cc5c508c60f9c08b845281932364131833f067a46d40e9405d8b9e000c07c8001000e179c92f805c818330646118bc9169e00ec5e2405d8b9e000c07c800108360304453805c8183173c00180f90002179c180405d9752004e50185a91401000600385c50002117c00986ef08a604d2009c00700260172040c45f051a2ea43ab81610c221bdc040405d8b8a0172043c05f21ae078c013c1510809004e0038131085a001c0438047004e00040ca85e90d1e1bdc37a925d00820304064801300be435c202837301090326020804704860da40e190548183001c2168001032a1bdc34780870dea497401385830aea110c223804708be000c2e2811b0c16290c06580d5036a18c47b54087800e009c000845f010e171402782b705ea0a2c85f85ec810f001c0988007004e161410980c2804f00044bc80268103021c32e406188aa4c4a013c0070262009c000845f000e17148fc845300ea1bd492e80c10002001c2c185850006171403082b70bd202040244061800e000422f85c523f2114c37a925d00c2000c064830103c9032611b84b301ee307a060c249008210b48db40ad8b8a025c2238048810f0a541469313172222447f9849501b20482040c109030501fe0408efe804f106c01380070002117c00185c500c217b415b8247048a1f3c0c6807f06f10186000845f0b8a47e40138007000615d42c185850492093c120928b049a114c03a91b70dea10b42238443031a1dd42038087018201840ac81b4804f009c00385850b06000422f80030b8a47e422986f524ba03242ba8007000646dc0568447088608dc07b8c1f08f606d4257812c81930adc2f481c902fa0122056c003031a0be416780ac8003001c160800081170d241e883cd027d022620d80278ea227fa009d1c303b5000600380010bda46dc21685c5165647e403a81950dd649740138041008e004c1fb8891010a01be064911a8083011c14a824100de4c4a009c0070002171459591f90bda46dc0ca86eb24ba01d4223911d15ee0104009810f011212842538748811342f423780db035a1212009c007004e171459591f90bda01d4023808900262242020c007004e011c00085c5165647e42f691b7032a1bac03a8447085a15d457b80030666042c121831f112200ac06d802902de1212014d0eb1afa35e46bd8d11005234ca013c041000217b42e2841b236e065459580270e66013c2724027883601042f685750006009c4f889cd05e23e447ca8cd706a63bd2013c0010bda17140038b2b00ea009c126810a804f00042f685c5083646dc0ca86eb165601d4223842d0116001c2f682510b8a2cac8fc8575000603a430588b504f6070406d838b076205bc811802681d3180c278408b800e17b42e28b2b00ea042a020c0070002171459591f9008203a414980470bda46dc0ca86eb24ba01d4223842d223a2bdc1fd9337059e030406d808b05264cdc16783fb22361e6c448934d072a12440af81208117022c25984c48117446c34c808a81830e2c1d8877f0359010600380010b8a2cac8fc85ed236e0654375925d00ea030402040c388361392020c5c5165647e48db8447085a17b42ba911d000e2bdc00183fb0602093c1208775049a046406c83b508de05bc23880408183000c2e28007000246dc22380fb08062cac8fc85ed032a1bac92e8075085a15d488e8115010e1f341218251063e0b3c9a68111040e0364968905102de009e8758d7d18c234440138d328003001c1608001088646da000c007058200042f640af85ba395200dcfb51f7636047df853709962ee40788e668003001c160800701ea011c0c5809908c6017c06290230a42030c000868f2236006c042400181ea062c00385850002000c0ca80c1029e158c00a80af0305062e00380f50002077c347818b07a2005c0ed91b6802f011c1a7833f051a470c00b90548317001c2c286fd0316000c0f2c1590305077e0ca91b6829f011c94587bb0bea053c86141db916a1714212815480832cc40208d7d06ca35ea0e9c4530c12118c16d41c983923e420dacfbb1b021f0c733419d88da05b20cac5c5084a114a07ac00701ea04c20c7c4970845059e5a78c19183a059c61140f58006000420d80f5031b2814501871903070e5c7da40f5800e0b040038585042608dc2e28b2b08a61bf41d64001800e000c2e282b724322cac2f68447088647e42ba858500ea114c29286fd0caa060c023829301d2158c00a818b01ea046c000860a8237001c15b82cf023500062c185710b3e094c1a78001092e130c05485d681eb03d47da8fbb1b02059c7df418b846e084c1d64183800e0adc59585c50bda114c90c844308361bf40c183f90ac600544fe4183860209341d6416d8232125a0b3c03b241504be1db8054825327cc3938a1e802b0054094812f0b223c1a0a4c295063e0fd40a4837c82b305643908727145505664fa871913ed054e26e851882a30dc401141458e1e1c445858729145904be2a085391e0904b650289fd0e4627c2094c54916de14f4786411f8f9e)) (q (ReplayFast.packedGroup 6 0x33401f84d102ea02d482281e103f640e2016c0cd012a03bc0ab823301661d5200dc02d0046006a016c01b0c623d7c7bd862d003700b4027801a805b18d400dcf7f00923d7c00d861d1ef9006e016855721ae117c227801b1efe2fe43778f77017a0c2402a401b805a155c227845f21ae00e47bf86ef07fa00cc48986970d622fe400d805500de014c40d816f099201d468981071af101d68e689170edd006e21d801b124501be02a812f00a6230201cce4b005a11ec2ab844f08be052c86b8f7f0dde0ff40cd88c100fa00e40ec892300a900e619480e2805b017c016806f0072003c7ba406f80be00e436a856107fa1d2434c869700021d1484a814b00de18d403c80750312003c7ca8e551f2625c475440798c6a00040a5806f079e003c6b6810d1e6100e602f80391ed2000430e8fce8073052c000803900df110c2b0825f07fa068c26c91a9047500e6173803907fa01ec03c806e80f7360c69a80ed1a4501e60008f77214e1874737403985ce15840a5800107fa062436a80390e8a1a5c34c909500eb0ebc1d882c1065501ce84c8071a10249ea037c1851f3101867ce800f1f2d017e020805d9ebe013e0078f5c8093067c0504047832e136c08988dc808318d43148f7a8057116c01540398e8e425c1ee821e805700bc07340258abe1b5c0814011804a0042013c0271ef100a60c99250804f003c7b740238c32008c0008f7c804700040078f7280071e04046800280433dd40078f7e8037155489540178ab612e2008c011033900562218924800f0d14003401389023d92003c34f1de1000e17589de8003173c00180f900021b54003902d0b9e000c07c80010dbe00542e7800301f2000400380130132005c00d8023010e001c2e7800301f2000400980990036008c010401b800e173c00180f9000200540098017003600a423185c5076e47e419980268053173c00180f90002004c00d80070043005400b8463042e171420d804f1545006e2f280d8802f118c2e282b705aa0532009c0150b9e000c07c8001000e004c00d8017008e0084014805d0043011c22f85c50b0616142f3808b004647e4010839d2512094c0408404804717142c185850bca012200dc01308be00542e7800301f2000400385c5056e0edc8fc8017008e0a4c08d839d0c1615c412940178026173c00180f90002005410b8007083601e42e285830b0a1794024893b0b6a16a447b8ba91271004e2e7800301f2000400380150036004c0238017004600a614682c1073a0322011c017000e000c2e780f90002005400d805d0025005e00180070b9e03e400080150036004c2ba808b02ce005c3648040802f173c00180f90002005404591b5003615d40b385e7000e004c023806f002e021445a81b70c11004e10b85cf01f2106c501801313fe16cc0938371062e1f3c7f392208027106c0098ba909c9006e00a85cf000603e40008007056e006c14980e1230e001c1498047056e00542e7800301f200042ba808b236a0e7412985710c12030408d401b800e0adc00a85cf000603e400085c50836008c849801b076e0bd497f4023802a173c00180f90002022c8da802317520bd430440238b9e000c07c8001002a085c0614015800e40b42e7800301f2000436f80150052173c00180f90002001c01c80470056008c038805f03c6117c2e291f900c101c653485710582095a015c0070582001c01c8073051a173c00180f9000200a400a845f015a008c2e291f9008e17bc8d180c9085a08fc038807b00ea00ac0c180cf0dee4c4c06b83a701a20c9c52f407588be2e442ab929b10364c4a039c007005202b401c805d8582017201cc0290b9e000c07c8039000101c600385cf000603e4000802900f2008e46c88a7004500e620d80750111006e0fb8254802b001c81680150b9e000c07c86df0001005600382c1002a118c2e7800301f2001c2e2801b0072158c8fc83328073005403885cf000603e40008f7500e6173c00180f90002229c0a2401b8b9e000c07c8001015a005423180710b8a0c5c3e791b5023e0ddc20d80070b9e000c07c80010db6229c2e2860707c202a432c818e802b02b403880290b9e000c07c8001000e171484985ef085a02bc023828d0192001c038823f0006173c07c8001005202b4057828d008e229c2e286db074e0c940aa83e10cb205b424380150ac6006c0a580cf0072086a00ac0af114e0054453814b0985032684985c504b615c40aa40af914e106c03c40ad80e2001c149841b0052173c00180f9000201d6453807880e746d41ee83db10a101c600380290b9e000c07c8001011201cc023823711b244041bd808480bb011c2e290930bde42e4496842d07c6032c0aa40298b9e000c07c8001000e17142c185850bca00a422f8049013201744538ba90c1609b40aa8293083604cc49d405d800e173c00180f90002179c2e285e50b0616140148049015a15d401086df24ce07bc0da4029805201c42e7800301f20004453805d015d00a600185cf01f200042f280d900ba001c074902d00e209042ba85c50dbe1b240b3804100ea10d406483a30276050401440c98b9e03e42ba816724ba036c06a8029805206d2020c5c5236a010421a84528083010492e40718b9e000c07c800100ba17140648071015f1b7c2b18015802a04a40c140718b8a001c2e7800301f2) (ReplayFast.packedGroup 6 0x211c3bb876b239a038c022845d108e1ddc3b5804b8aba012a038d0a71ec101be0168f6680c700dc42384990eee1dac3eb9373238d011607480450035016e0388c30808b0b9403480530162052c970804500c6002c037805b056e38b4496857504321f543f0927b018202d4077894301d901be970806e80c7014c02292e100c601be1fc80e3008a48ac07687d50aee03ba031c29307f2023407680fa808b052c172806907f2062410d804500c60a4c043902480c701140a583f90312086c0e692e1005a02c400582bb00b60bdc0318e2c808b052c1fc8189044a155c1ac92e124561f543f0927b0182033c02280b280b7023403980c880a700b406b404982ee1d340a74047831601d2021c17f02ea0432019d0ff02720642016c00100be010c0164011890213a4026823101be02c419280470352079c0c68105133e266c008866f134203f418e402d800201d402f89cb000205340948033005a01248d2819a809301445d181dd014d00b601980530092016c2ab802d01862e8c05e806f0a8e03ba037c3f900a900b6899845f0059016e89980da80930124037805b018501be071855708be13548ee93168093117c02893171fea3fc403784d50a9e09d4438807f0186107c02480ee80df025c088402da1321f543f092270912115c22c87df011e1f6c3c2803500a2024c1028ff11fea11d428791dd0ace140496d91f700de2f9c26481bd0376098409580cd02f216f401683390452423202dc0b502d6016c060406f8ace1404877812523ed014e094806f00a600cc03d91a5036e174c071406f8252009c0198ba300f6014c019806900ba407c3ed901901c611d404f83bb0156056407a819f00dd02ae0c48075004201be15c856100dd027e0df8cea80f7014c019807b025a44e4098407b813e00ca029c12900f600cc5d180ab014e469408a845b0aba407c87687d702de014a055c05103b9029e995811280f700cc5d1807a813f00d422080da812f133c95c407b80ea43d402e405b8aae11140d082ad038100ce07481290066053402190f3257e01ea021c0b1001500ce0198043029a04a400d80db01c2016422b805b01c620e423a817f021613842bc90450faa1f6c7fa90190ace13f40d788eb004101f641c810a80b70164071802708ea2fca021c14d025201d400d80db00fa302c2bc803f088a06ac02180e10dae26d42ad84db0a0e016c23883570acd01f6222809708be13542a781c125ee03fc43885cb02c211fa021c0e100ba016401381b921f61ddc3bd87d700421e8497d820f01ca20b404a4033813e02e403a814d0252162c07c8579008611f415c807d014e02ac0b7842901c602dc03f803301dd02de82287d50fc2489c244933d016d03e62bc8043012602c423e82b900fa079c0c680a714f205bc097904503c210843ea80f9256603ba097c111011a04c407b9323245502e604f807520ea0ad40b7812f028204cc01f8475081a1f6c3c280b90aea11f40ae810700660512097c12920ea05bc2bc829308fa104c0ae80b781c6036c82287db203211d401984fd01e9027e0a68129038e00fc17280690b1615e4443809f08be13542a7887100ea010c22281c1015603fc2dc85cb054a11fc88f86b102c5027e0e385790162027c16b926d03ce06344d2409f8116030c097845700b248ac3ea8ff521f602dc852815f035e027c0ac418d80b606320e3c36f00e9070e172801b01d1070604b844504e506de5d1811483372e8c02e4039833600e20dac78321f906b61558f8a834b4bbc446405b8362016a0d1c29b0225067699c919080c7018c1714053805e38aa01ed33924f500b601e802c80932784029401f87960122003c33f000d004600f8010832f09fc37c86ab0a050656155814c831f414c0744077835e237403b418d80ee04b20c5d1a50299061616f899880b706e407c400f801e016a0c1c00f034905f600782ec82ef003c7e5416d801e36220b5c00f182d059e0078f0a82c3003c5fc415f801e35120acc00f1a69055e0078c3882ab003c2a64151801e33ca0a7c00f1f6105360078f7a8293003c7e34145801e3c220a0c00f1cd904fe0078f9e826b003c7cc4133801e3f0a098c00f1f8104be0078d84825b003c7834129801e392a093c00f1cdd04860078e68823f003c691411b801e38a208cc00f1f89045e0078fce822b003c7cd4113801e3bda088c00f1e09043e0078bfc821b003c70a410b801e3a72084c00f1b6d041e0078ec08207003c76140fb801e3a4207cc00f1d7d03de0078ebc81eb003c76240f1801e327a077c00f1d6903a60078ccc81cf003c5fb40e3801e3dda070c00f1ed5036e0078ee881b3003c6ef40d7801e3df206ac00f17f503460078fb2819f003c7d740cb801e338a064c00f1e79030e0078d788183003c7d640bd801e3e4205ac00f183102ce0078fb4815f003c67740ad801e32b2054c00f1e6502860078ed8812b003c792408d801e3d0a045c00f1aa902260078f46810f003c5f24081801e37ea03acd61001f0204007861b00e901be201806e810b06c436c4081801e189c7b8403388ea00ca03ec04324dd01ee00d8ee480f31b944f1407580023dca037d17d06b24bc417e8177044101560c3917e80a7111404b827301fe153c2e5847f2341013e36a8b6880930fe40e581ff059a04f47ef8019027500e615993028067))) (q (q (ReplayFast.packedGroup 6 0x367c21d8a1b0f6a0b44007800b000a054c16085ee801700e400980d10016045c86b80e9011242a40b6802911e9004e009800b8016003e03482e5068600e40eb84611ab20372005c01d05a200642ac870321ae075c0f8850f008e003c14e841b154e29dc5508a9f02aa206440b86b30f2a487419783310015011e02381d70ab21ed423084ab07e1011e0eb85590f6a118402383f0809b02a404580830111011e0eb85590a5a1bcc23087b51ab204f200ec047093e075c2ac87b508c20fc200cc0470032075c2ac87b502c2118424f83f080330b4415f82d1000a490c86b9183003205841ff92d301d2038c02e8075006a00743b681eb12820382023c2d1230615640eb852d0de600e493e92ea807300048b08004806f0d3c032811c8037011c00d402d81c200843a6840325e2011c074805705ca01a401681290286088c0ea81d1017e0bfc3ba8809012900b6023886d01d100a60b28b1d01d220d44768029088e000401c8035006e1ff4026802d0242449c060404d8226208403f4037806e00e608c803902cd00de01b802d011a184c060404b823a01940f480c6808f002401d4041808203a201fc099094500e609480390076000432d913901d100e60689131008e03a432d90a7163a05b2016c039007604a4025804d08ea012c274802d0cb6000458e803f02d9013681b80e88097012c08681030002196c074913101dd00e6085804d0bee00e4074403f807e13448e3882f20361db40fd81b4809b40dc094400b80160712025c00b0211011e00580808087008c0104039808600e401d40418076002402e80410087187406b40418076000432d403d807a057c036811a807b00f40ac8171023d00f60368173021900ee00580d88073002402e403382061d34077402d808603dc0b88120805716ec06b400b806600ac2e7805f001643d4071402b80660534005816501c5004e310802080230f341ed8744801700cc0058053005604a2005c9cb00be23b401d805300ba0b2401680130016046c743803916e204b2005c0130076014c02e82c900160504083801116e20522005c01300ba014c164800b004e04a45b8810a802700b401d805d008205340948447058a004c01e801b00a6011c3bb818e808f014c22e80930fae41143d385750b7217ba020c029028900b602e802d00520102016c03b007207c4029805d059200b4058818d03ce061201ec4cb004d00ee029861700b900e6005814c806f011c050400b80a61174019800b01b623b458e9251025203a40c9805100f900ae03980e08017002c03a8011806e01742ab802d0022042c01589cb025100ae2ab8475007e05e4066819f07f2088411281af02461d6a008c1cf030e00ac1c18011226a286a01bc1c3067600b40e1803500a209c40938199173a0c840bb90e3011100ce00580748057100c02a4013830e1cec27c4011830e478427c400b8016014c22e8013002200cc0278037015e1354221854f09020cdc0658b29015a016401580f0806f01440098011009e002c029845d006e110c2a78481172a2ca401c80ef005601fa01cc00b009e004c008803709021b840b78532806f038c019c0370252004c074803301b6060488340338072004c0198010807300bc53887691fe2056c029845d00a205ec36c81b10ed603540254033a312042a005c039006602c40058060805705cc015403980a6016c07040338072014c22e82c9055603cc0194039802605440298083029d00ce009861719a10076538810a802700b406b801300660252009c04f003a004c149814b0071004e00980e301c2036c01e91e8806703ac0704013809e00745928481125611740168093016200ec0058443002606a436f82bb1e32153c285937f072241dc01981e709921f543bb89a70f4a180405d402b8076021200ec02b005a013402c801c809b034430e80bc803b00b4022801d21a2022200ec1830039011609f8809015100ae0228037005639240168037227a3942022c1470036011485083252502013423881a712c60402026c73d0136038a022c04d00c6017490887691fea185c0224063832a0172026c04d00de00b40d6404da4221db43ec802d186205da025c02f00a200dc3b18777247100ae01b8e468023004404a924901d1004601b8129004e00ac0748011005e042c36080e2802312042ea8010806706bc42b818c8057009c07480b10056012c027848100ee00cc4d8804d0eee1dac05181a50299012e01b8129221e0eac1c988de8057038c074802b0096068c029804f01a602c42fb8189028604ec8eb86ff0bee0b7c010817d00f1013e01b8128809700dc094803700a617dc074802b009606bc02780210dca14e403181b324920252031c11b0ac60e2437c8a22809f036c01b818920a2050c094404b81d2012c01580da809700dc094805301d211744d8877b1026012c01085f701a60e2409d8701009e062a025c4cb1635004e36f8012806f00b406b80370e161da43f0927b01c1011e309807e808b00b40bb82c90a02053a01bc0db006e429c071855d100e01140369106806f012c016804500a200dc0bb91a5173a04fa01bc09d0592011c22e8045006e0184038901f0af215743eb92591c55012e022804b08ba018a025c04b005a05dc31491a5027d012e000807b00961da47fa850101a1012e00091cd0096046203dc04508ba) (ReplayFast.packedGroup 5 0x46fc12f855f096e13643a2800d0e01000e00f80410012001c00086df088608ec2ad800f0582178c01f801d21221c0400880028013058400b400787da0ff400086df0886156c403800f073e11e400a84310012001c0168036801f00a42ad8807001e1b7c5368443223a17c42f688030b92171c2ba847108fe2cc458a401d80d60072006c00d026d004e0099124801f003c01e401b801e04a200cc00f023d004e143801e801f038400f8005005200140008041006a003c410816c801f01040098019000a42a4000800f0111006600980410032006c8d7802b0002184c013401b802600642b780408027004c02080050036484415286df07221d8c4bb401b800a01043b681eb0fb2097410c827d0aea0842009c0230026006c06d8041005e42bc010c0830231004e00d80db008200bc0108013004d008e00080048037006c0748005006a008c00283cf0071008e000801b01d2008c0198821022d00e600d80e900ae00e4002800106220114854861d02d900e600280010071001e003804b00750116003804c807f00fc01d4039800e011201bc169007500ce0038f68800b00ec0038004805b019c01d402b800e0182013c007027d00860038134803f001c02e401d800e0a7200cc007015100360ea803a801300ec01b80078032002400080068013035c070803b001203a4309801d0019001e0c58006803b00ec04a82b70b9e006400587ed05ca01a400480e9000e00bc048801f004e038406b810b021e039c06a8b8b09a61f8c3f3876b10161e9c40985c10b7e0074071817b014a00ac010856122fa00b4145829120be2f1a015c2e50dca14e4454851b055e1ad42458346803b00ec00480e901ae03845c587e30fae043c00c800b004e0b940348007005e110c2ae835f0836008420686e508e2065c5034019801a0004023400d829a4cac003c04900ea001c0ae804900ea001c9378007001600ec006891f003e05343f68027021602540158a30800f00ec0288007003a0b94034800901d200e418987ed003200cc0159316807300ec0278038805700ac5d6404f8076001c00e82e500d2007c00482d5115a013c48f4051800e009a027c0c5009e01941aa8c291765001e0038046806700ec00f8032800f00ec2308007003a0b9403482d5062600ec00482b9053d013e1a09102809300a403a401f8076007c024891f03260ae493b404980ea007c0008048803f00ec087801f008d0126995814c807300e406b404781ae00ec01cc74d01c1007601d80b50e9a0d6c0ab4019809200ea009c19d1715002e01d803903ae118400582d11ab22534975400f81060322005c00b05a20172005c1d70aae)) (q (ReplayFast.packedGroup 1 0xc00c8031000d000e001804100120014000801f00420302004d0a70035000e0018004800f05b400980c28007010c00086df0886001c001800b004a) (ReplayFast.packedGroup 0 0x1400080290082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28261 : (runProg 6 (evenMask 217) (s28261,get4 s28261 0) p28261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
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
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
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
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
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
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h52 h56 h72 h85 h94 h98 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s28261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z790,(R (R (R Z4863 u8 8) u36 36) u72 72),Z790,Z790⟩,⟨Z1651,(R (R Z6426 u21 21) u85 85),Z1651,Z1651⟩,⟨Z2819,Z7161,Z2819,Z2819⟩⟩,⟨⟨Z183,(R (R Z4020 u8 8) u72 72),Z183,Z183⟩,⟨Z1001,Z5297,Z1001,Z1001⟩,⟨(R u108 Z2156 108),Z6746,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2981 121),Z7291,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z508,Z4344,Z508,Z508⟩,⟨(R (R Z1253 u72 72) u120 120),Z5850,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2371,Z6876,Z2371,Z2371⟩,⟨Z3263,(R Z7455 u99 99),Z3263,Z3263⟩⟩,⟨⟨Z686,(R (R Z4753 u8 8) u72 72),Z686,Z686⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R Z6181 u21 21) u85 85),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u34 Z2561 34),(R Z7008 u99 99),(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3413,(R (R Z7618 u21 21) u85 85),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z827 u72 72),(R (R Z4887 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 Z1885 37),(R Z6582 u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2868 56),Z7188,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4078,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1040 u116 116),(R Z5375 u36 36),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 Z2254 108),Z6773,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3118 57),(R (R Z7327 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z560,Z4518,Z560,Z560⟩,⟨(R u94 Z1345 94),(R Z5994 u99 99),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2411,Z6902,Z2411,Z2411⟩,⟨(R u56 Z3279 56),(R (R Z7489 u21 21) u85 85),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z712,(R (R Z4776 u8 8) u72 72),Z712,Z712⟩,⟨(R u94 Z1541 94),(R (R Z6241 u21 21) u85 85),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R (R Z2645 u99 99) u116 116),Z7038,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3472,Z7673,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3868,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z913,Z5076,Z913,Z913⟩,⟨(R u101 Z1904 101),Z6656,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2930 121),Z7212,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4150 u36 36),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u94 Z1139 94),(R Z5467 u36 36),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u108 Z2271 108),Z6801,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3184 u30 30),(R Z7374 u104 104),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z602,(R Z4586 u36 36),Z602,Z602⟩,⟨(R u91 Z1381 91),Z6040,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2445,(R (R Z6933 u21 21) u85 85),Z2445,Z2445⟩,⟨(R Z3312 u120 120),(R Z7536 u99 99),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z742,(R (R Z4794 u8 8) u72 72),Z742,Z742⟩,⟨(R u27 Z1565 27),(R (R Z6298 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 Z2714 37),(R Z7074 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3579,(R Z7803 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3984 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z941 27),Z5162,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1999 101),(R Z6722 u99 99),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2947 57),(R Z7259 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z466,Z4218,Z466,Z466⟩,⟨(R Z1198 u85 85),Z5736,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2317 101),Z6827,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3205,Z7409,Z3205,Z3205⟩⟩,⟨⟨Z648,Z4664,Z648,Z648⟩,⟨(R u27 Z1401 27),Z6094,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2480 108),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3351,(R (R Z7572 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨Z768,(R (R (R Z4816 u8 8) u36 36) u72 72),Z768,Z768⟩,⟨Z1616,(R Z6369 u104 104),Z1616,Z1616⟩,⟨Z2784,(R (R Z7101 u21 21) u85 85),Z2784,Z2784⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3742,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z799 u8 8),(R (R Z4869 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6440 u21 21) u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2854 u120 120),Z7171,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4028 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1010,Z5315,Z1010,Z1010⟩,⟨Z2170,Z6750,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7301,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z512,Z4434,Z512,Z512⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5872,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2379,Z6884,Z2379,Z2379⟩,⟨Z3267,(R Z7465 u104 104),Z3267,Z3267⟩⟩,⟨⟨(R u94 Z700 94),(R (R Z4759 u8 8) u72 72),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1483 94),(R Z6198 u99 99),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2589 u116 116),(R Z7014 u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3432,(R (R Z7624 u21 21) u85 85),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z852 u21 21),(R (R Z4896 u8 8) u72 72),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u101 Z1891 101),(R Z6605 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 (R u52 Z2872 52) 56),(R Z7194 u104 104),(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨(R Z295 u72 72),Z4094,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1108,(R Z5380 u36 36),Z1108,Z1108⟩,⟨(R u108 Z2258 108),Z6779,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3137 121),(R Z7334 u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z576,Z4542,Z576,Z576⟩,⟨(R u94 Z1352 94),Z6006,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2429,Z6914,Z2429,Z2429⟩,⟨Z3283,(R (R Z7496 u21 21) u85 85),Z3283,Z3283⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4781 u8 8) u72 72),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1546 94),(R Z6258 u99 99),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u56 (R u52 Z2652 52) 56),(R Z7045 u104 104),(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩,⟨Z3495,Z7680,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z922,Z5086,Z922,Z922⟩,⟨Z1958,Z6668,Z1958,Z1958⟩,⟨(R u121 Z2934 121),(R (R (R Z7218 u21 21) u85 85) u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z352,Z4160,Z352,Z352⟩,⟨Z1158,Z5478,Z1158,Z1158⟩,⟨Z2276,(R (R Z6806 u21 21) u85 85),Z2276,Z2276⟩,⟨(R u94 Z3193 94),Z7385,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z608,Z4596,Z608,Z608⟩,⟨(R u91 Z1387 91),(R (R Z6052 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2455,Z6941,Z2455,Z2455⟩,⟨(R Z3316 u120 120),(R Z7545 u104 104),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z751,(R (R Z4801 u8 8) u72 72),Z751,Z751⟩,⟨(R u27 Z1572 27),(R Z6316 u99 99),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 Z2734 101),Z7081,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3596,(R Z7810 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z3992 u8 8) u72 72),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u27 Z954 27),Z5177,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2096 121),Z6728,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2952 57),(R Z7266 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z478,Z4242,Z478,Z478⟩,⟨(R u56 Z1205 56),(R Z5759 u36 36),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2329,(R Z6853 u99 99),Z2329,Z2329⟩,⟨Z3234,(R (R (R Z7415 u21 21) u85 85) u104 104),Z3234,Z3234⟩⟩,⟨⟨Z668,Z4672,Z668,Z668⟩,⟨(R u91 Z1421 91),Z6106,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u57 Z2506 57),(R (R Z6969 u21 21) u85 85),(R u57 Z2506 57),(R u57 Z2506 57)⟩,⟨Z3372,(R (R Z7577 u21 21) u85 85),Z3372,Z3372⟩⟩,⟨⟨Z773,(R (R Z4842 u8 8) u72 72),Z773,Z773⟩,⟨(R u94 Z1634 94),Z6400,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2798,Z7112,Z2798,Z2798⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z803 u8 8),(R (R Z4875 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),(R Z6464 u104 104),(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨Z2858,(R (R Z7175 u21 21) u85 85),Z2858,Z2858⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4042 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1026,Z5325,Z1026,Z1026⟩,⟨(R u108 Z2200 108),Z6758,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7312 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4444,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5961,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2388,(R Z6892 u99 99),Z2388,Z2388⟩,⟨Z3271,Z7477,Z3271,Z3271⟩⟩,⟨⟨Z704,(R (R Z4763 u8 8) u72 72),Z704,Z704⟩,⟨(R u94 Z1530 94),Z6210,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R (R Z2593 u98 98) u116 116),Z7025,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3443,(R (R Z7652 u99 99) u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z883,(R Z4927 u36 36),Z883,Z883⟩,⟨(R u101 Z1895 101),(R Z6610 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 (R u52 Z2876 52) 56),Z7200,(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨Z300,Z4122,Z300,Z300⟩,⟨(R Z1121 u30 30),Z5388,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u108 Z2262 108),Z6788,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3158,Z7340,Z3158,Z3158⟩⟩,⟨⟨(R Z589 u44 44),(R Z4558 u36 36),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1365 27),Z6020,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2433,Z6920,Z2433,Z2433⟩,⟨Z3296,(R Z7503 u99 99),Z3296,Z3296⟩⟩,⟨⟨Z726,(R (R Z4785 u8 8) u72 72),Z726,Z726⟩,⟨(R u94 Z1550 94),(R Z6264 u104 104),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u56 (R u52 Z2660 52) 56),Z7051,(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩,⟨Z3536,(R (R Z7773 u99 99) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z929,Z5113,Z929,Z929⟩,⟨(R u37 Z1962 37),Z6688,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2938 121),(R (R Z7225 u21 21) u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4180,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1182,Z5584,Z1182,Z1182⟩,⟨(R u37 Z2285 37),(R (R Z6815 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u94 Z3197 94),Z7391,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z612,Z4616,Z612,Z612⟩,⟨(R u91 Z1391 91),(R Z6070 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2464,(R (R Z6946 u21 21) u85 85),Z2464,Z2464⟩,⟨Z3322,Z7556,Z3322,Z3322⟩⟩,⟨⟨Z755,(R (R Z4805 u8 8) u72 72),Z755,Z755⟩,⟨(R u91 Z1586 91),Z6332,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u56 Z2755 56),Z7089,(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3619,Z7834,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4002 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u91 Z971 91),Z5186,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2117,Z6732,Z2117,Z2117⟩,⟨(R u121 Z2973 121),Z7278,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z485,Z4258,Z485,Z485⟩,⟨(R u56 Z1216 56),(R Z5777 u36 36),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2345,(R Z6858 u104 104),Z2345,Z2345⟩,⟨Z3246,(R (R Z7421 u21 21) u85 85),Z3246,Z3246⟩⟩,⟨⟨Z672,Z4726,Z672,Z672⟩,⟨(R u91 Z1425 91),Z6146,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2529 121),Z6976,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3378,(R (R (R Z7602 u21 21) u85 85) u99 99),Z3378,Z3378⟩⟩,⟨⟨Z777,(R (R (R Z4849 u8 8) u36 36) u72 72),Z777,Z777⟩,⟨Z1642,(R (R (R Z6413 u21 21) u85 85) u99 99),Z1642,Z1642⟩,⟨(R Z2803 u120 120),(R Z7139 u99 99),(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z822,(R (R Z4881 u8 8) u72 72),Z822,Z822⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z6572 u99 99) u104 104),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u56 (R u52 Z2864 52) 56),Z7183,(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4052,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1036,(R Z5353 u36 36),Z1036,Z1036⟩,⟨(R u108 Z2250 108),Z6763,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u108 Z3097 108),(R (R Z7320 u21 21) u85 85),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u91 Z554 91),Z4478,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1330 u30 30),Z5969,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2401,Z6898,Z2401,Z2401⟩,⟨(R u56 Z3275 56),Z7482,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z708,(R (R Z4770 u8 8) u72 72),Z708,Z708⟩,⟨(R u94 Z1537 94),Z6223,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2620,Z7034,Z2620,Z2620⟩,⟨Z3463,(R Z7661 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z901,Z5066,Z901,Z901⟩,⟨(R u101 Z1899 101),(R Z6624 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2915 57),(R Z7206 u99 99),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z323 u8 8),Z4138,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u94 Z1135 94),Z5409,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u108 Z2266 108),(R (R Z6793 u21 21) u85 85),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R Z3180 u30 30),(R Z7365 u99 99),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4570 u36 36),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1377 27),Z6032,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2438,Z6929,Z2438,Z2438⟩,⟨Z3303,Z7509,Z3303,Z3303⟩⟩,⟨⟨Z733,(R (R Z4790 u8 8) u72 72),Z733,Z733⟩,⟨(R u27 Z1558 27),Z6282,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2700,Z7065,Z2700,Z2700⟩,⟨Z3569,(R Z7785 u99 99),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3976 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z933,(R Z5148 u36 36),Z933,Z933⟩,⟨(R u37 Z1972 37),Z6713,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2942 121),Z7232,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4202,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1194,Z5678,Z1194,Z1194⟩,⟨(R u101 Z2310 101),(R Z6821 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3201,(R Z7403 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z642,Z4646,Z642,Z642⟩,⟨(R u27 Z1395 27),Z6082,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2471,Z6956,Z2471,Z2471⟩,⟨Z3337,Z7565,Z3337,Z3337⟩⟩,⟨⟨Z760,(R (R Z4810 u8 8) u72 72),Z760,Z760⟩,⟨(R u91 Z1596 91),Z6348,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u56 Z2764 56),Z7094,(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3635,Z7841,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z176,(R (R (R Z4010 u8 8) u36 36) u72 72),Z176,Z176⟩,⟨(R u91 Z980 91),Z5216,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z2144 108),(R Z6740 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2977 121),Z7284,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z499,Z4286,Z499,Z499⟩,⟨(R Z1249 u120 120),Z5808,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2353 u38 38),Z6871,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3258,Z7428,Z3258,Z3258⟩⟩,⟨⟨Z678,(R (R (R Z4741 u8 8) u36 36) u72 72),Z678,Z678⟩,⟨(R u91 Z1429 91),Z6170,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u52 (R u34 Z2553 34) 52),(R (R Z7001 u99 99) u104 104),(R u52 (R u34 Z2553 34) 52),(R u52 (R u34 Z2553 34) 52)⟩,⟨Z3385,(R (R (R Z7607 u21 21) u85 85) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z783,(R (R Z4858 u8 8) u72 72),Z783,Z783⟩,⟨(R u94 Z1646 94),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u56 Z2807 56),(R Z7149 u104 104),(R u56 Z2807 56),(R u56 Z2807 56)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z793,(R (R (R Z4865 u8 8) u36 36) u72 72),Z793,Z793⟩,⟨Z1652,(R (R Z6429 u21 21) u85 85),Z1652,Z1652⟩,⟨Z2850,Z7162,Z2850,Z2850⟩⟩,⟨⟨Z187,(R (R Z4022 u8 8) u72 72),Z187,Z187⟩,⟨(R u52 Z1002 52),Z5301,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u108 Z2159 108),Z6747,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2982 121),Z7292,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z509,Z4386,Z509,Z509⟩,⟨Z1254,Z5854,Z1254,Z1254⟩,⟨Z2376,Z6877,Z2376,Z2376⟩,⟨Z3264,(R Z7458 u99 99),Z3264,Z3264⟩⟩,⟨⟨Z689,(R (R Z4754 u8 8) u72 72),Z689,Z689⟩,⟨(R Z1470 u30 30),(R (R Z6182 u21 21) u85 85),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2574,(R Z7010 u104 104),Z2574,Z2574⟩,⟨Z3415,(R (R Z7620 u21 21) u85 85),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3809,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z828 u72 72),(R (R Z4888 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z6584 u99 99),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u56 Z2869 56),(R (R Z7189 u21 21) u85 85),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4082 u36 36),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1041 u116 116),(R Z5376 u36 36),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u108 Z2255 108),Z6774,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3123 57),(R (R Z7329 u21 21) u85 85),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z565,Z4522,Z565,Z565⟩,⟨Z1347,(R Z5997 u104 104),Z1347,Z1347⟩,⟨Z2416,(R Z6909 u104 104),Z2416,Z2416⟩,⟨Z3280,(R (R (R Z7492 u21 21) u85 85) u99 99),Z3280,Z3280⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4777 u8 8) u72 72),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1542 94),(R (R Z6242 u21 21) u85 85),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u56 (R u52 Z2648 52) 56),Z7039,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩,⟨Z3475,Z7675,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z918,(R Z5078 u36 36),Z918,Z918⟩,⟨(R u101 Z1939 101),Z6662,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2931 121),Z7213,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4152 u36 36),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1140,(R Z5468 u36 36),Z1140,Z1140⟩,⟨(R u108 Z2272 108),Z6803,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3187,(R Z7375 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u108 Z604 108),Z4590,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1383 91),Z6044,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2449,Z6934,Z2449,Z2449⟩,⟨Z3313,(R Z7540 u104 104),Z3313,Z3313⟩⟩,⟨⟨Z747,(R (R Z4796 u8 8) u72 72),Z747,Z747⟩,⟨(R u27 Z1566 27),(R (R Z6300 u21 21) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2722 u21 21),Z7076,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3589,(R Z7805 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3986 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z945 27),Z5163,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z2000 101),(R Z6723 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2949 57),(R Z7260 u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z471,Z4220,Z471,Z471⟩,⟨(R Z1200 u85 85),(R Z5755 u36 36),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2320 101),(R (R Z6848 u99 99) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3211,Z7410,Z3211,Z3211⟩⟩,⟨⟨Z656,Z4666,Z656,Z656⟩,⟨(R u27 Z1402 27),Z6098,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2485 u104 104),(R (R Z6965 u21 21) u85 85),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3352,(R (R Z7573 u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨Z770,(R (R Z4825 u8 8) u72 72),Z770,Z770⟩,⟨Z1626,(R Z6371 u104 104),Z1626,Z1626⟩,⟨Z2786,(R (R Z7104 u21 21) u85 85),Z2786,Z2786⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3743,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z800,(R (R Z4870 u8 8) u72 72),Z800,Z800⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R Z6441 u21 21) u85 85),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2855 u120 120),Z7172,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z191,(R (R Z4032 u8 8) u72 72),Z191,Z191⟩,⟨Z1016,(R Z5317 u36 36),Z1016,Z1016⟩,⟨Z2181,(R (R Z6751 u21 21) u85 85),Z2181,Z2181⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7304,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4436,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5954,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2380,Z6886,Z2380,Z2380⟩,⟨Z3268,(R Z7466 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z701,(R (R Z4760 u8 8) u72 72),Z701,Z701⟩,⟨(R Z1499 u85 85),(R Z6201 u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2590 u98 98) u116 116),(R Z7015 u104 104),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3433,(R (R Z7630 u21 21) u85 85),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z859 65),(R (R Z4901 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1892 101),(R Z6606 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2873 56),Z7196,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R Z296 u72 72),Z4096,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1111,(R Z5381 u36 36),Z1111,Z1111⟩,⟨(R u108 Z2259 108),(R (R Z6780 u21 21) u85 85),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3143 121),(R Z7335 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z579,Z4546,Z579,Z579⟩,⟨Z1357,Z6009,Z1357,Z1357⟩,⟨Z2430,Z6916,Z2430,Z2430⟩,⟨(R u56 Z3284 56),(R (R Z7498 u21 21) u85 85),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4782 u8 8) u72 72),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1547 94),(R Z6260 u99 99),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u56 (R u52 Z2654 52) 56),Z7047,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩,⟨Z3512,Z7685,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z923,Z5087,Z923,Z923⟩,⟨(R u37 Z1959 37),Z6670,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2935 121),(R (R (R Z7219 u21 21) u85 85) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z406,Z4162,Z406,Z406⟩,⟨(R Z1170 u21 21),Z5507,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z2278 37),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u94 Z3194 94),Z7386,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u108 Z609 108),Z4602,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1388 91),Z6056,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2458 u44 44),Z6943,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3317,Z7552,Z3317,Z3317⟩⟩,⟨⟨Z752,(R (R Z4802 u8 8) u72 72),Z752,Z752⟩,⟨(R u91 Z1580 91),(R Z6317 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2738 101),(R (R Z7082 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3613,(R Z7815 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3996 u8 8) u72 72),Z141,Z141⟩,⟨(R u91 Z964 91),Z5181,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u121 Z2100 121),Z6729,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2953 57),(R Z7267 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z480,Z4246,Z480,Z480⟩,⟨(R u56 Z1208 56),(R Z5771 u36 36),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2330,(R Z6854 u99 99),Z2330,Z2330⟩,⟨Z3239,(R (R Z7417 u21 21) u85 85),Z3239,Z3239⟩⟩,⟨⟨Z669,Z4684,Z669,Z669⟩,⟨(R u91 Z1422 91),(R (R Z6117 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2516 121),(R (R Z6970 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3373,(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z774,(R (R Z4843 u8 8) u72 72),Z774,Z774⟩,⟨(R u94 Z1635 94),(R (R Z6401 u21 21) u85 85),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R Z2800 u120 120),Z7113,(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z809,(R (R Z4876 u8 8) u72 72),Z809,Z809⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6472,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u56 (R u52 Z2860 52) 56),Z7176,(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4044 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1027,Z5326,Z1027,Z1027⟩,⟨(R u108 Z2203 108),Z6759,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7314,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4458,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5962,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2389,(R Z6893 u104 104),Z2389,Z2389⟩,⟨(R u56 Z3272 56),Z7478,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4765 u8 8) u72 72),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1533 94),Z6214,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2594,Z7026,Z2594,Z2594⟩,⟨Z3446,(R Z7654 u99 99),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z885,(R Z4981 u36 36),Z885,Z885⟩,⟨(R u101 Z1896 101),(R Z6612 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 (R u52 Z2877 52) 56),Z7201,(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨Z317,Z4124,Z317,Z317⟩,⟨(R u94 Z1132 94),Z5389,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u108 Z2263 108),Z6790,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3161,Z7341,Z3161,Z3161⟩⟩,⟨⟨(R Z590 u44 44),(R Z4562 u36 36),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1367 27),Z6026,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2434,(R Z6923 u99 99),Z2434,Z2434⟩,⟨Z3297,(R Z7504 u104 104),Z3297,Z3297⟩⟩,⟨⟨Z728,(R (R Z4787 u8 8) u72 72),Z728,Z728⟩,⟨(R u94 Z1551 94),Z6270,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u52 Z2662 52),(R (R Z7055 u21 21) u85 85),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3563,(R (R Z7774 u99 99) u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z930,(R Z5117 u36 36),Z930,Z930⟩,⟨(R u37 Z1969 37),Z6702,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2939 121),(R (R Z7226 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4182,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1183,Z5586,Z1183,Z1183⟩,⟨(R u37 Z2291 37),(R (R Z6816 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3198,Z7395,Z3198,Z3198⟩⟩,⟨⟨Z618,Z4618,Z618,Z618⟩,⟨(R u91 Z1392 91),(R Z6072 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2465,(R Z6950 u99 99),Z2465,Z2465⟩,⟨Z3326,Z7558,Z3326,Z3326⟩⟩,⟨⟨Z757,(R (R Z4806 u8 8) u72 72),Z757,Z757⟩,⟨(R u91 Z1590 91),Z6338,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2758,Z7090,Z2758,Z2758⟩,⟨Z3620,Z7835,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4004 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z973 91),Z5190,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u34 Z2134 34),Z6733,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2974 121),Z7280,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z488,Z4262,Z488,Z488⟩,⟨(R u56 Z1219 56),(R Z5780 u36 36),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2348,(R Z6860 u104 104),Z2348,Z2348⟩,⟨Z3247,(R (R Z7422 u21 21) u85 85),Z3247,Z3247⟩⟩,⟨⟨Z673,Z4730,Z673,Z673⟩,⟨(R u91 Z1426 91),Z6150,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2537,Z6977,Z2537,Z2537⟩,⟨Z3380,(R (R (R Z7603 u21 21) u85 85) u99 99),Z3380,Z3380⟩⟩,⟨⟨Z778,(R (R Z4852 u8 8) u72 72),Z778,Z778⟩,⟨(R u94 Z1643 94),(R (R (R Z6414 u21 21) u85 85) u99 99),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2804,(R Z7140 u99 99),Z2804,Z2804⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z824 u72 72),(R (R Z4882 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R Z6578 u99 99),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116)⟩,⟨(R u56 (R u52 Z2865 52) 56),Z7185,(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4058,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1037 u116 116),Z5354,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u108 Z2251 108),(R (R Z6766 u21 21) u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z3100 u116 116),(R (R (R Z7323 u21 21) u85 85) u99 99),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u91 Z555 91),Z4506,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1331,Z5973,Z1331,Z1331⟩,⟨Z2403,Z6899,Z2403,Z2403⟩,⟨Z3276,Z7486,Z3276,Z3276⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4771 u8 8) u72 72),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1538 94),Z6224,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R (R Z2641 u99 99) u116 116),Z7035,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3467,(R Z7662 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3862,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z906,Z5072,Z906,Z906⟩,⟨(R u101 Z1901 101),(R Z6625 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2916 57),(R Z7207 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z324 u8 8),Z4140,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u94 Z1136 94),Z5417,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u108 Z2267 108),Z6794,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z3181 u30 30),(R Z7369 u99 99),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z596,(R Z4578 u36 36),Z596,Z596⟩,⟨(R u91 Z1378 91),Z6034,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2439,Z6930,Z2439,Z2439⟩,⟨Z3306,Z7510,Z3306,Z3306⟩⟩,⟨⟨Z735,(R (R Z4791 u8 8) u72 72),Z735,Z735⟩,⟨(R u27 Z1559 27),Z6286,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 Z2703 37),Z7068,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3572,(R Z7786 u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3978 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z934,(R Z5151 u36 36),Z934,Z934⟩,⟨(R u37 Z1973 37),Z6714,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2943 121),Z7233,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4204,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1195 u85 85),Z5699,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2311 101),Z6823,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u94 Z3202 94),Z7405,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z643,Z4650,Z643,Z643⟩,⟨(R u27 Z1396 27),Z6084,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2473 108),Z6958,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3340,Z7566,Z3340,Z3340⟩⟩,⟨⟨Z761,(R (R Z4811 u8 8) u72 72),Z761,Z761⟩,⟨(R u91 Z1597 91),(R (R Z6349 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u56 Z2768 56),(R (R Z7095 u21 21) u85 85),(R u56 Z2768 56),(R u56 Z2768 56)⟩,⟨Z3637,Z7842,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z177,(R (R (R Z4012 u8 8) u36 36) u72 72),Z177,Z177⟩,⟨(R u91 Z982 91),Z5233,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 Z2147 108),Z6742,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2978 121),Z7285,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z501,Z4292,Z501,Z501⟩,⟨(R (R Z1250 u72 72) u120 120),Z5814,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2354 u38 38),Z6872,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3259,Z7429,Z3259,Z3259⟩⟩,⟨⟨Z680,(R (R Z4744 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1430 91),Z6172,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u52 (R u34 Z2555 34) 52),(R Z7003 u99 99),(R u52 (R u34 Z2555 34) 52),(R u52 (R u34 Z2555 34) 52)⟩,⟨Z3386,(R (R (R Z7609 u21 21) u85 85) u104 104),Z3386,Z3386⟩⟩,⟨⟨Z784,(R (R (R Z4860 u8 8) u36 36) u72 72),Z784,Z784⟩,⟨(R u94 Z1647 94),(R (R (R Z6419 u21 21) u85 85) u104 104),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u56 Z2811 56),(R Z7150 u104 104),(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z796,(R (R (R Z4866 u8 8) u36 36) u72 72),Z796,Z796⟩,⟨Z1657,(R (R Z6430 u21 21) u85 85),Z1657,Z1657⟩,⟨Z2852,Z7164,Z2852,Z2852⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z4024 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u52 Z1005 52),Z5305,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z2162,Z6748,Z2162,Z2162⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7293,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z510,Z4426,Z510,Z510⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5866,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2377,Z6881,Z2377,Z2377⟩,⟨Z3265,(R Z7462 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z698,(R (R Z4756 u8 8) u72 72),Z698,Z698⟩,⟨(R (R Z1472 u21 21) u30 30),Z6185,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2585,(R Z7011 u104 104),Z2585,Z2585⟩,⟨Z3417,(R (R Z7621 u21 21) u85 85),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z829 u72 72),(R (R Z4891 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 Z1889 101),(R Z6590 u99 99),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 (R u52 Z2870 52) 56),Z7190,(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨(R Z272 u38 38),Z4088,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1095,(R Z5377 u36 36),Z1095,Z1095⟩,⟨(R u108 Z2256 108),Z6776,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3132 121),(R (R Z7330 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z567,Z4526,Z567,Z567⟩,⟨(R u94 Z1350 94),(R Z5998 u104 104),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2418,Z6911,Z2418,Z2418⟩,⟨(R u56 Z3281 56),(R (R (R Z7493 u21 21) u85 85) u104 104),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4778 u8 8) u72 72),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1543 94),Z6245,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u52 Z2649 52),(R (R Z7040 u21 21) u85 85),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3477,Z7676,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z920,Z5083,Z920,Z920⟩,⟨(R u101 Z1940 101),Z6664,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2932 121),Z7214,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z349 u72 72),Z4154,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u94 Z1141 94),(R Z5470 u36 36),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u108 Z2273 108),Z6804,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u94 Z3188 94),(R Z7376 u104 104),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z605,Z4592,Z605,Z605⟩,⟨(R u91 Z1384 91),Z6048,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2450,(R Z6938 u104 104),Z2450,Z2450⟩,⟨(R Z3314 u120 120),(R Z7543 u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z749,(R (R Z4797 u8 8) u72 72),Z749,Z749⟩,⟨(R u27 Z1570 27),Z6301,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z2729 101),Z7079,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3591,(R Z7806 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3988 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z947 27),Z5165,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6725,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2950 57),(R Z7263 u99 99),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z472,Z4222,Z472,Z472⟩,⟨Z1201,(R Z5756 u36 36),Z1201,Z1201⟩,⟨(R u101 Z2322 101),(R Z6850 u99 99),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3219,(R (R Z7411 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨Z665,Z4668,Z665,Z665⟩,⟨(R u27 Z1403 27),Z6100,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2488,(R (R Z6966 u21 21) u85 85),Z2488,Z2488⟩,⟨Z3353,(R (R Z7575 u21 21) u85 85),Z3353,Z3353⟩⟩,⟨⟨Z771,(R (R (R Z4839 u8 8) u36 36) u72 72),Z771,Z771⟩,⟨(R Z1628 u30 30),(R Z6372 u104 104),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2796,(R Z7109 u99 99),Z2796,Z2796⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z801 u8 8),(R (R Z4873 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R Z6442 u21 21) u85 85),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2856 u120 120),Z7173,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z4038 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1018,Z5318,Z1018,Z1018⟩,⟨(R Z2193 u44 44),Z6752,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7307 u21 21) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4438,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5956,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2381,(R (R Z6888 u21 21) u85 85),Z2381,Z2381⟩,⟨(R u56 Z3269 56),Z7474,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z702,(R (R Z4761 u8 8) u72 72),Z702,Z702⟩,⟨(R u94 Z1527 94),(R Z6202 u104 104),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R (R Z2591 u98 98) u116 116),Z7022,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3437,(R (R Z7631 u21 21) u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3835,Z35,Z35⟩,⟨(R u65 Z866 65),(R (R Z4902 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1893 101),(R Z6608 u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u56 Z2874 56),Z7197,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R Z297 u72 72),Z4110,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1114,Z5385,Z1114,Z1114⟩,⟨(R u108 Z2260 108),(R Z6785 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3144 121),Z7337,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z582,Z4550,Z582,Z582⟩,⟨(R u27 Z1362 27),Z6010,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2431,Z6917,Z2431,Z2431⟩,⟨Z3293,(R (R Z7499 u21 21) u85 85),Z3293,Z3293⟩⟩,⟨⟨Z719,(R (R Z4783 u8 8) u72 72),Z719,Z719⟩,⟨(R u94 Z1548 94),(R Z6261 u104 104),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u52 Z2656 52),Z7048,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3527,(R (R Z7770 u99 99) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z924,Z5099,Z924,Z924⟩,⟨(R u37 Z1960 37),Z6672,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2936 121),(R (R Z7222 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4164,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1180,Z5508,Z1180,Z1180⟩,⟨(R u37 Z2281 37),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3195,Z7387,Z3195,Z3195⟩⟩,⟨⟨(R u108 Z610 108),Z4610,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1389 91),(R Z6066 u99 99),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2460 u44 44),Z6944,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3319,Z7554,Z3319,Z3319⟩⟩,⟨⟨Z753,(R (R (R Z4803 u8 8) u36 36) u72 72),Z753,Z753⟩,⟨(R u91 Z1584 91),(R Z6318 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2740 101),Z7083,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3615,(R Z7816 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z3998 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z967 91),Z5184,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2106 121),Z6730,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2954 57),(R Z7269 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z481,Z4250,Z481,Z481⟩,⟨(R u56 Z1210 56),(R Z5774 u36 36),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2341,(R Z6855 u99 99),Z2341,Z2341⟩,⟨Z3240,(R (R Z7418 u21 21) u85 85),Z3240,Z3240⟩⟩,⟨⟨Z670,Z4686,Z670,Z670⟩,⟨(R u91 Z1423 91),(R (R Z6118 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2519 121),(R Z6973 u99 99),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3375,(R (R (R Z7599 u21 21) u85 85) u99 99),Z3375,Z3375⟩⟩,⟨⟨Z775,(R (R Z4846 u8 8) u72 72),Z775,Z775⟩,⟨(R u94 Z1636 94),(R (R Z6402 u21 21) u85 85),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R Z2801 u120 120),Z7115,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z813,(R (R Z4877 u8 8) u72 72),Z813,Z813⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z6569 u99 99) u104 104),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u56 Z2862 56),(R Z7180 u104 104),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4046 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1029,Z5331,Z1029,Z1029⟩,⟨Z2209,Z6761,Z2209,Z2209⟩,⟨(R Z3075 u44 44),Z7317,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u91 Z546 91),Z4462,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1307,Z5965,Z1307,Z1307⟩,⟨Z2391,Z6895,Z2391,Z2391⟩,⟨(R u56 Z3273 56),Z7480,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z706,(R (R Z4766 u8 8) u72 72),Z706,Z706⟩,⟨(R u94 Z1534 94),Z6221,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u52 Z2600 52),Z7028,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3460,(R Z7655 u99 99),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3859,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z896,(R Z5014 u36 36),Z896,Z896⟩,⟨(R u101 Z1897 101),(R Z6618 u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 (R u52 Z2878 52) 56),(R (R Z7202 u21 21) u85 85),(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨(R Z321 u8 8),Z4126,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1133,Z5403,Z1133,Z1133⟩,⟨(R u108 Z2264 108),Z6791,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3170,(R (R Z7362 u99 99) u104 104),Z3170,Z3170⟩⟩,⟨⟨(R Z591 u44 44),(R Z4564 u36 36),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1368 27),Z6028,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2435,(R Z6924 u104 104),Z2435,Z2435⟩,⟨Z3300,Z7506,Z3300,Z3300⟩⟩,⟨⟨Z729,(R (R Z4788 u8 8) u72 72),Z729,Z729⟩,⟨(R u94 Z1552 94),Z6274,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u56 (R u52 Z2665 52) 56),Z7056,(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩,⟨Z3564,(R (R Z7775 u99 99) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z931,(R Z5128 u36 36),Z931,Z931⟩,⟨(R u37 Z1970 37),Z6704,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2940 121),(R Z7229 u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4184,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1184,(R Z5610 u36 36),Z1184,Z1184⟩,⟨(R u101 Z2304 101),(R (R Z6817 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u94 Z3199 94),Z7396,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z621,Z4622,Z621,Z621⟩,⟨(R u91 Z1393 91),Z6078,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2467 108),(R Z6951 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3327,Z7559,Z3327,Z3327⟩⟩,⟨⟨Z758,(R (R Z4807 u8 8) u72 72),Z758,Z758⟩,⟨(R u91 Z1591 91),Z6340,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2760,Z7092,Z2760,Z2760⟩,⟨Z3632,Z7836,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4006 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z977 91),Z5192,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u34 Z2135 34),(R (R Z6735 u21 21) u85 85),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2975 121),Z7281,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z497,Z4270,Z497,Z497⟩,⟨Z1232,(R Z5786 u36 36),Z1232,Z1232⟩,⟨(R Z2350 u38 38),(R Z6862 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3251,(R Z7425 u99 99),Z3251,Z3251⟩⟩,⟨⟨Z675,Z4732,Z675,Z675⟩,⟨(R u91 Z1427 91),Z6162,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2541,Z6979,Z2541,Z2541⟩,⟨Z3382,(R (R (R Z7604 u21 21) u85 85) u99 99),Z3382,Z3382⟩⟩,⟨⟨Z780,(R (R Z4856 u8 8) u72 72),Z780,Z780⟩,⟨(R u94 Z1644 94),(R (R (R Z6416 u21 21) u85 85) u99 99),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2805 u120 120),(R Z7144 u99 99),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z825 u72 72),(R (R Z4884 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u37 Z1879 37),(R Z6580 u99 99),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 (R u52 Z2866 52) 56),Z7186,(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨Z247,Z4070,Z247,Z247⟩,⟨(R Z1038 u116 116),Z5361,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u108 Z2252 108),Z6767,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3106 57),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4508,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1332 u30 30),(R (R Z5978 u21 21) u85 85),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨Z2404,Z6900,Z2404,Z2404⟩,⟨Z3277,Z7487,Z3277,Z3277⟩⟩,⟨⟨Z710,(R (R (R Z4774 u8 8) u36 36) u72 72),Z710,Z710⟩,⟨(R u94 Z1539 94),Z6230,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R Z2642 u116 116),Z7036,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3469,(R Z7664 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z907,Z5073,Z907,Z907⟩,⟨(R u101 Z1902 101),(R Z6628 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2924 57),Z7209,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z343,Z4144,Z343,Z343⟩,⟨Z1137,Z5451,Z1137,Z1137⟩,⟨(R u108 Z2268 108),(R Z6798 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R Z3182 u30 30),(R Z7371 u104 104),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4582 u36 36),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1379 91),Z6036,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2443,Z6931,Z2443,Z2443⟩,⟨Z3309,(R (R Z7531 u99 99) u104 104),Z3309,Z3309⟩⟩,⟨⟨Z738,(R (R Z4792 u8 8) u72 72),Z738,Z738⟩,⟨(R u27 Z1560 27),Z6288,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2706 37),(R (R Z7069 u21 21) u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3575,(R Z7789 u99 99),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z113,(R (R Z3980 u8 8) u72 72),Z113,Z113⟩,⟨Z935,(R Z5152 u36 36),Z935,Z935⟩,⟨(R u37 Z1974 37),Z6715,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2945 121),Z7235,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z455,Z4210,Z455,Z455⟩,⟨(R Z1196 u85 85),Z5705,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2313 101),Z6824,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u94 Z3203 94),Z7406,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z644,Z4652,Z644,Z644⟩,⟨(R u27 Z1397 27),Z6090,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2474 108),(R (R Z6959 u21 21) u85 85),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3341,(R (R (R Z7569 u21 21) u85 85) u99 99),Z3341,Z3341⟩⟩,⟨⟨Z764,(R (R Z4812 u8 8) u72 72),Z764,Z764⟩,⟨(R u91 Z1598 91),(R (R Z6350 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2771,(R (R (R Z7098 u21 21) u85 85) u99 99),Z2771,Z2771⟩,⟨Z3639,Z7846,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z181,(R (R Z4014 u8 8) u72 72),Z181,Z181⟩,⟨Z989,Z5282,Z989,Z989⟩,⟨Z2150,Z6743,Z2150,Z2150⟩,⟨(R u121 Z2979 121),Z7286,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z506,Z4304,Z506,Z506⟩,⟨(R (R Z1251 u72 72) u120 120),Z5815,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2355 u38 38),Z6873,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3260,Z7431,Z3260,Z3260⟩⟩,⟨⟨Z682,(R (R Z4751 u8 8) u72 72),Z682,Z682⟩,⟨Z1446,Z6174,Z1446,Z1446⟩,⟨(R u52 (R u34 Z2557 34) 52),(R Z7004 u99 99),(R u52 (R u34 Z2557 34) 52),(R u52 (R u34 Z2557 34) 52)⟩,⟨Z3390,(R (R (R Z7610 u21 21) u85 85) u104 104),Z3390,Z3390⟩⟩,⟨⟨Z787,(R (R (R Z4861 u8 8) u36 36) u72 72),Z787,Z787⟩,⟨(R u94 Z1648 94),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u56 Z2813 56),Z7158,(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3724,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z798 u8 8),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6438 u21 21) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2853 u120 120),Z7166,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4026 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u52 Z1008 52),Z5312,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z2168 u98 98),Z6749,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7294 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z511,(R Z4430 u36 36),Z511,Z511⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5868,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2378,Z6882,Z2378,Z2378⟩,⟨(R u56 Z3266 56),(R Z7463 u104 104),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z699,(R (R (R Z4758 u8 8) u36 36) u72 72),Z699,Z699⟩,⟨(R u94 Z1476 94),(R Z6197 u99 99),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z7013 u104 104),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3420,(R (R Z7622 u21 21) u85 85),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z830,(R (R Z4892 u8 8) u72 72),Z830,Z830⟩,⟨(R u101 Z1890 101),(R Z6598 u99 99),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 (R u52 Z2871 52) 56),(R Z7193 u99 99),(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨(R Z294 u72 72),Z4090,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1107,(R Z5379 u36 36),Z1107,Z1107⟩,⟨(R u108 Z2257 108),Z6777,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3136 121),(R (R Z7331 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z570,Z4530,Z570,Z570⟩,⟨(R u94 Z1351 94),(R Z6000 u104 104),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2427,Z6912,Z2427,Z2427⟩,⟨(R u56 Z3282 56),(R (R Z7495 u21 21) u85 85),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z715,(R (R Z4779 u8 8) u72 72),Z715,Z715⟩,⟨(R u94 Z1545 94),(R Z6257 u99 99),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u52 Z2651 52),Z7041,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3483,Z7679,Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z921,Z5085,Z921,Z921⟩,⟨(R u101 Z1941 101),Z6666,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2933 121),(R (R Z7215 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z350 u72 72),Z4156,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1148,(R Z5471 u36 36),Z1148,Z1148⟩,⟨(R u108 Z2274 108),Z6805,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3192,Z7383,Z3192,Z3192⟩⟩,⟨⟨(R u108 Z606 108),Z4594,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1385 91),(R (R Z6050 u21 21) u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2451,Z6940,Z2451,Z2451⟩,⟨(R Z3315 u120 120),(R Z7544 u104 104),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z750,(R (R Z4798 u8 8) u72 72),Z750,Z750⟩,⟨(R u27 Z1571 27),(R Z6313 u99 99),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2732 101),Z7080,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3593,(R Z7809 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3990 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z951 27),Z5171,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u57 Z2067 57),Z6726,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2951 57),(R Z7264 u99 99),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z475,Z4226,Z475,Z475⟩,⟨Z1202,(R Z5758 u36 36),Z1202,Z1202⟩,⟨Z2325,(R Z6851 u99 99),Z2325,Z2325⟩,⟨Z3233,(R (R (R Z7414 u21 21) u85 85) u99 99),Z3233,Z3233⟩⟩,⟨⟨Z666,Z4670,Z666,Z666⟩,⟨(R u27 Z1404 27),Z6102,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u57 Z2490 57),(R (R Z6968 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3359,(R (R Z7576 u21 21) u85 85),Z3359,Z3359⟩⟩,⟨⟨Z772,(R (R Z4840 u8 8) u72 72),Z772,Z772⟩,⟨(R Z1629 u30 30),Z6396,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2797,(R Z7110 u104 104),Z2797,Z2797⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3749,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z802 u8 8),(R (R Z4874 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R Z6444 u21 21) u85 85),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2857 u120 120),Z7174,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4040 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1021,Z5319,Z1021,Z1021⟩,⟨(R u108 Z2197 108),(R Z6756 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7311 u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4442,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5960,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2382,Z6889,Z2382,Z2382⟩,⟨Z3270,Z7476,Z3270,Z3270⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4762 u8 8) u72 72),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1528 94),(R Z6204 u104 104),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R Z2592 u98 98),Z7024,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3441,(R (R Z7632 u21 21) u85 85),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3839,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z878 u85 85),(R Z4911 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1894 101),(R Z6609 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2875 56),Z7199,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z298,Z4114,Z298,Z298⟩,⟨(R (R Z1117 u21 21) u30 30),Z5387,(R (R Z1117 u21 21) u30 30),(R (R Z1117 u21 21) u30 30)⟩,⟨(R u108 Z2261 108),Z6787,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3155,Z7338,Z3155,Z3155⟩⟩,⟨⟨(R Z588 u44 44),(R Z4554 u36 36),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1363 27),Z6018,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2432,(R (R Z6919 u21 21) u85 85),Z2432,Z2432⟩,⟨Z3294,(R (R Z7500 u21 21) u85 85),Z3294,Z3294⟩⟩,⟨⟨Z724,(R (R Z4784 u8 8) u72 72),Z724,Z724⟩,⟨(R u94 Z1549 94),(R Z6262 u104 104),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u56 (R u52 Z2658 52) 56),Z7050,(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩,⟨Z3531,(R (R Z7771 u99 99) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨Z925,Z5112,Z925,Z925⟩,⟨(R u37 Z1961 37),Z6678,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2937 121),(R (R Z7224 u21 21) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4178,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1181,Z5556,Z1181,Z1181⟩,⟨(R u37 Z2284 37),(R (R Z6812 u21 21) u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3196,Z7389,Z3196,Z3196⟩⟩,⟨⟨(R u108 Z611 108),Z4614,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1390 91),(R Z6068 u99 99),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2462 108),Z6945,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3321,Z7555,Z3321,Z3321⟩⟩,⟨⟨Z754,(R (R Z4804 u8 8) u72 72),Z754,Z754⟩,⟨(R u91 Z1585 91),Z6328,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2753,(R Z7087 u104 104),Z2753,Z2753⟩,⟨Z3616,(R Z7817 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4000 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z970 91),Z5185,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2112,Z6731,Z2112,Z2112⟩,⟨(R u57 Z2956 57),(R Z7270 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z484,Z4254,Z484,Z484⟩,⟨(R u56 Z1214 56),(R Z5776 u36 36),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2342,(R Z6857 u104 104),Z2342,Z2342⟩,⟨Z3245,(R (R Z7420 u21 21) u85 85),Z3245,Z3245⟩⟩,⟨⟨Z671,Z4724,Z671,Z671⟩,⟨(R u91 Z1424 91),(R Z6134 u99 99),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2523 121),(R Z6974 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3376,(R (R (R Z7600 u21 21) u85 85) u99 99),Z3376,Z3376⟩⟩,⟨⟨Z776,(R (R Z4847 u8 8) u72 72),Z776,Z776⟩,⟨Z1640,(R (R Z6404 u21 21) u85 85),Z1640,Z1640⟩,⟨(R Z2802 u120 120),Z7116,(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z819,(R (R Z4880 u8 8) u72 72),Z819,Z819⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z6570 u99 99) u104 104),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u56 Z2863 56),Z7182,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4048 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1032,Z5338,Z1032,Z1032⟩,⟨(R Z2222 u99 99),Z6762,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u108 Z3090 108),Z7319,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u91 Z550 91),Z4466,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1329 u30 30),Z5966,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2392,Z6896,Z2392,Z2392⟩,⟨Z3274,Z7481,Z3274,Z3274⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4769 u8 8) u72 72),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1535 94),Z6222,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u52 Z2604 52),Z7030,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3462,(R Z7657 u99 99),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z898,Z5065,Z898,Z898⟩,⟨(R u101 Z1898 101),(R Z6620 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2879 56),Z7203,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R Z322 u8 8),Z4128,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1134,Z5405,Z1134,Z1134⟩,⟨(R u108 Z2265 108),Z6792,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3172,(R Z7364 u99 99),Z3172,Z3172⟩⟩,⟨⟨Z593,(R Z4566 u36 36),Z593,Z593⟩,⟨(R u27 Z1369 27),Z6030,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2437,Z6926,Z2437,Z2437⟩,⟨Z3302,Z7507,Z3302,Z3302⟩⟩,⟨⟨Z732,(R (R (R Z4789 u8 8) u36 36) u72 72),Z732,Z732⟩,⟨(R u27 Z1554 27),Z6276,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 (R Z2671 u36 36) 52),(R Z7060 u104 104),(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩,⟨Z3566,(R Z7782 u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3974 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z932,Z5135,Z932,Z932⟩,⟨(R u37 Z1971 37),Z6712,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2941 121),(R Z7230 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4186,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1193,Z5677,Z1193,Z1193⟩,⟨(R u101 Z2307 101),(R Z6820 u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u94 Z3200 94),(R (R Z7398 u21 21) u85 85),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z640,Z4642,Z640,Z640⟩,⟨Z1394,Z6080,Z1394,Z1394⟩,⟨(R u108 Z2468 108),Z6953,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3331,Z7564,Z3331,Z3331⟩⟩,⟨⟨Z759,(R (R Z4808 u8 8) u72 72),Z759,Z759⟩,⟨(R u91 Z1592 91),Z6344,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2762,Z7093,Z2762,Z2762⟩,⟨Z3633,Z7840,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4008 u8 8) u72 72),Z175,Z175⟩,⟨(R u91 Z979 91),(R Z5198 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z2140 u44 44),Z6736,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2976 121),Z7282,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z498,(R Z4274 u36 36),Z498,Z498⟩,⟨(R Z1248 u72 72),Z5797,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2351 u38 38),Z6869,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3257,(R Z7426 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z676,(R (R Z4736 u8 8) u72 72),Z676,Z676⟩,⟨(R u91 Z1428 91),Z6166,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u52 (R u34 Z2544 34) 52),Z6980,(R u52 (R u34 Z2544 34) 52),(R u52 (R u34 Z2544 34) 52)⟩,⟨Z3384,(R (R (R Z7606 u21 21) u85 85) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z781,(R (R Z4857 u8 8) u72 72),Z781,Z781⟩,⟨(R u94 Z1645 94),(R (R (R Z6417 u21 21) u85 85) u104 104),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2806,(R Z7146 u104 104),Z2806,Z2806⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3784,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z826,(R (R Z4886 u8 8) u72 72),Z826,Z826⟩,⟨(R u37 Z1881 37),(R Z6581 u99 99),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u56 Z2867 56),Z7187,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4072,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1039 u116 116),(R Z5373 u36 36),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u108 Z2253 108),(R Z6771 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3112 57),(R (R Z7326 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4514 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1344 94),(R (R Z5980 u21 21) u85 85),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2406,Z6901,Z2406,Z2406⟩,⟨(R u56 Z3278 56),Z7488,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4775 u8 8) u72 72),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1540 94),Z6236,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R (R Z2644 u99 99) u116 116),Z7037,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3470,(R Z7665 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3866,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z911,Z5074,Z911,Z911⟩,⟨(R u101 Z1903 101),Z6654,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2929 57),Z7210,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z346,Z4146,Z346,Z346⟩,⟨(R u94 Z1138 94),Z5453,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u108 Z2269 108),Z6800,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3183 u30 30),(R Z7372 u104 104),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4584 u36 36),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1380 91),Z6038,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2444,Z6932,Z2444,Z2444⟩,⟨(R Z3311 u120 120),(R Z7533 u99 99),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z739,(R (R Z4793 u8 8) u72 72),Z739,Z739⟩,⟨(R u27 Z1564 27),(R (R Z6297 u21 21) u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2712 37),Z7070,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3577,(R Z7790 u99 99),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3982 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z936,(R Z5154 u36 36),Z936,Z936⟩,⟨(R u101 Z1998 101),(R (R Z6718 u21 21) u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2946,Z7236,Z2946,Z2946⟩⟩,⟨⟨Z459,(R Z4214 u36 36),Z459,Z459⟩,⟨(R Z1197 u85 85),Z5735,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2316 101),Z6826,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u94 Z3204 94),Z7408,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z647,Z4662,Z647,Z647⟩,⟨(R u27 Z1398 27),Z6092,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2477,(R (R (R Z6962 u21 21) u85 85) u99 99),Z2477,Z2477⟩,⟨Z3343,(R (R (R Z7570 u21 21) u85 85) u104 104),Z3343,Z3343⟩⟩,⟨⟨Z765,(R (R Z4815 u8 8) u72 72),Z765,Z765⟩,⟨Z1606,(R Z6366 u99 99),Z1606,Z1606⟩,⟨(R Z2778 u38 38),(R (R (R Z7099 u21 21) u85 85) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3641,Z7848,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4016 u8 8) u72 72),Z182,Z182⟩,⟨(R u52 Z999 52),Z5283,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u108 Z2155 108),Z6745,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2980 121),Z7290,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z507,Z4314,Z507,Z507⟩,⟨(R (R Z1252 u72 72) u120 120),Z5816,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2367,Z6875,Z2367,Z2367⟩,⟨Z3262,(R (R Z7453 u99 99) u104 104),Z3262,Z3262⟩⟩,⟨⟨Z684,(R (R Z4752 u8 8) u72 72),Z684,Z684⟩,⟨Z1447,Z6176,Z1447,Z1447⟩,⟨(R u34 Z2560 34),(R Z7007 u99 99),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3412,(R (R (R Z7611 u21 21) u85 85) u104 104),Z3412,Z3412⟩⟩,⟨⟨Z789,(R (R (R Z4862 u8 8) u36 36) u72 72),Z789,Z789⟩,⟨Z1649,(R (R Z6425 u21 21) u85 85),Z1649,Z1649⟩,⟨(R u56 Z2815 56),Z7160,(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28261 ok28261)
