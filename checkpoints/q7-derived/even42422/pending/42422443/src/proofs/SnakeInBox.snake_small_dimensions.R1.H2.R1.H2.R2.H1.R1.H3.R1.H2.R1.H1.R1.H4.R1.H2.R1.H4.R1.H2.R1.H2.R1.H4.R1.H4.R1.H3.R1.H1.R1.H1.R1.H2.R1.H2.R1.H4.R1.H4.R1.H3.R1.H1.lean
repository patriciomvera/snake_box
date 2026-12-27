import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s41658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 57349) (lf 57349)) (node (lf 123705863954589) (lf 7084324429206577840156) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557138589) (lf 792710509358350344) (lf 106115557138589) (lf 106115557138589)) (node (lf 15369543845) (lf 7305793455477668479024) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740061028098481635332) (lf 10604339230) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318121824393) (lf 6862999537914772619308) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728707) (lf 738668413609869326) (lf 1728707) (lf 1728707)) (lf 16175194289)) (node (node (lf 117110136316053) (lf 1135039060579942512) (lf 117110136316053) (lf 117110136316053)) (node (lf 1071961176664227982) (lf 103366106644540) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1925315) (lf 7231817309306648477710) (lf 1925315) (lf 1925315)) (lf 1024117)) (node (node (lf 33537319477275) (lf 116560312827956) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564823) (lf 806241101060374560) (lf 1564823) (lf 1564823)) (node (lf 1108003719927611542) (lf 6936696432321592819738) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3277083))) (node (node (node (lf 1138823) (lf 3162463) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 9297915704756752678942) (lf 1351717) (lf 1351717)) (node (lf 4228341807) (lf 5682263782215928414216) (lf 4228341807) (lf 4228341807)) (lf 15504023721)) (node (node (lf 1269899) (lf 15033172035) (lf 1269899) (lf 1269899)) (node (lf 1342104577880981538) (lf 9298059832039456702516) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 47833655336967) (lf 720660612170121242) (lf 47833655336967) (lf 47833655336967)) (lf 2023603)) (node (node (lf 10671546515) (lf 98966515908636) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783085) (lf 1112473779885522958) (lf 106114751783085) (lf 106114751783085)) (node (lf 647183) (lf 8781388847497343172622) (lf 647183) (lf 647183)) (lf 17114833089)) (node (node (lf 103914654638229) (lf 123158724870216) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953526453) (lf 846775147242684452) (lf 12953526453) (lf 12953526453)) (node (lf 14698569883) (lf 7305757414586021543962) (lf 14698569883) (lf 14698569883)) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3260781) (lf 9463472261) (lf 9463472261)) (node (lf 95119098552453) (lf 6641611585233067819048) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356162593) (lf 8781343808202534502408) (lf 35738356162593) (lf 35738356162593)) (lf 8389533797)) (node (node (lf 783713206178758790) (lf 954870333855924252) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103915728511141) (lf 1112477078017802248) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455614661) (lf 882795696313892900) (lf 114912455614661) (lf 114912455614661)) (lf 7852433461)) (node (node (lf 10268893333) (lf 102265856147496) (lf 10268893333) (lf 10268893333)) (node (lf 1532083) (lf 1112473780288176148) (lf 1532083) (lf 1532083)) (node (lf 1008921229322191048) (lf 5903651739295679725588) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3260675)) (node (node (lf 17044242358287) (lf 131956697071716) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227824150620029082) (lf 891811144321777712) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8523620383) (lf 7231916398394055458848) (lf 8523620383) (lf 8523620383)) (lf 3506485))) (node (node (node (lf 4764852231) (lf 3424633) (lf 4764852231) (lf 4764852231)) (node (lf 15503515811) (lf 7822284270745919422504) (lf 15503515811) (lf 15503515811)) (node (lf 12953559225) (lf 7305703361494888349704) (lf 12953559225) (lf 12953559225)) (lf 110621361578709332299202606)) (node (node (lf 7748434236364146507923) (lf 1080971124496269356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243471) (lf 78074721230862) (lf 4228243471) (lf 4228243471)) (node (lf 1712329) (lf 936857583540109382) (lf 1712329) (lf 1712329)) (lf 2056315)) (node (node (lf 32437539397651) (lf 125355869110316) (lf 32437539397651) (lf 32437539397651)) (node (lf 9002857885867424759956) (lf 720660606197432346) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704933397) (lf 7231916391796985692180) (lf 5704933397) (lf 5704933397)) (lf 3293455)) (node (node (lf 855771350710796430) (lf 9297933715856727310360) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738221912093) (lf 1071960077420576828) (lf 35738221912093) (lf 35738221912093)) (node (lf 6913040483) (lf 7674638258362913259556) (lf 6913040483) (lf 6913040483)) (lf 3522881)))) (node (node (node (node (lf 155655) (lf 3211601) (lf 155655) (lf 155655)) (node (lf 1008894837821505688) (lf 8486276978811053899804) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139100905971869) (lf 936825697434468360) (lf 139100905971869) (lf 139100905971869)) (node (lf 61029808136231) (lf 8781541988576371720240) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9740205152083657170950) (lf 13087604776) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 97318121808009) (lf 8855247897879028072492) (lf 97318121808009) (lf 97318121808009)) (node (lf 11953940565910847266882) (lf 891790800940744718) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 1974481)) (node (node (lf 7822230218758660702340) (lf 95667712540696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62125695688745) (lf 108863664783430) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027432133) (lf 6051252710184853962766) (lf 14027432133) (lf 14027432133)) (lf 139105000128700)) (node (node (lf 4093878299) (lf 12080578612) (lf 4093878299) (lf 4093878299)) (node (lf 2023575) (lf 882803943993278496) (lf 2023575) (lf 2023575)) (node (lf 15101255833) (lf 8781370839695903424538) (lf 15101255833) (lf 15101255833)) (lf 3211553))) (node (node (node (lf 1335435) (lf 3342687) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 9371729702649489375262) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 6936642379230459625480) (lf 8523341871) (lf 8523341871)) (lf 16175112361)) (node (node (lf 774704907278172292) (lf 16107044931) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 163831125229602) (lf 8855464078357723643962) (lf 163831125229602) (lf 163831125229602)) (node (lf 8486466157489772093634) (lf 891797398010511386) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1859795)) (node (node (lf 14429642887) (lf 123155772080156) (lf 14429642887) (lf 14429642887)) (node (lf 864788446912544936) (lf 806241099852414990) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14027448463) (lf 7674638246268285353998) (lf 14027448463) (lf 14027448463)) (lf 16980517089)) (node (node (lf 846764701413228692) (lf 13422755912) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953526425) (lf 891811143516471332) (lf 12953526425) (lf 12953526425)) (node (lf 6510256157) (lf 7674728324857902694426) (lf 6510256157) (lf 6510256157)) (lf 3326251))) (node (node (node (lf 10000375941) (lf 3211631) (lf 10000375941) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 9297942731852075089960) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806208975238779568160) (lf 7231844327605877866504) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 200118633267244)) (node (node (lf 7600842271574514024582) (lf 878296495940796446) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103365905588388) (lf 1112485874110955528) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027399367) (lf 846773496364630064) (lf 14027399367) (lf 14027399367)) (lf 16443547861)) (node (node (lf 88520954912905) (lf 125355600674856) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339638464533) (lf 806241100255068180) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080987069898653896) (lf 8781343814799604269076) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 3547567)) (node (node (lf 88521357615255) (lf 16912449656) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026797) (lf 936847140595564592) (lf 35738222026797) (lf 35738222026797)) (node (lf 1576312651909808158) (lf 7231970441589584003104) (lf 1576312651909808158) (lf 1576312651909808158)) (lf 3522871))) (node (node (node (lf 11208302727) (lf 3539321) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 9371810772940340330536) (lf 1384489) (lf 1384489)) (node (lf 106115288670369) (lf 7305757404690416893960) (lf 106115288670369) (lf 106115288670369)) (lf 9372026984762366017710)) (node (node (lf 29139004497941) (lf 900827139535339566) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524477583) (lf 98416626597914) (lf 97318524477583) (lf 97318524477583)) (node (lf 647235) (lf 5903624714399380570126) (lf 647235) (lf 647235)) (lf 17114833147)) (node (node (lf 1270046982769172498) (lf 138550008840236) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 466967) (lf 806234503587856410) (lf 466967) (lf 466967)) (node (lf 14295916741) (lf 7231970434992514236436) (lf 14295916741) (lf 14295916741)) (lf 3195157)) (node (node (lf 53330676293663) (lf 8264852999531353325596) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570810925) (lf 1112503470323793988) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504007331) (lf 7674692301558441803812) (lf 15504007331) (lf 15504007331)) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3342673) (lf 548883) (lf 548883)) (node (lf 1008911880453062808) (lf 6862999529118679597084) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9298023808194401697948) (lf 5903597689503081414664) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504007367) (lf 8781532987974186729532) (lf 15504007367) (lf 15504007367))) (node (node (lf 756688309476966532) (lf 13087653934) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11342749833) (lf 9298023798844391161900) (lf 11342749833) (lf 11342749833)) (node (lf 125908377182341) (lf 720657313635237908) (lf 125908377182341) (lf 125908377182341)) (lf 1007715)) (node (node (lf 2080579607) (lf 123155503644696) (lf 2080579607) (lf 2080579607)) (node (lf 62126769446957) (lf 114358605504592) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465223) (lf 7305631307199385174030) (lf 5436465223) (lf 5436465223)) (lf 14093884496544902529086)) (node (node (lf 4093878293) (lf 125356808634426) (lf 4093878293) (lf 4093878293)) (node (lf 3825639449) (lf 891800695136108576) (lf 3825639449) (lf 3825639449)) (node (lf 14295834777) (lf 7674584209669826576410) (lf 14295834777) (lf 14295834777)) (lf 3195173))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 9298185920734395400222) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114341567) (lf 8781316786604770230280) (lf 17114341567) (lf 17114341567)) (lf 131956832239784)) (node (node (lf 7527046286980775231620) (lf 16913031292) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 401453) (lf 76974941167624) (lf 401453) (lf 401453)) (node (lf 8486466157489704943750) (lf 792721504743063584) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2007157)) (node (node (lf 18143619751945) (lf 138548935098396) (lf 18143619751945) (lf 18143619751945)) (node (lf 1080969475564880040) (lf 882803942785318926) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1712209) (lf 7674692289463813898254) (lf 1712209) (lf 1712209)) (lf 139654890127584)) (node (node (lf 1302559) (lf 131955623329876) (lf 1302559) (lf 1302559)) (node (lf 4094124059) (lf 936838890433151012) (lf 4094124059) (lf 4094124059)) (node (lf 191321466372124) (lf 8781587012478017601562) (lf 191321466372124) (lf 191321466372124)) (lf 3211569))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 810740299956912168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421873) (lf 6493992579054663139336) (lf 106115691421873) (lf 106115691421873)) (lf 1957999)) (node (node (lf 1812127763) (lf 837761894164414504) (lf 1812127763) (lf 1812127763)) (node (lf 846773498580074636) (lf 1112496869227397128) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13490512009) (lf 1071953477733564464) (lf 13490512009) (lf 13490512009)) (lf 1040503)) (node (node (lf 10268876937) (lf 95669054717996) (lf 10268876937) (lf 10268876937)) (node (lf 93091568007182266614972436) (lf 882803943187972116) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430150867) (lf 7231844334202947633172) (lf 14430150867) (lf 14430150867)) (lf 3227913)) (node (node (lf 105014166282383) (lf 702645112806801432) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064504349) (lf 1112519961656279088) (lf 33539064504349) (lf 33539064504349)) (node (lf 794705) (lf 7305793446681575456800) (lf 794705) (lf 794705)) (lf 3178813))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 31338833158153) (lf 1134999473396580392) (lf 31338833158153) (lf 31338833158153)) (node (lf 7121298999747529801888) (lf 7674728314962298044424) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9372022478413690945710)) (node (node (lf 83418980840616371656237074) (lf 107214464286772) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 131403519221903) (lf 90169349136420) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794253) (lf 7231790287708884205582) (lf 1794253) (lf 1794253)) (lf 17114816747)) (node (node (lf 102815008776339) (lf 105564793733166) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564857) (lf 882803943590625306) (lf 1564857) (lf 1564857)) (node (lf 16443416725) (lf 7305793440084505690132) (lf 16443416725) (lf 16443416725)) (lf 3227927)) (node (node (lf 10625612834976808796184) (lf 6862945485923151052828) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557187757) (lf 1112503470458011718) (lf 106115557187757) (lf 106115557187757)) (node (lf 6778806341) (lf 8781532974780047196196) (lf 6778806341) (lf 6778806341)) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3244381) (lf 1138821) (lf 1138821)) (node (lf 811043) (lf 7084387479601361141788) (lf 811043) (lf 811043)) (node (lf 4362592315) (lf 7231763262812585050120) (lf 4362592315) (lf 4362592315)) (node (lf 131407143297191) (lf 7674737355146901635140) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 900812294652502150) (lf 13423370312) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12416524425) (lf 8412553066105004310580) (lf 12416524425) (lf 12416524425)) (node (lf 8412670170696942895236) (lf 882786900220870676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2007251)) (node (node (lf 10268893331) (lf 86871887822876) (lf 10268893331) (lf 10268893331)) (node (lf 11216124826914795126824) (lf 130851279921262) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 647239) (lf 6936714440123032567822) (lf 647239) (lf 647239)) (lf 140204578824383)) (node (node (lf 86322065875085) (lf 125357211287616) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120705081) (lf 936836691409895456) (lf 8120705081) (lf 8120705081)) (node (lf 123159665344664) (lf 7305703371390492999706) (lf 123159665344664) (lf 123159665344664)) (lf 3326245))) (node (node (node (lf 4630585349) (lf 3424615) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414894044227608580) (lf 8264916056523206393896) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819226783) (lf 6936669400828223897608) (lf 12819226783) (lf 12819226783)) (lf 131956697792680)) (node (node (lf 1216014782356905990) (lf 774704902311346204) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 33538393350181) (lf 806222407751811080) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120453641) (lf 936836692819181600) (lf 44535120453641) (lf 44535120453641)) (lf 8121131061)) (node (node (lf 10330428896601853558792) (lf 98966650126366) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 483379) (lf 936847138313863182) (lf 483379) (lf 483379)) (node (lf 1513271052884099144) (lf 8781532962685419290638) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 138554573062336)) (node (node (lf 2214846487) (lf 126458870415456) (lf 2214846487) (lf 2214846487)) (node (lf 105016045559963) (lf 1112492473865175088) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523620439) (lf 7305649331493499338784) (lf 8523620439) (lf 8523620439)) (lf 3375413))) (node (node (node (lf 1543577607) (lf 3539315) (lf 1543577607) (lf 1543577607)) (node (lf 6912598055) (lf 837761897721184296) (lf 6912598055) (lf 6912598055)) (node (lf 12953575601) (lf 7674584199774221926408) (lf 12953575601) (lf 12953575601)) (lf 69826438291503)) (node (node (lf 10403094675) (lf 878300894926897196) (lf 10403094675) (lf 10403094675)) (node (lf 3288719375) (lf 1112497968739041288) (lf 3288719375) (lf 3288719375)) (node (lf 114912455598217) (lf 1071960074803331132) (lf 114912455598217) (lf 114912455598217)) (lf 2023639)) (node (node (lf 12416458905) (lf 109962706092076) (lf 12416458905) (lf 12416458905)) (node (lf 103915996881045) (lf 936847138716516372) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 6936714443421567451156) (lf 14430134419) (lf 14430134419)) (lf 3162383)) (node (node (lf 720663361889681550) (lf 6641602569237720039448) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 68723570860061) (lf 936852081955274803) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843409) (lf 8781541979780278698016) (lf 1843409) (lf 1843409)) (lf 3326269))) (node (node (node (lf 1122313) (lf 10201096216) (lf 1122313) (lf 1122313)) (node (lf 10920724719606218145800) (lf 7379481350381815316524) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 680003) (lf 8781587002582412951560) (lf 680003) (lf 680003)) (lf 62129856716849)) (node (node (lf 117108525670547) (lf 1080987063388209219) (lf 117108525670547) (lf 117108525670547)) (node (lf 1071961176731410598) (lf 96766418903088) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1794255) (lf 5903651735997144842254) (lf 1794255) (lf 1794255)) (lf 16846119099)) (node (node (lf 8043618171440365453450) (lf 11677925422) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564851) (lf 1112503467505221658) (lf 1564851) (lf 1564851)) (node (lf 5839052823) (lf 8781541973183208931348) (lf 5839052823) (lf 5839052823)) (lf 3522841)) (node (node (lf 10625756967207516225560) (lf 9297915703657241051164) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 103916399599773) (lf 666609719791747080) (lf 103916399599773) (lf 103916399599773)) (node (lf 15369789637) (lf 7231970450385677025328) (lf 15369789637) (lf 15369789637)) (lf 3490121))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 155653) (lf 155653)) (node (lf 123705863954585) (lf 7379472334386467536924) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557073053) (lf 846753704886894600) (lf 106115557073053) (lf 106115557073053)) (node (lf 1099004218327990436) (lf 7674728336952530599984) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9740205143286557491204) (lf 10603749406) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879653543) (lf 7084360466799689891884) (lf 11879653543) (lf 11879653543)) (node (lf 1859779) (lf 792711609138413582) (lf 1859779) (lf 1859779)) (lf 16175194321)) (node (node (lf 6641530511650192507012) (lf 85772107743256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 107761535320115) (lf 1450033) (lf 1450033)) (node (lf 1925339) (lf 7305604285601620901902) (lf 1925339) (lf 1925339)) (lf 1024061)) (node (node (lf 2214830107) (lf 123157382692916) (lf 2214830107) (lf 2214830107)) (node (lf 2023615) (lf 1112485875721568288) (lf 2023615) (lf 2023615)) (node (lf 15101255893) (lf 7231844337501482516506) (lf 15101255893) (lf 15101255893)) (lf 3293467))) (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 8412490003615593103390) (lf 29139809902627) (lf 29139809902627)) (node (lf 4228341791) (lf 5903624711100845686792) (lf 4228341791) (lf 4228341791)) (lf 16175128745)) (node (node (lf 95118293049477) (lf 15033983072) (lf 95118293049477) (lf 95118293049477)) (node (lf 163830319906850) (lf 8855464075059188760628) (lf 163830319906850) (lf 163830319906850)) (node (lf 98530627489893313900199942) (lf 792718206208180250) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2056419)) (node (node (lf 14429642899) (lf 102265050841116) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849709) (lf 806232303759261710) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449731087) (lf 6936768483318561112078) (lf 7449731087) (lf 7449731087)) (lf 17114734817)) (node (node (lf 103914654638221) (lf 125357748158536) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416622761) (lf 1112492473059868708) (lf 12416622761) (lf 12416622761)) (node (lf 16846119067) (lf 7674692296060883664922) (lf 16846119067) (lf 16846119067)) (lf 3244331))) (node (node (node (lf 10000343173) (lf 3309933) (lf 10000343173) (lf 10000343173)) (node (lf 125905692598437) (lf 6862972514117985091624) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738221944865) (lf 6051252706886319079432) (lf 35738221944865) (lf 35738221944865)) (lf 7584129069)) (node (node (lf 927828394254614662) (lf 1026927927893983260) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 97318390243469) (lf 806234502379896840) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512069) (lf 891802895568650276) (lf 13490512069) (lf 13490512069)) (lf 16980549861)) (node (node (lf 88520954929289) (lf 105564391079976) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466531) (lf 806232304161914900) (lf 1466531) (lf 1466531)) (node (lf 1080978823360118984) (lf 7231817312605183361044) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3318163)) (node (node (lf 2080595983) (lf 15301804132) (lf 2080595983) (lf 2080595983)) (node (lf 1126003273486450842) (lf 891809491229130800) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8523538463) (lf 7305703374689027883040) (lf 8523538463) (lf 8523538463)) (lf 3359031))) (node (node (node (lf 4764917767) (lf 3449251) (lf 4764917767) (lf 4764917767)) (node (lf 11745419399) (lf 8265006128515753967656) (lf 11745419399) (lf 11745419399)) (node (lf 106115557105825) (lf 7674638242969750470664) (lf 106115557105825) (lf 106115557105825)) (lf 140203907735727)) (node (node (lf 1220629) (lf 107213927415852) (lf 1220629) (lf 1220629)) (node (lf 7449468943) (lf 98415821291534) (lf 7449468943) (lf 7449468943)) (node (lf 14027399305) (lf 1071965572361470022) (lf 14027399305) (lf 14027399305)) (lf 8523849851)) (node (node (lf 1270031589472165906) (lf 126455380754476) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 9002839869819446395028) (lf 806232304564568090) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7852433477) (lf 7305703368091958116372) (lf 7852433477) (lf 7852433477)) (lf 3326223)) (node (node (lf 1318945) (lf 9297969744653746339864) (lf 1318945) (lf 1318945)) (node (lf 68723839311917) (lf 891820490371940420) (lf 68723839311917) (lf 68723839311917)) (node (lf 13060754226330580041762) (lf 8781442902787499622436) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3547567)))) (node (node (node (node (lf 286727) (lf 3244369) (lf 286727) (lf 286727)) (node (lf 8265006124671624773784) (lf 8855211860285916020764) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100905906333) (lf 1071933686255829000) (lf 139100905906333) (lf 139100905906333)) (node (lf 13208400242012121219110) (lf 8781587024572645507120) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9740205152083657170948) (lf 11543273516) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11879653541) (lf 9297969755648862617644) (lf 11879653541) (lf 11879653541)) (node (lf 11953868501719538221060) (lf 936826797214531598) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1974449)) (node (node (lf 7822230220957683957892) (lf 98966247473176) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446959) (lf 135802974732358) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027432077) (lf 6493974567954688507918) (lf 14027432077) (lf 14027432077)) (lf 2089087)) (node (node (lf 33537319477269) (lf 138550545711156) (lf 33537319477269) (lf 33537319477269)) (node (lf 9076653869361316282518) (lf 1112496870838009888) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430052505) (lf 6936714446720102334490) (lf 14430052505) (lf 14430052505)) (lf 3277089))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 8412526032412612132894) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575611) (lf 7231790284410349322248) (lf 12953575611) (lf 12953575611)) (lf 15369576617)) (node (node (lf 918820095354028164) (lf 16107724912) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1417261) (lf 1080987063925211232) (lf 1417261) (lf 1417261)) (node (lf 7896134315035445444742) (lf 936833394284298266) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1859763)) (node (node (lf 1253401) (lf 125354795368476) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497320616) (lf 1112485874513608718) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16040714439) (lf 8781442890692871716878) (lf 16040714439) (lf 16040714439)) (lf 16980517057)) (node (node (lf 846764701413228684) (lf 138551887888456) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12416524441) (lf 1112497970618089508) (lf 12416524441) (lf 12416524441)) (node (lf 8389402653) (lf 8781532969282489057306) (lf 8389402653) (lf 8389402653)) (lf 3440943))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 6862999535715749363752) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806208975238779502624) (lf 7305631303900850290696) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 200119438671916)) (node (node (lf 1204243) (lf 878296496611885096) (lf 1204243) (lf 1204243)) (node (lf 96768634421388) (lf 846775145363636232) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027399367) (lf 882802293383659568) (lf 14027399367) (lf 14027399367)) (lf 16443547829)) (node (node (lf 101715631349909) (lf 131952670539816) (lf 101715631349909) (lf 101715631349909)) (node (lf 33538661720085) (lf 1112485874916261908) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 6051252713483388846100) (lf 1728595) (lf 1728595)) (lf 3383707)) (node (node (lf 88521357615247) (lf 6346382606463792283672) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026781) (lf 936845487502917680) (lf 35738222026781) (lf 35738222026781)) (node (lf 1576329145255313438) (lf 7305757417884556427296) (lf 1576329145255313438) (lf 1576329145255313438)) (lf 3359035))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 8855337967672552390696) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953526449) (lf 7674692286165279014920) (lf 12953526449) (lf 12953526449)) (lf 8855513644349823500462)) (node (node (lf 46732801155093) (lf 1080959577409585198) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403519221927) (lf 135800021942298) (lf 131403519221927) (lf 131403519221927)) (node (lf 22146564162) (lf 6051198666989325418510) (lf 22146564162) (lf 22146564162)) (lf 16980599019)) (node (node (lf 87421711769747) (lf 139649520484396) (lf 87421711769747) (lf 87421711769747)) (node (lf 516135) (lf 806241100657721370) (lf 516135) (lf 516135)) (node (lf 14295916693) (lf 7305757411287486660628) (lf 14295916693) (lf 14295916693)) (lf 3227925)) (node (node (lf 35736342732825) (lf 711654511084814364) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570810909) (lf 1071964475467087940) (lf 68723570810909) (lf 68723570810909)) (node (lf 15772442787) (lf 8781496945983028166692) (lf 15772442787) (lf 15772442787)) (lf 3260741)))) (node (node (node (node (lf 548899) (lf 3391829) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 7084360458003596869660) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401632412) (lf 6051171642093026263048) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16040911047) (lf 7674737350748855124028) (lf 16040911047) (lf 16040911047))) (node (node (lf 900803497552822404) (lf 13087703092) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101716705222793) (lf 8855337969871575646252) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670172896167502018) (lf 738671712144752660) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 111830139851395718072385586)) (node (node (lf 5838675991) (lf 131951596797976) (lf 5838675991) (lf 5838675991)) (node (lf 62126769446953) (lf 135803645821008) (lf 62126769446953) (lf 62126769446953)) (node (lf 663631) (lf 7674566188674247294990) (lf 663631) (lf 663631)) (lf 17114816751)) (node (node (lf 88521223397525) (lf 12483231802) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120639541) (lf 1112497970349654048) (lf 8120639541) (lf 8120639541)) (node (lf 15101141145) (lf 8781388854094412939290) (lf 15101141145) (lf 15101141145)) (lf 3227941))) (node (node (node (lf 1089541) (lf 3457381) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044227608610) (lf 6420241649148895789096) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325103) (lf 5903651732698609958920) (lf 12819325103) (lf 12819325103)) (lf 1080990369708572840)) (node (node (lf 1171471) (lf 17047249022) (lf 1171471) (lf 1171471)) (node (lf 4094009381) (lf 98415687041032) (lf 4094009381) (lf 4094009381)) (node (lf 1646665) (lf 846764700271607840) (lf 1646665) (lf 1646665)) (lf 8389599349)) (node (node (lf 31338296188937) (lf 92369580261406) (lf 31338296188937) (lf 31338296188937)) (node (lf 1080969475564863656) (lf 1112496869630050318) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 62128917192777) (lf 8781496933888400261134) (lf 62128917192777) (lf 62128917192777)) (lf 139654890127552)) (node (node (lf 18144022454287) (lf 138552693194836) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228341787) (lf 1112503468176310308) (lf 4228341787) (lf 4228341787)) (node (lf 191323345518620) (lf 6493992592248802672672) (lf 191323345518620) (lf 191323345518620)) (lf 3244337))) (node (node (node (lf 13221798021) (lf 3359091) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113757855876) (lf 9297969753449839362088) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691421857) (lf 6936714436824497684488) (lf 106115691421857) (lf 106115691421857)) (lf 69826572574823)) (node (node (lf 5570256915) (lf 864783491928686632) (lf 5570256915) (lf 5570256915)) (node (lf 1433647) (lf 891787497708085256) (lf 1433647) (lf 1433647)) (node (lf 13490512009) (lf 882808890453426236) (lf 13490512009) (lf 13490512009)) (lf 974951)) (node (node (lf 12416393365) (lf 98967589650476) (lf 12416393365) (lf 12416393365)) (node (lf 103916265447589) (lf 891811142442729492) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698586323) (lf 7305631310497920057364) (lf 14698586323) (lf 14698586323)) (lf 3260681)) (node (node (lf 87421577519247) (lf 9297861658262689251352) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860085) (lf 882808893070671932) (lf 68723570860085) (lf 68723570860085)) (node (lf 794657) (lf 7674728328156437577760) (lf 794657) (lf 794657)) (lf 3244349))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 31339370061833) (lf 9372080988917983051816) (lf 31339370061833) (lf 31339370061833)) (node (lf 1597507) (lf 8781532959386884407304) (lf 1597507) (lf 1597507)) (lf 1974385)) (node (node (lf 83418980840616371454885892) (lf 1144021520219095098) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 131403384938639) (lf 98417297686564) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925325) (lf 7305577264003856629774) (lf 1925325) (lf 1925325)) (lf 17114816731)) (node (node (lf 6862900449933387776138) (lf 109962840309806) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515687) (lf 891811142845382682) (lf 1515687) (lf 1515687)) (node (lf 1098995421161226388) (lf 7674728321559367811092) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3375385)) (node (node (lf 10625756950164884652056) (lf 7084306414808068325404) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557187741) (lf 1071971072536854608) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564549) (lf 7674737337554715590692) (lf 7852564549) (lf 7852564549)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 8265042150715703230492) (lf 11208532131) (lf 11208532131)) (node (lf 4362592303) (lf 7305550239107557474312) (lf 4362592303) (lf 4362592303)) (node (lf 9076870067985174806694) (lf 8781541999571487998020) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 900812294652502148) (lf 14228676692) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 6789194545579406164104) (lf 8855274923874838855732) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670172895966150788) (lf 891794099475628052) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2007219)) (node (node (lf 10671562903) (lf 92369446043676) (lf 10671562903) (lf 10671562903)) (node (lf 11216124835161333678124) (lf 135805659086958) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7449731143) (lf 7231862345302922264590) (lf 7449731143) (lf 7449731143)) (lf 1148555360443678910)) (node (node (lf 103914386186389) (lf 131954281152576) (lf 103914386186389) (lf 103914386186389)) (node (lf 3825541145) (lf 1071955128343183392) (lf 3825541145) (lf 3825541145)) (node (lf 117661972889752) (lf 7674638252865355120666) (lf 117661972889752) (lf 117661972889752)) (lf 3375401))) (node (node (node (lf 2483200005) (lf 3178861) (lf 2483200005) (lf 2483200005)) (node (lf 95119098552483) (lf 774711502937882664) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325167) (lf 7231817306008113594376) (lf 17114325167) (lf 17114325167)) (lf 16040943843)) (node (node (lf 1216014783430647814) (lf 783712101566103580) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3288703013) (lf 806225706286743560) (lf 3288703013) (lf 3288703013)) (node (lf 44535120437257) (lf 1071944681640542240) (lf 44535120437257) (lf 44535120437257)) (lf 8389566565)) (node (node (lf 10330428900450345598984) (lf 94569274638376) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 417827) (lf 1112503466699915278) (lf 417827) (lf 417827)) (node (lf 1513271053890756686) (lf 7674737325460087685134) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 3162371)) (node (node (lf 34636831121423) (lf 131956428636256) (lf 34636831121423) (lf 34636831121423)) (node (lf 138001394393243) (lf 882803945067020336) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510272543) (lf 7674584212968361459744) (lf 6510272543) (lf 6510272543)) (lf 3391797))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 11745435815) (lf 9297996775047603634216) (lf 11745435815) (lf 11745435815)) (node (lf 12953575585) (lf 8781388844198808289288) (lf 12953575585) (lf 12953575585)) (lf 13503584177088541540430)) (node (node (lf 14161191059) (lf 878304193461829676) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 936847137911209992) (lf 7449485359) (lf 7449485359)) (node (lf 1646789) (lf 891820487754694724) (lf 1646789) (lf 1646789)) (lf 206716307161204)) (node (node (lf 12416393353) (lf 116559775957036) (lf 12416393353) (lf 12416393353)) (node (lf 134702859460757) (lf 936830094340128788) (lf 134702859460757) (lf 134702859460757)) (node (lf 8043744303020015894674) (lf 7231862348601457147924) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211535)) (node (node (lf 855771900802187414) (lf 6862963498122637312024) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738221977645) (lf 936852088599216188) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101206689) (lf 8781587015776552484896) (lf 15101206689) (lf 15101206689)) (lf 3350935))) (node (node (node (lf 22541666164743) (lf 13087473688) (lf 22541666164743) (lf 22541666164743)) (node (lf 97318121824421) (lf 7822203208151649861676) (lf 97318121824421) (lf 97318121824421)) (node (lf 811075) (lf 666610819571810318) (lf 811075) (lf 811075)) (lf 7583965233)) (node (node (lf 99516339658901) (lf 1080989267981631588) (lf 99516339658901) (lf 99516339658901)) (node (lf 1071953480082833550) (lf 98418102992944) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1925327) (lf 6051225688587089690638) (lf 1925327) (lf 1925327)) (lf 9372081034554964132026)) (node (node (lf 8043618172539877081226) (lf 102266661453876) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1466535) (lf 1071955127940530202) (lf 1466535) (lf 1466535)) (node (lf 14430134471) (lf 8781587009179482718228) (lf 14430134471) (lf 14430134471)) (lf 3162395)) (node (node (lf 10625756967207516209176) (lf 6420241642551826022428) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100906021037) (lf 693631317556019208) (lf 139100906021037) (lf 139100906021037)) (node (lf 15369789605) (lf 7305757426680649449520) (lf 15369789605) (lf 15369789605)) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 286725) (lf 286725)) (node (lf 106113677893785) (lf 7895981168451274506268) (lf 106113677893785) (lf 106113677893785)) (node (lf 103915996946589) (lf 882782501905924104) (lf 103915996946589) (lf 103915996946589)) (node (lf 1892455) (lf 8781532981377116962864) (lf 1892455) (lf 1892455))) (node (node (lf 9740205152082650513412) (lf 13087522846) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11342766217) (lf 8264952087519248678956) (lf 11342766217) (lf 11342766217)) (node (lf 1613893) (lf 846754804666957838) (lf 1613893) (lf 1613893)) (lf 16175194289)) (node (node (lf 7822122132367603810436) (lf 92369177608216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 26941189365801) (lf 107764153155652) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925259) (lf 7674539167076483022862) (lf 1925259) (lf 1925259)) (lf 16980598973)) (node (node (lf 33537051025429) (lf 125356405981236) (lf 33537051025429) (lf 33537051025429)) (node (lf 1368215) (lf 846775146974248992) (lf 1368215) (lf 1368215)) (node (lf 14430150857) (lf 7305631313796454940698) (lf 14430150857) (lf 14430150857)) (lf 3326235))) (node (node (node (lf 1335431) (lf 3277151) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 8486285987109820284958) (lf 55528088969251) (lf 55528088969251)) (node (lf 8523341883) (lf 6051198663690790535176) (lf 8523341883) (lf 8523341883)) (lf 15503794345)) (node (node (lf 112711552835717) (lf 15302418532) (lf 112711552835717) (lf 112711552835717)) (node (lf 163831125229612) (lf 9298239976024551850036) (lf 163831125229612) (lf 163831125229612)) (node (lf 98531217785703672605851654) (lf 846761401736724506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2056403)) (node (node (lf 10671546503) (lf 105563585773596) (lf 10671546503) (lf 10671546503)) (node (lf 106114751783081) (lf 1112477078420455438) (lf 106114751783081) (lf 106114751783081)) (node (lf 14027448519) (lf 7231916388498450808846) (lf 14027448519) (lf 14027448519)) (lf 17114734785)) (node (node (lf 103914386137229) (lf 126457259802696) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416622745) (lf 882803944261713956) (lf 12416622745) (lf 12416622745)) (node (lf 137453652033690) (lf 8781496940485470027802) (lf 137453652033690) (lf 137453652033690)) (lf 3260715))) (node (node (node (lf 11074084997) (lf 3342701) (lf 11074084997) (lf 11074084997)) (node (lf 125906229469349) (lf 7084333443002902364200) (lf 125906229469349) (lf 125906229469349)) (node (lf 35737953509409) (lf 6493974564656153624584) (lf 35737953509409) (lf 35737953509409)) (lf 8389533741)) (node (node (lf 927837190347636870) (lf 107212853674012) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 103915728511117) (lf 1112479277041090568) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512069) (lf 936838891842437156) (lf 13490512069) (lf 13490512069)) (lf 16980549845)) (node (node (lf 10805780631) (lf 109962437656616) (lf 10805780631) (lf 10805780631)) (node (lf 1466515) (lf 1112477078823108628) (lf 1466515) (lf 1466515)) (node (lf 1080987069898670284) (lf 7305604288900155785236) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3326211)) (node (node (lf 2080563215) (lf 16107110512) (lf 2080563215) (lf 2080563215)) (node (lf 1548349) (lf 1112497971423395888) (lf 1548349) (lf 1548349)) (node (lf 8523472927) (lf 7674638256163890004000) (lf 8523472927) (lf 8523472927)) (lf 3408183))) (node (node (node (lf 9597689991) (lf 3473785) (lf 9597689991) (lf 9597689991)) (node (lf 15503581351) (lf 864783495485456424) (lf 15503581351) (lf 15503581351)) (node (lf 12953559217) (lf 8781442887394336833544) (lf 12953559217) (lf 12953559217)) (lf 140203773452463)) (node (node (lf 46730922074131) (lf 1135001672419401772) (lf 46730922074131) (lf 46730922074131)) (node (lf 61026049777679) (lf 78074721787918) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399305) (lf 1071971069919608912) (lf 14027399305) (lf 14027399305)) (lf 8389615675)) (node (node (lf 1270046982769180699) (lf 131952938975276) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 9002857884217955877012) (lf 720660610760835098) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704818709) (lf 7674638249566820237332) (lf 5704818709) (lf 5704818709)) (lf 3391763)) (node (node (lf 35736342749209) (lf 8855446045267516456984) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311901) (lf 1112497972765573188) (lf 68723839311901) (lf 68723839311901)) (node (lf 15504023779) (lf 7231970443788607258660) (lf 15504023779) (lf 15504023779)) (lf 3178821)))) (node (node (node (node (lf 548871) (lf 3260753) (lf 548871) (lf 548871)) (node (lf 1008911880453079196) (lf 774704905868115996) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7084401006900703232156) (lf 5460875831733246869512) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13208400238163494748198) (lf 7305793462074738245692) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 92919001325703) (lf 13087637548) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168319113) (lf 7084387488397454164012) (lf 101716168319113) (lf 101716168319113)) (node (lf 11953940559313576148996) (lf 1071934786035892238) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16174948529)) (node (node (lf 7822230220957885309060) (lf 102264782405656) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737416605737) (lf 114358605185075) (lf 35737416605737) (lf 35737416605737)) (node (lf 13758931085) (lf 6936696425724523053070) (lf 13758931085) (lf 13758931085)) (lf 8523833455)) (node (node (lf 2214830101) (lf 105565599039546) (lf 2214830101) (lf 2214830101)) (node (lf 1515577) (lf 891800691847618592) (lf 1515577) (lf 1515577)) (node (lf 15101239497) (lf 7231862351899992031258) (lf 15101239497) (lf 15101239497)) (lf 3326241))) (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 8412553054010376405022) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575599) (lf 7305577260705321746440) (lf 12953575599) (lf 12953575599)) (lf 16174882985)) (node (node (lf 918828891447050372) (lf 1597560) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288703013) (lf 98417029079072) (lf 3288703013) (lf 3288703013)) (node (lf 8486430125394151096454) (lf 1071941383105658906) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1728691)) (node (node (lf 18143619768341) (lf 131951865233436) (lf 18143619768341) (lf 18143619768341)) (node (lf 1080961229026328744) (lf 846775145766289422) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 13893165199) (lf 7231970431693979353102) (lf 13893165199) (lf 13893165199)) (lf 16980385985)) (node (node (lf 846763051944411276) (lf 139651399532616) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864792845361676440) (lf 936838887815667748) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8389304349) (lf 7674737332057157451802) (lf 8389304349) (lf 8389304349)) (lf 3457327))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 7084360464600666636328) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208975238511067168) (lf 7674566185375712411656) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 200119438573612)) (node (node (lf 1543675923) (lf 783718698635870248) (lf 1543675923) (lf 1543675923)) (node (lf 103365905588364) (lf 1112492471180820488) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912455614601) (lf 891809492638416944) (lf 114912455614601) (lf 114912455614601)) (lf 16443416757)) (node (node (lf 10805780629) (lf 11275272232) (lf 10805780629) (lf 10805780629)) (node (lf 93091568025198314593337380) (lf 846775146168942612) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 6493974571253223391252) (lf 5839167571) (lf 5839167571)) (lf 3178761)) (node (node (lf 105014166282395) (lf 7379400274593406222360) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311931) (lf 1112503468981616688) (lf 68723839311931) (lf 68723839311931)) (node (lf 1576329144584224798) (lf 7674692299359418548256) (lf 1576329144584224798) (lf 1576329144584224798)) (lf 3440955))) (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (node (lf 26940786663433) (lf 1008898683561574440) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953526433) (lf 8781496930589865377800) (lf 12953526433) (lf 12953526433)) (lf 9372026984762365821102)) (node (node (lf 83417800140907063963435012) (lf 1026927929504596020) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015240155279) (lf 98417029251104) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695949) (lf 6493920524759159963662) (lf 1695949) (lf 1695949)) (lf 16980599003)) (node (node (lf 102815008792731) (lf 98967723868206) (lf 102815008792731) (lf 102815008792731)) (node (lf 93696104730989123072213014) (lf 1112485875318915098) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16443416773) (lf 7674692292762348781588) (lf 16443416773) (lf 16443416773)) (lf 3277077)) (node (node (lf 53330676293661) (lf 6346436651858344083484) (lf 53330676293661) (lf 53330676293661)) (node (lf 95509714830349899919622172) (lf 1112519962998456388) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8634112179769926238370) (lf 7305793448880598712356) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293509)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 303139) (lf 8264952078723155656732) (lf 303139) (lf 303139)) (node (lf 9298010295745849426076) (lf 6493893499862860808200) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16040911015) (lf 8781541995173441486908) (lf 16040911015) (lf 16040911015))) (node (node (lf 900812293645844612) (lf 13087752250) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12416589993) (lf 1080958476622889004) (lf 12416589993) (lf 12416589993)) (node (lf 7822338331541218279556) (lf 792714907673296916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2023669)) (node (node (lf 5838659603) (lf 10201530392) (lf 5838659603) (lf 5838659603)) (node (lf 11215908654132681343016) (lf 130851279847475) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7449747535) (lf 8781370833098833657870) (lf 7449747535) (lf 7449747535)) (lf 17114816703)) (node (node (lf 88521223397517) (lf 138550948364346) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543145) (lf 936836688792412192) (lf 4362543145) (lf 4362543145)) (node (lf 123159665344712) (lf 6936768489915630878746) (lf 123159665344712) (lf 123159665344712)) (lf 3260709))) (node (node (node (lf 1409359877) (lf 3359079) (lf 1409359877) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 6641602578033813061672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325087) (lf 6051225685288554807304) (lf 12819325087) (lf 12819325087)) (lf 126459139653800)) (node (node (lf 25840603750407) (lf 702645109250031640) (lf 25840603750407) (lf 25840603750407)) (node (lf 368677) (lf 76974941724680) (lf 368677) (lf 368677)) (node (lf 44535120453701) (lf 882793497290637344) (lf 44535120453701) (lf 44535120453701)) (lf 8121131109)) (node (node (lf 10330320810210796666888) (lf 94568603549726) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1466419) (lf 891811142040076302) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078771784) (lf 7305793436785970806798) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 139654889996480)) (node (node (lf 2214846491) (lf 123159664394326) (lf 2214846491) (lf 2214846491)) (node (lf 8254873627) (lf 1071955128611618852) (lf 8254873627) (lf 8254873627)) (node (lf 191323345420316) (lf 6936714450018637217824) (lf 191323345420316) (lf 191323345420316)) (lf 3309873))) (node (node (node (lf 1105927) (lf 3391859) (lf 1105927) (lf 1105927)) (node (lf 3154452519) (lf 7084387486198430908456) (lf 3154452519) (lf 3154452519)) (node (lf 12953575613) (lf 7231862342004387381256) (lf 12953575613) (lf 12953575613)) (lf 62129856897071)) (node (node (lf 82814444134824463330082835) (lf 1080956277062393896) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288719399) (lf 891811141637423112) (lf 3288719399) (lf 3288719399)) (node (lf 14027399365) (lf 891816089708183612) (lf 14027399365) (lf 14027399365)) (lf 2089207)) (node (node (lf 101715631349897) (lf 102266124582956) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916265447573) (lf 1112497969544347668) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 7674566191972782178324) (lf 14295916691) (lf 14295916691)) (lf 3293449)) (node (node (lf 105014032031887) (lf 6346436649659320827928) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064438813) (lf 891816092325429308) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510223393) (lf 8781532972581023940640) (lf 6510223393) (lf 6510223393)) (lf 3277117))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 10920724719606218145828) (lf 6641611587432091074604) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 565315) (lf 7674737322161552801800) (lf 565315) (lf 565315)) (lf 7584211025)) (node (node (lf 83418980840616371656237060) (lf 1026930679290298440) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131404458745999) (lf 90169349693476) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679499) (lf 7674512145478718750734) (lf 1679499) (lf 1679499)) (lf 17114816699)) (node (node (lf 8043492070650799079562) (lf 123156980039726) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1515671) (lf 936847139119169562) (lf 1515671) (lf 1515671)) (node (lf 1761367) (lf 8781532965983954173972) (lf 1761367) (lf 1761367)) (lf 3408153)) (node (node (lf 87046201075363972919820312) (lf 8264898035527627112476) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 103916399665325) (lf 1112519963803762768) (lf 103916399665325) (lf 103916399665325)) (node (lf 6778560549) (lf 8781541981979301953572) (lf 6778560549) (lf 6778560549)) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3293533) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 9298113862040845713436) (lf 15235063971) (lf 15235063971)) (node (lf 4362592287) (lf 7674485120582419595272) (lf 4362592287) (lf 4362592287)) (node (lf 16175128805) (lf 8781587035567761784900) (lf 16175128805) (lf 16175128805))) (node (node (lf 1155211) (lf 14362894422) (lf 1155211) (lf 1155211)) (node (lf 3959808045) (lf 9297996781644673400884) (lf 3959808045) (lf 3959808045)) (node (lf 1630279) (lf 936830095749414932) (lf 1630279) (lf 1630279)) (lf 2056439)) (node (node (lf 10268893319) (lf 94568469331996) (lf 10268893319) (lf 10268893319)) (node (lf 11216124835161333661736) (lf 806225706689396750) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5302181903) (lf 7305649321597894688782) (lf 5302181903) (lf 5302181903)) (lf 17114833137)) (node (node (lf 103914386186381) (lf 138551351017536) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120639529) (lf 806241101328810020) (lf 8120639529) (lf 8120639529)) (node (lf 123159665246360) (lf 8781442897289941483546) (lf 123159665246360) (lf 123159665246360)) (lf 3457321))) (node (node (node (lf 4630683653) (lf 3195245) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499043) (lf 9297933724652820332584) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325151) (lf 7305604282303086018568) (lf 17114325151) (lf 17114325151)) (lf 16846282987)) (node (node (lf 1216014783430770703) (lf 810733699330375708) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4094042157) (lf 806229004821676040) (lf 4094042157) (lf 4094042157)) (node (lf 1477224663142154308) (lf 792723703766319140) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 8389566549)) (node (node (lf 10330428900450345582600) (lf 95668786282536) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 417811) (lf 1071955127135223822) (lf 417811) (lf 417811)) (node (lf 1513271053890756680) (lf 8781541969884674048014) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 3195139)) (node (node (lf 2214846479) (lf 15033368672) (lf 2214846479) (lf 2214846479)) (node (lf 855787295844221082) (lf 1112496871911751728) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8523620431) (lf 8781388857392947822624) (lf 8523620431) (lf 8523620431)) (lf 3424565))) (node (node (node (lf 4764803079) (lf 3375481) (lf 4764803079) (lf 4764803079)) (node (lf 15503532199) (lf 9371783751342576058408) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171377) (lf 6936768480020026228744) (lf 106115557171377) (lf 106115557171377)) (lf 13503521126143398363182)) (node (node (lf 10403111059) (lf 1026927928967725100) (lf 10403111059) (lf 10403111059)) (node (lf 61026184060943) (lf 1112503466297262088) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490495625) (lf 936856484028481604) (lf 13490495625) (lf 13490495625)) (lf 1693419988264583224)) (node (node (lf 6789122479188201341064) (lf 117659287601196) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 6936804533563976614036) (lf 1112503467102568468) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 7674584206371291693076) (lf 1744981) (lf 1744981)) (lf 3244303)) (node (node (lf 855771900802187406) (lf 7084324427007554584600) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 35738221977629) (lf 936852084572684348) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843361) (lf 7231916400593078714404) (lf 1843361) (lf 1843361)) (lf 3375425))) (node (node (node (lf 40134925950983) (lf 10469531676) (lf 40134925950983) (lf 40134925950983)) (node (lf 92919941079177) (lf 8412499018511429255212) (lf 92919941079177) (lf 92919941079177)) (node (lf 1614019) (lf 693632417336082446) (lf 1614019) (lf 1614019)) (lf 1974511)) (node (node (lf 117108525703317) (lf 125357412778084) (lf 117108525703317) (lf 117108525703317)) (node (lf 1071961176731410574) (lf 96766419460144) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1695883) (lf 6493947546356924235790) (lf 1695883) (lf 1695883)) (lf 2072701)) (node (node (lf 1286173) (lf 105565196386356) (lf 1286173) (lf 1286173)) (node (lf 1466519) (lf 1112519960179884058) (lf 1466519) (lf 1466519)) (node (lf 14430134423) (lf 6051252716781923729434) (lf 14430134423) (lf 14430134423)) (lf 3195163)) (node (node (lf 88521357631641) (lf 6641602571436743295004) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100906021021) (lf 720652915320291336) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443547845) (lf 7674692308155511570480) (lf 16443547845) (lf 16443547845)) (lf 3195211))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 548869) (lf 548869)) (node (lf 864779649745649816) (lf 8412490002516081475612) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100905971885) (lf 891789701160681480) (lf 139100905971885) (lf 139100905971885)) (node (lf 61029808365639) (lf 7674737344151785357360) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 79791760605869319544422404) (lf 11274838056) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716705222821) (lf 8412526040109193527340) (lf 101716705222821) (lf 101716705222821)) (node (lf 55531042054213) (lf 882783601685987342) (lf 55531042054213) (lf 55531042054213)) (lf 132507191877809)) (node (node (lf 7822230220957885309074) (lf 94568200896536) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737416622121) (lf 135802840514628) (lf 35737416622121) (lf 35737416622121)) (node (lf 8634058124478226382986) (lf 8781343811501069385742) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16980549821)) (node (node (lf 1946378261) (lf 131953475846196) (lf 1946378261) (lf 1946378261)) (node (lf 2023591) (lf 1112492472791433248) (lf 2023591) (lf 2023591)) (node (lf 14430150809) (lf 7674566195271317061658) (lf 14430150809) (lf 14430150809)) (lf 3178785))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 8855220868584682405918) (lf 29140078338083) (lf 29140078338083)) (node (lf 4228243487) (lf 6493920521460625080328) (lf 4228243487) (lf 4228243487)) (lf 16175112393)) (node (node (lf 112711552966797) (lf 15436636262) (lf 112711552966797) (lf 112711552966797)) (node (lf 163831125213218) (lf 9298023806540972556346) (lf 163831125213218) (lf 163831125213218)) (node (lf 98531217821735768159698950) (lf 882790198755754010) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2056371)) (node (node (lf 14429708439) (lf 109961632350236) (lf 14429708439) (lf 14429708439)) (node (lf 106114751766697) (lf 806234502782550030) (lf 106114751766697) (lf 106114751766697)) (node (lf 16040730831) (lf 7305703364793423233038) (lf 16040730831) (lf 16040730831)) (lf 17114603713)) (node (node (lf 720662262378037388) (lf 131954818023496) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953526441) (lf 1112496871106445348) (lf 12953526441) (lf 12953526441)) (node (lf 8389402709) (lf 7305793443383040573466) (lf 8389402709) (lf 8389402709)) (lf 3309867))) (node (node (node (lf 13221568645) (lf 3162479) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 8264925063722461151272) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568176) (lf 6936696422425988169736) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 8389435437)) (node (node (lf 927837191354310794) (lf 1134992876326379548) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 103915460010125) (lf 806241099449761800) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514274869385) (lf 1071946880663797796) (lf 110514274869385) (lf 110514274869385)) (lf 16980549813)) (node (node (lf 10268893321) (lf 123156577386536) (lf 10268893321) (lf 10268893321)) (node (lf 1482805) (lf 806234503185203220) (lf 1482805) (lf 1482805)) (node (lf 1080987069898670280) (lf 7674539170375017906196) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3514795)) (node (node (lf 4228112399) (lf 138554572243056) (lf 4228112399) (lf 4228112399)) (node (lf 35738222026805) (lf 936845484885434416) (lf 35738222026805) (lf 35738222026805)) (node (lf 1576329145255379022) (lf 8781442900588476366880) (lf 1576329145255379022) (lf 1576329145255379022)) (lf 3424567))) (node (node (node (lf 10134560903) (lf 3506553) (lf 10134560903) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 9298023796645367906344) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559201) (lf 7231970428395444469768) (lf 12953559201) (lf 12953559201)) (lf 9372026984762366017742)) (node (node (lf 46732801122323) (lf 1135014320024813612) (lf 46732801122323) (lf 46732801122323)) (node (lf 91277957943850287122137102) (lf 98416223944724) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1646729) (lf 5682263785514463297550) (lf 1646729) (lf 1646729)) (lf 8523833403)) (node (node (lf 1270046982634954770) (lf 11543707692) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 516153) (lf 1112477079225761818) (lf 516153) (lf 516153)) (node (lf 12544308434414017740820) (lf 8781442893991406600212) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178773)) (node (node (lf 53328528793625) (lf 6346391615862070296604) (lf 53328528793625) (lf 53328528793625)) (node (lf 33538661785629) (lf 936856486645727300) (lf 33538661785629) (lf 33538661785629)) (node (lf 15369789603) (lf 7305757420083579682852) (lf 15369789603) (lf 15369789603)) (lf 3195205)))) (node (node (node (node (lf 286739) (lf 3293521) (lf 286739) (lf 286739)) (node (lf 1008911880453079192) (lf 9297933718055750565916) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9298023808194401697964) (lf 5682236760618164142088) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16040911075) (lf 7674728343549600366652) (lf 16040911075) (lf 16040911075))) (node (node (lf 92919001325701) (lf 11677491246) (lf 92919001325701) (lf 92919001325701)) (node (lf 12416524453) (lf 9297996777246626889772) (lf 12416524453) (lf 12416524453)) (node (lf 11953940565910645915652) (lf 693635715870965780) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16174948529)) (node (node (lf 1677910035) (lf 105563317338136) (lf 1677910035) (lf 1677910035)) (node (lf 62125695672361) (lf 114361222922320) (lf 62125695672361) (lf 62125695672361)) (node (lf 1695823) (lf 7231844330904412749838) (lf 1695823) (lf 1695823)) (lf 8523735103)) (node (node (lf 4093911069) (lf 123157785346106) (lf 4093911069) (lf 4093911069)) (node (lf 4362543157) (lf 891811143248035872) (lf 4362543157) (lf 4362543157)) (node (lf 15101239449) (lf 7305649328194964455450) (lf 15101239449) (lf 15101239449)) (lf 3178789))) (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 8412670147600688250910) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575583) (lf 7674512142180183867400) (lf 12953575583) (lf 12953575583)) (lf 131956832239816)) (node (node (lf 918828892453707914) (lf 16912449603) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4094042157) (lf 98418102820912) (lf 4094042157) (lf 4094042157)) (node (lf 8486466154191170060422) (lf 738678309214519328) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9224480056518695862450)) (node (node (lf 18143619768329) (lf 10469965852) (lf 18143619768329) (lf 18143619768329)) (node (lf 1080969475564880044) (lf 1112492471583473678) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16040714383) (lf 7305757407988951777294) (lf 16040714383) (lf 16040714383)) (lf 16175079617)) (node (node (lf 846764701413179532) (lf 123159530176596) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1531963) (lf 936847139790258212) (lf 1531963) (lf 1531963)) (node (lf 191323345518676) (lf 8781541976481743814682) (lf 191323345518676) (lf 191323345518676)) (lf 3178801))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 8264952085320225423400) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806208974138999439392) (lf 8781370829800298774536) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 1639378441600794668)) (node (node (lf 1812111379) (lf 810740296400142376) (lf 1812111379) (lf 1812111379)) (node (lf 103365704188044) (lf 882803942382665736) (lf 103365704188044) (lf 103365704188044)) (node (lf 1646791) (lf 936845488912203824) (lf 1646791) (lf 1646791)) (lf 991351)) (node (node (lf 101715094446217) (lf 138549740404776) (lf 101715094446217) (lf 101715094446217)) (node (lf 93091568025198314593337364) (lf 1112492471986126868) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933395) (lf 6936696429023057936404) (lf 5704933395) (lf 5704933395)) (lf 3211529)) (node (node (lf 88521357582479) (lf 8855139800492854706200) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504365) (lf 1071955129416925232) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 8781496943784004911136) (lf 1843297) (lf 1843297)) (lf 3522875))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 26940786647049) (lf 9298167911833444024360) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953460897) (lf 7305793433487435923464) (lf 12953460897) (lf 12953460897)) (lf 9372026984762097385646)) (node (node (lf 83418980732527781374738436) (lf 1080971125033140276) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131404458762415) (lf 135800424595488) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679555) (lf 6936642382528994508814) (lf 1679555) (lf 1679555)) (lf 16980598971)) (node (node (lf 120407194837147) (lf 102266258800686) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515699) (lf 846775146571595802) (lf 1515699) (lf 1515699)) (node (lf 14295802005) (lf 8781496937186935144468) (lf 14295802005) (lf 14295802005)) (lf 3326229)) (node (node (lf 53330676293657) (lf 6641584557038233780252) (lf 53330676293657) (lf 53330676293657)) (node (lf 95509714830349899516968988) (lf 936857586157355078) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1876069) (lf 7674728330355460833316) (lf 1876069) (lf 1876069)) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3195229) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 9297969746852769595420) (lf 319523) (lf 319523)) (node (lf 9298023808193998979228) (lf 6936615357632695353352) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15503777959) (lf 8781587031169715273788) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454317793297612932) (lf 13087801408) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879653513) (lf 7084387492795500675124) (lf 11879653513) (lf 11879653513)) (node (lf 8412634141899923931268) (lf 846758103201841172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2056437)) (node (node (lf 84023517438318590189256710) (lf 138548666662936) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91882494649641645491191848) (lf 130853897338990) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5436465167) (lf 6493992582353198022670) (lf 5436465167) (lf 5436465167)) (lf 17114718399)) (node (node (lf 103914654638235) (lf 123158187999296) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362543129) (lf 936847139521822752) (lf 4362543129) (lf 4362543129)) (node (lf 1008923978503880856) (lf 7231916395095520575514) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3309861))) (node (node (node (lf 2483101701) (lf 3408231) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 7084324435803647606824) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325179) (lf 6493947543058389352456) (lf 17114325179) (lf 17114325179)) (lf 131956832010408)) (node (node (lf 1215997190170861574) (lf 878287699444989976) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 499757) (lf 135799082385416) (lf 499757) (lf 499757)) (node (lf 40136939708425) (lf 891800696545394720) (lf 40136939708425) (lf 40136939708425)) (lf 8121131093)) (node (node (lf 10330428900450345598996) (lf 95668115193886) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 434227) (lf 1112497969141694478) (lf 434227) (lf 434227)) (node (lf 1513262256791076936) (lf 7674728318260832927758) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 139654084690112)) (node (node (lf 18144022421519) (lf 125359358771296) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550665754) (lf 846775148047990832) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1567320846488993820) (lf 7231862355198526914592) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 3326257))) (node (node (node (lf 1006706695) (lf 3424627) (lf 1006706695) (lf 1006706695)) (node (lf 6912548903) (lf 8264979106917989695528) (lf 6912548903) (lf 6912548903)) (node (lf 106115691323553) (lf 7305649318299359805448) (lf 106115691323553) (lf 106115691323553)) (lf 69826572574767)) (node (node (lf 10134659219) (lf 92367030345768) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 891787500996575240) (lf 4228259887) (lf 4228259887)) (node (lf 14027399365) (lf 936852085981970492) (lf 14027399365) (lf 14027399365)) (lf 2023655)) (node (node (lf 10805780617) (lf 105564659515436) (lf 10805780617) (lf 10805780617)) (node (lf 101716973625493) (lf 936830091722645524) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698602707) (lf 8781370836397368541204) (lf 14698602707) (lf 14698602707)) (lf 3326217)) (node (node (lf 7010483411371519295630) (lf 8412471985918548705304) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570860077) (lf 1112497972228702268) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510223393) (lf 7674737335355692335136) (lf 6510223393) (lf 6510223393)) (lf 3309885))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10920724715757726105608) (lf 6862972516317008347180) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 581699) (lf 8781541966586139164680) (lf 581699) (lf 581699)) (lf 7584210993)) (node (node (lf 117108257235091) (lf 1080973874818842696) (lf 117108257235091) (lf 117108257235091)) (node (lf 855780697969049742) (lf 135800693030948) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695939) (lf 8781316789903305113614) (lf 1695939) (lf 1695939)) (lf 16846250171)) (node (node (lf 8043618172539944263818) (lf 131953073193006) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2023609) (lf 936833392875012122) (lf 2023609) (lf 2023609)) (node (lf 5839151175) (lf 7674737328758622568468) (lf 5839151175) (lf 5839151175)) (lf 3490073)) (node (node (lf 10625756967207516225564) (lf 756690507358601244) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 103916399665309) (lf 639588122027474952) (lf 103916399665309) (lf 103916399665309)) (node (lf 13134604253569890156580) (lf 8781587017975575740452) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3457353)))) (node (node (node (node (lf 1597573) (lf 3342685) (lf 1597573) (lf 1597573)) (node (lf 1017911383462019235) (lf 1080949680529866780) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523358271) (lf 8781289765007005958152) (lf 8523358271) (lf 8523358271)) (node (lf 15504023753) (lf 8781587036667273412678) (lf 15504023753) (lf 15504023753))) (node (node (lf 1171595) (lf 15033524320) (lf 1171595) (lf 1171595)) (node (lf 3959808035) (lf 9298023803242437673012) (lf 3959808035) (lf 3959808035)) (node (lf 56630687899719) (lf 1071938084570775572) (lf 56630687899719) (lf 56630687899719)) (lf 2023651)) (node (node (lf 14429659287) (lf 95667980976156) (lf 14429659287) (lf 14429659287)) (node (lf 97318524526761) (lf 806229005224329230) (lf 97318524526761) (lf 97318524526761)) (node (lf 909391) (lf 7674584203072756809742) (lf 909391) (lf 909391)) (lf 17114833121)) (node (node (lf 88521223348365) (lf 116561655005256) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120639513) (lf 1112485875990003748) (lf 8120639513) (lf 8120639513)) (node (lf 123159531028632) (lf 7231970438291049119770) (lf 123159531028632) (lf 123159531028632)) (lf 3162411))) (node (node (node (lf 4630814725) (lf 3244397) (lf 4630814725) (lf 4630814725)) (node (lf 99517413531813) (lf 9371720700947792756776) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 7674539163777948139528) (lf 1581121) (lf 1581121)) (lf 137454927306978)) (node (node (lf 9961593105864873598982) (lf 878300893853155356) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4094009381) (lf 806232303356608520) (lf 4094009381) (lf 4094009381)) (node (lf 1477224663142137864) (lf 846766899294863396) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 8389566517)) (node (node (lf 88520954929301) (lf 98967321215016) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482931) (lf 806229005626982420) (lf 1482931) (lf 1482931)) (node (lf 8855446076609906966728) (lf 8781587005880947834894) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3227907)) (node (node (lf 4228128799) (lf 138553498501216) (lf 4228128799) (lf 4228128799)) (node (lf 1126004373065261234) (lf 891809487940640816) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510207007) (lf 6936768493214165762080) (lf 6510207007) (lf 6510207007)) (lf 3473717))) (node (node (node (lf 1543626759) (lf 3408249) (lf 1543626759) (lf 1543626759)) (node (lf 11745419427) (lf 7379562412976084877352) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171361) (lf 7231916385199915925512) (lf 106115557171361) (lf 106115557171361)) (lf 13503584177088541343790)) (node (node (lf 14161240211) (lf 1080958476085649452) (lf 14161240211) (lf 14161240211)) (node (lf 3154436111) (lf 1071955126732570632) (lf 3154436111) (lf 3154436111)) (node (lf 13490495625) (lf 1071964472849842244) (lf 13490495625) (lf 13490495625)) (lf 206716307161144)) (node (node (lf 1269787) (lf 123156845821996) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424759972) (lf 1071955127537877012) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704933445) (lf 6936768486617095995412) (lf 5704933445) (lf 5704933445)) (lf 3260687)) (node (node (lf 855771900802154638) (lf 8412490000317058220056) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723839311925) (lf 1112503469786923068) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101206689) (lf 7305703376888051138596) (lf 15101206689) (lf 15101206689)) (lf 3440961))) (node (node (node (lf 40134926082057) (lf 13087506460) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342766245) (lf 8855220876281263800364) (lf 11342766245) (lf 11342766245)) (node (lf 1630403) (lf 720654015100354574) (lf 1630403) (lf 1630403)) (lf 16175194321)) (node (node (lf 117108257235077) (lf 1135032463510175844) (lf 117108257235077) (lf 117108257235077)) (node (lf 8781505959783715618958) (lf 135801498337328) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794243) (lf 6936669404126758780942) (lf 1794243) (lf 1794243)) (lf 1024123)) (node (node (lf 18143888236565) (lf 109963242962996) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564839) (lf 806234503990509600) (lf 1564839) (lf 1564839)) (node (lf 14430036119) (lf 6493974574551758274586) (lf 14430036119) (lf 14430036119)) (lf 3244315)) (node (node (lf 106113677910173) (lf 6862963500321660567580) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557138605) (lf 738667313829806088) (lf 106115557138605) (lf 106115557138605)) (node (lf 16443547813) (lf 8781496952580097933360) (lf 16443547813) (lf 16443547813)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p41658 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c3e734883a8fab027c28983031e323c3c709850b1e363c3c3ea8f190a26384c2858e7b1ad63cfc0d881cb1b423b1c15887850c961f6c4224f3f8a1639ec6b5809f0a1e030c00b8e2f0556192c420884b103616d42d985650b9e383426d85409e1f1f5478c809f0a260c0c2878f0f02fa3cfc7a2cf45039606246d64f4582fa027c0618023002e06240558dad1e6713c40ba4f0f8faa3c6428982bd1e6606c40e58f451e1e36b2799c5131e321f547998f458a16177c7a1c50f1d493cce2878f1d057a3ccc63a864b087e20ec41f884110d6216c425877b0ed6206c2d985cf041a083c0cf8195025635dc6d680cf006a059c1e380ec9e333c6466a4f3b8292024a78cc513057a3384181851f19c60b3434189648fab027c28983030faa3c64709850b0562192c420884b10363cec78dc17d1e353cee28f8f3b1c293c663ea851306063c640be818f013e375c79fc50b1e3702ac057804b05913c6678c8f3f03623c6a7a0c86d1e493c6e22182bd1e36192a79fcf1908863cca79ec5d30b653cce15e8f329e33144c3ea8dd71e32142c420851f1096376440d8f3b8a1e3ce634185450b9e16ca3eac7d519a93cde16982a28fab1f540c78cb68fab0af465b84430faa06c432584431e3720f443687890ba607da3eac2bd013e143c792886d0f620c6c18e82d30192005c01280650c9609a415e83031082212c3ea8c0704de3c6c6614f338a1e027c32580c71e6620f279ac67d0e2619b23c5c84b0f153c3e787864a9e6721b416987b106353cc63cf886b0f5d3c3e787883a9e5f21b440b4f2d87622652795c8411e53399c2d94f2787620a92792c83d0c953c7604e8f1c9e47063c2d94f2188fa14340268601092d3c7e04f8f1d80ca030a78dc3ef068e0b341244f199b960af43254f1789e613b43098f158d0219aa789c0cb02093c4623387348f03212c3c04f0f90d61dec1d881649e1b1a143364f0b808e025a784c7050e0e1aba783c06b098e12b2782c22105953c0e27984ed0cfa184c3334f0184ca0be277fc14d1dfb15bc0824ef98dfa3be277dc14d0ade036402881049df319f439c4ef78c963bd676e881c9de7116c236838a9de313bc27a8eef868a0d0c0184eed8c26131425646638e72198c39a4eeb87622552774c8270f693b9e40f85b09dcb0a640a780969dc7073c0e8838a9dc3095c1204edf8bae14f276ec82710850ef628680b086bf014c24c423d86820fd41b0835f077a013c11e80d900613b6e02384dd09313b6637186d10cae1c4276bc33f01f60e941b04ecf86823b3a76ac5dd0e713b4e0a68210900b20142754ed18fce2022767c43507793a9627085408ea3216c3a848719d4a21c2766c75b1d9721b441e43b78522092219cc339076d220676581e30142027c0ec888090e721cc4384ecb8142027c0da81bd19f93b260e181629d8f033c0b147e790da1f9a762c67f0a7d3b0e3fa885b0eb93b060a880928f7b218c3de4ebf81d60d3a3e5c8730f951b7e36786de9d7b053408241dd83ba0d3a75dc4fd09ea138429f4eb982ae024a74fc3370d721b3c1c98e9e9d6f05340814eb5887619aa759c2751c870db4721879a9d631b1c1b1434f866e0d3a757c86f10253ab665b8cb5096a32e2755c1871b053a9e75381389d4b21cc42e47c3873a1b3c75242799d4609e23cec8510f391d2e1b687c30e96217436e4ea98fbe218643188609d4f1d1c4334365867e0d92752c2790dba3a8e3ce885110c93a8619f83a106c13a7e36e834d03bb1eec42f41d983b20e040ee4e9d830e32823f0c86d0f111d263a487e08eeb21bc3ba48538e96214c34947bb90de1eea747c74b0f860db241ac8731069008637486ae8033008400c8e8e9d37055c04b4777896a2b523a3c7470eed3a6662c84b518a93a5e1a086d50dea1aba74ac33f06bd0d8e19f83629d27054404b4e9189ce0252747c4e7012d08ae11582749d1b20d4439879a85fb302460284b5180d0bee17d837f05f93a2e74480ee84cf086c1334e898fd61db6425876c9d0f07340e4817906820efc34e838a86bb0cfc1ae4e8593e629341e88a549d070d041de4e818d8a1c2273fc41b089a0db472187dc9cfb012c7174e7b833e39da73cc0fd1cef027402480aa9ceb11ac22c838a9ce720fc3f4c85b0fd138a60268e288f570b9c1b687ab10c61f1a256c47f095939c604e804d0a1a02b2737c2c301591eb642887ac9cdb027c0624e6b813e030c06280950126049c21c8e2d875638b2717c09d1c5d39a6435879e9ccf212c40d4e6588ea17d42464e6388ea17d401f848c8f4f098412f866a8e871d0c3d34e618292040a72fc03f08ea123411b8e5d8fda1e5e41387968f4321b43d04e5b85ba02ea72cc0bb1c6338c43d04e578a52150a72ac5270cfe150a729c03f04de12dc728c05d0109393e16d82a29c9b009400e8e4b852e0252724c86f10a91fc643587f09c8f19dc3244e4586da1ee4721c8730f85390614480949c7f04c40f94e3d80c202ea71dc291012938e629385428eb321ac3ac4e3782860e2a71ac86b0ef538ce3be8e3190da1d6a717c50b01591e4e42d87928a9314a406245478a8e13b42a44e2d8dae09741c54e2b87fa06ba714c50d092d389e20e81e90899199636a86651c4b099430d4e23852a0a0c1c54e21871e0f1c22342418bc2182a11dc23b048200c236dc6cf0db5) (q (ReplayFast.packedGroup 6 0x30c17880711c2e146c709485781423a1a42ac0651cd52146288896a908f14bc7c948338bb23a92418c63d1e6920b60218ee490571b4c77046dd813a39ba120c6d304811836369860c8c171b4c305448b88ea122a247c475091d122623a8488891b11d424646cf8d9e1b72388c6d10e21129e23b84a6894b11dc252434d866e0d321a8c33706a1128e23b84a2904f106471047fb86823d023f1c52b1dd91f3e3f187ce8ef31f8c3bc47db90c61fea1b6c86306d91d163ed87448fb31f6c3ec47a98fb61ea23ccc7db0f311e163ed87848edf1f6c3b747638fb61d8a3e2c86d0f891cf6436873c8f2321b43c847f990561fe2410c85110651fde42887f6900721bc42a40d590de0352400c86f1061178e41385e28faf209c3eb411790b6045a39fc85b0e7d1fd642d87f48ecb21ac3b2473b90d61cea3ffc86b108d1ff643588208d27216434947fb90ae1a4a2f1c82d0bc513ae40084ea8f8f1ffc27547c58ffa13aa3b8c80309d51d963fd84ea86db1f1c1b647418f8a0db208bc771022d03563b280d4802b1d0400a473d8e7a00523a2c74500291cfe39f80148e771cec00a4fcd832a02ac7e5c4f102e938f628e8e3c9f93011c24b4edb88fa3b6a1dec09d07793b662148ed886bf11f41af4177814205da0b9c0a102e505e6050817882f702840bd44b188fe12c2254c47f0951030604f80c08193027c06443c386820f0a38dc6d50e3505d605081748ab712042ad40af813a02ba058c09d016102a604e80a8892b11f424a40e1868a03821b0c33f06c1389636b8e248c371b5c30d44af88fe12ba255c47f095517b624185ec892711f4249449b88fa126a24cc47d0931125e23e8496843f0d0c10f40c3813e030a2a4c09f0a9102b604e80ac8157027405545818db21602062c52f018938a62948f1e909711f47144825909620927e3c06b0292010c7e2c4d101253f0e1c5814b1f830d5c0814fbf8fce1d3a7dec68b0e6d3eee29585069f730a4c14081cd03920e2a7dbc1c301713ed6174838a909b209c4264f738bf217f43574223844603b27a2c4691d653cce27389549d67019c7594f1b88ae3bae17783309d6701a41c54e8d87363aca741ce8d04e9392673986488eaf1f6c3ab496b897214e24aac15701370a5c04cc099002e026a2e2c7030b65031e06385c50a32384a49ac31303f51ed61b686931c921f122e2c67b0115031e0458513055e143c3da87030a32031c0d881cb1b5a17147a283b11e4e0c2c7b945c58116144c40987b50a32031c0e58dad0a1e19cc5f78e83055e0c0c1668eea818f022c28988130f6a1c0c28c8bf117de143c06282af013e19cc18180c701860b4c17a8023002e01b41c585c51e8a3ccc74189551b59171618182cd126a25a42df85c512be1c7c4b549559e360ec4189894112aa0a3c1644253851e0e2a125c253003a092a062c09f00de0bcc0624fb187623df23dac5190f69210e3618708902f0e8c08147b58a261c0c157850f1bae174c221818f0b66207440b882710da210c3da87d70f1219341f78fb103623d5a7d9c1d307153ec61a385ef013e031c06182d3002e009418a8269045a093c6f94faf801e059a7d6c00b01013a0e74183c30c7a3e4a409c51910253eae27380929f533bd43264fa785320e2a7d2c7430f051f261b687e30f911df6436877c903707ec3f0c7e1102d1f563ea881a9c5b167c31c8e2d0c5d3e8e31c86370bca186a7d0ccb3030632927cfc47d00a6125a7cec03d09d215942da848b1f37206c42587ea8d07177c3418f6e9f3313942a34f698e06192a3cfcf690f3d3e5e1b882f89f2b019402180909f271c5c17a866c87830d0421a83c09f23063c0c48ca09e571c0c7954f8f8f620c727c6c34107813e2e25980928ef71dec077886b0ecd3e26221831a811714640454f878c02093a104c19f029a08227c2c159041d20e643188388f6f1f6c3db4f838aa21aba7c0c28d029e02427bfc67d0e653cae795864a90ab21543494f7d82ce003c1534f7b8092066406c810a9ef30ec461f4f77804a09327b9c3ed02ca38d43e847d590961d4a045cf730faa33542ec808a9eeb009c2834f738faa144c7094f718b623d0e7978808907b20f443688088ed321b43b4408b8a163d0a044c08b000202227b7c4e10a8d1dae42d876a9edb033c0b34f6b8ef63da643587e49ecf096c17c43bf86820efa7b2c77b10d61e1a7b1c67d0e613d860328e6c9ebf019402080948f1b1f6c3c64f5d8a0e3d6e31e863b0d5d1f5638187d49eb3027c0634f57888607da793cf2707623d563d2878102c93d4e13680849ea311f402384dd092d3c961ab838a9027144c28f8e1e8eeb1dd440947d58faa3c942908d2e9e9f0b6405b4f4b8562192a792c2bd1e4a1f547a58f4f0a42142c73d850f19e6192c420884b103606442d985b50b9e15942a084d51a693d3e3ea8f498a263d227a6c12b02093d2e3ea85131e92322418182cd12ca1a0c18182fb05b225427a4c5211a753c96792818f1e913d0637783be9e73120c3574f25855e3c943ea85131e923d0432588411096206c16c8f4b0a16143c16d8f391a793d2e16c8d3a9e83110c18d8f410f613d263ea85211a213c9615e87d5196e110c792886d0f620c6c16c8c889e67065479980aa9e8f296c1e38a529e7f0ea42384f1b87623c9c1f6879f10d61f4278cc3470471) (ReplayFast.packedGroup 6 0x3140618f5900da0bd47c2c38b0bba3bcc7c240b599ae383c05a906782fa40ba832c5ef20c713144255061868e3dea05accd71c1e40bc09d80b500aa01843f18e12a0bf157482ec4dd0929416e01d823901e617bc2ae849aa0b301ac01840b5816a37f466b8e71055606546d182d92066415e3ad81c3017d41263398648816b335c8248c6b1ce20aac0ca8da3033e35b4067804d0a1a04ec36e8de90076085482b9027100a1e143d48163016a0a8a82bccd70a1a013423b8e130a56131c0359055892a024c829c5870955412602b904920a337f4827c2b1206d412666b819f1ada00d402b81951b46033c026850d02761b747388de90556409c10a84771c26070c7648ff90f061e3c3a182a305a640342618269092e17bc11a503785b240cc3ad80baa0671e8416c87c500260a8a813c2150e8a20123e0cfbf0919116e08286cb048e0e9474a41c185b239647e8413b9c2e04ec33b8dfd08de07040be90488383385c09d86771bfa11bc824845b1c2e04ec33b8dfd08de07046988cd710da384c23b8195033e368c6b680cf100a409c3b78e0f0bba00f42b2820f025603ba3a3c4ed015504ee66b81c11a6204ec0be902f1c1e40a4155886d1c2611dc70b8765207620ec3f2864b0c9240cc2d685f51bfa37a402580ab09da393c78e800518d612dc24545c382ae026209dce17038234c466b886d1c2611dc22d813b205e383c81b8dfd0f8a20143b287f310921e143d4883b0c9217d46f4804b015613b427880c31e3a0b6c727802300aa31ac32f800f02ea12dc6d184a30b86058a09dc45b038234c466b886d1c2611dc70b81e3032a067c6d18d6d019e20143b2876f0f0a20ec3f281630c961924380904f1c1e00f42b285f501de03cc245811107220d3425b87c10e8e04ea827cd3110da384c23b8765107619242f788150f8a2124286804d093615742d890271bfa0b6c2e0865ea04f0134286886d1c2611dc36e8de90076085440287a90e8a0a8c02a82d30181116e66b81c11a620aac7388e0f08b602bc05484ed002e030a22dd02719ad070670b8cd7038219dc6fe822708b605f4814902f0586383c6f4847505c6413610a904ba0760a8a22dc6771bfa11bc22d90498bba0832816c765205720542d8445b8cee37f42378cd7033e35b422d8e0f08ea00f42b287650fca205480386410b69116e66b81951b46067c6b680cf044e143402686dd1bd200ec171821505461e8c3a1876b0ee2177423b820f1c2604ac26280ef0aba12520e0ce1719ae40ac6fe902d038205f48178e0f08ea1f143ad901f18d6010405584f108b6368c0bb83af20763f4222dc47502fa2f6c5ef81870eca35b441d81490c92081c2fa8de9052211b422d90419d6602420e0c1c11c2e40ac8208dfca08f19247399006a0830b74059891f85f6247a0e0cbdd17b2385c8158dfd205a335c0ca8da3033e35b40e08c6b019e41047078475007a159440287650ede1ea43f280ef1c9e122c0958215208b12cc04c82911bd1410666b8e17205639c482082c8a0871dbc422504199ae14345ee8bd91c2e40ac6fe902d032a368c0cf8d6d038231ac81f84771c26131c3008fc8a07f033c81ec80520731e1476441c1819e0b7480f875b0ec23b2c3be87c51dd221343258f6d02c611ec23c831b0632197c37f8701084a07041ca826d0f6940b670b902b056237f2815ccd7044e40ac0be9029205e40e2815ccd7044e40b46358041205640bc05490399c1e0b0c6f482e3042a17d41518f0f0c9140ae66b8195033e368c6b6902b207140ee3d48804a05b335c113902d205e40e67078475206f40cc81ac765107540ce66b86490bea37a423790318d160b0c1458332a05f143402680aaa05b335c1138195033e368c6b68035019e40ac70784750aca20143b780ef0bba04ac80c502b819e143402686dd1bd20b8c10a82a30f4a1e04764422799ae0aac7388e0f2052089c63580410152409e0cf9027007a35b2113ccd7055640a47388e0f00ae00e4113502982fa02bc05484f1003601240ba8d6d030e368a113ccd7055639c47078475204a1dbc81380af015213c400d8049009605d46b68de91b46159406780f3044e1d12813c47519ae067c6b685650eca1f9440a90070c8e16d2812ce711c1e408e23a8804a043012c6f4501f80ae396a80ec71b0e653f8e10e8fe2a03717742ce501988de083a80bc803106d405617182a2a0273cdc736501185a60322807c21b0061403623786850661402e2ae8104a013064c7ea50078aca123a802c00f0469050e0a1886e9f87013c7e15003909a19727fcce351ff2058a800c0bb1fff1f143ad4ffd8aba16c27fdce3502ce3fe600887649fef137c04c4ff3808a3fca7fac6050e16196a7f9c28901213fc606c81749e8b115c7a24fef85e239b27f6ce2306613fae29586130cd53fa602b80b89fcf0bc47ac413f827e052c1c54fe58a5612aa7f1c5fb1fc3183c2f64fdf85e23f762978f589fb7015c7db4fd985c602ea7ebc52d00e203227eac0d902093f4e24584b31d0d3f4616c82a49f9f1d6416e80bb1f2700343b24f418dea10dc1df4f3585ba38f2776c1c31dcb3b24770c00901713a9626784ac9d0f184c2564e6f9c2639ae03887e29c430a8c4b5c00b017d21be1408293071521b62968071018521ae23b876490c70b6471e485b85b202ea42cc50f1eb2))) (q (ReplayFast.packedGroup 6 0x3ed60618fb51cd9443e1d28360a21b1dbc40f510b819e43da7dac4391f69390602280651c8144262ae91078ba616c2882c0d902f13cde10a8f36a207125424b85f91fa544060528dcd0362174c0f950ff8196003c0858347046d43f6300835ea1f71c2c39b50f986e2076a87bc1b502c5088e111873aa1eb186c31850f380da01bc1c550f18a322012877c52f01853ece0ea8fb2a1db095c741882aa1d715bc24a50e99eca07ca873c057218943960d9905702c5438e0a78eb2a1c33ffc05c50df804a093a86ec66d0c3a19c286dc15302820e2a86cd0c503e61e2c3af50d78aba042a749c0431d25435603a838aa1a71d64862c5212189434606780eea19f018428e90c4a19b195432450cb8c0a18d2864c2e30179431e21a87faa18b06f405c50c380ae020a860c13101053a1e2958e86a17f010405543b587660ed43da50bd8c2e12ba85dc5750aba166a763c0451d8d42e629081c3017942de08186cd020942d629780c51dc63c7a7f7c52f1fdd42ce08181050d9a3a52858c6cb06c942be25282d30c0a19aa80ac21520293c662ae84871e32041a856c5ef091942ae3e28822a15309a40424efd80a23bf27dbc5211f6d429e10e86110bd93b0e015824c821b12947618e3c820f043400d8106a14b056410850a38b421aba850cfdf05e203140e881cf1dc6388c2348330a13f0a2c196509d88661fea84dcff11b453bfe0288efea13301ac2698eb8a12f14bc78e50958aca03ba836c04720d9420e23b9082a1271374049509180ca137c75c508f90de0242846c04702ae41b2845c5650915422626d884a816b02d405d50878bba421639c87370dd21c6a21bc4370dea1c6a841c51b10094206061806d071541fe26d8496a03f148c80f50478f0213aa80bc4750f89404e402878502c53f4e2b4856d0d5d38de0aa8e3690b3122c3f887e483fb011c2b7905c827f013428684c50c02125a052c0a50a1e335c0fe902f1c1e404c69888590362147c0e58e171b46146470980711fde3f4c6b6813f00920b24054413f814a143c66b81fd205e383c8098d3110b206c428f8e170396368c28c8e1300e23f4c6b680c517b62f7c09f4fd3807a159483b877f0fd23f4a113c22720ed3d3e024810a9df3012c16180a89d8f0a440484e6f8bea08543268f0f0545216642c80a4840300f482341fd99ae06546d1819f1ada033c0be80a5202e06c428f820103fa07fc7638e170efe38d43c088150ebe3be47078f4f1a621464737507d8aaa03827a7c4e90a3a3d3c7094ef98aca3be42da4f4f8a1a01348368c6b006a015c39f82151bd21b747a78dfca0db131c0358092a02f02948098d3110b3216443680c71bf9404e29080a48e8b1d0c15140a599ae1d146989013205e383c23a80a50396368c0d8901709d620143e387710f021e643f48edd20ee35b4024907d1bd200fc2fa821520da123c246864d046a31ac2d6807f029a240a83ed01319ae1d1469880a50362072c6d1902f1c1e11d4275878120ee35b402480a91cee13b43b88edd0f8e1fa43e28849100a1ea44129017039e07445ed8bdf058637f483e8163027e01bc0628e6d1c2e0b4c13286771c9e197432585ad0b56001424585c90966127c2568e12827f073c0e88ee31de604fc1ab828f075941f65ed8bdf0196003c7e18e4f018a385a83dc14d20f317742cf5077819e061c0b15013814a1d146988cd703623b1c3c087830e8613ac23a801308ee383c7098e7100e214b41559012a0eb04840928030a0e71d6405c50578f0238863af80b88e8b335c05281b10e8a383c23a88050f0a3b1c3e387e90f521e643e2875b202e415c6358041015241b46f482c31bfa0b64710506d807e17d410a9007091e08dc6b6855d068e05240865057814a06c43a28e0f08ea40863e2875b1fd1405e15582b5204202a2763c17d032a067c6d18ec71ad91d1666b804d0a1a02940d88e7b205e39c46b6817d032a07fc1558da3019e3fe40b1883b0f1e1e042758013000e11dc006813b1c260b4c16c8dfd0dba37a48328649046a19cc1348330827702fc05ace310545029666b8bd917ba04ec32880b508ea1d1427680a51a623f7c43680c31e3a3d646fe8e130046005c02a8c6b05a612dc7e680391b460ac43e2876520761fcc3f282a50546128c252848d09160ed410c82170a9a182c2f99016a07309a418c50258d9215ca113cf6b200d02963a284f1016a11d40528c6b044e409481c8dfd05b240ec7e882a3075e002c0bb8da30f8a415a81cccd7008202a405a8475058637a401f85f520d6401c247848d1ada15742598149020a40a60118092a04b335c3a2817d032a067c0538da31ada409414fc0cf207102963a280b519ae0a7c8378dfd20da089c0529029123941c610a82a2a0df015c827506d816a00e43a284750276335c05482c31bd217d48359007091a35b425b8e13029a3c5c1908206a08b184c2544745816a11d466b904518d600e43a28d3110da39ec7098d6d096e1594835848aa08b02d423a8cd7008239ec0558d6d02fa065401e85651b46033c40287650ede1f940779007091604ac2fa90448e8b02d423a8cd700721d14024804b1ada37a42fa900720d71d943f2474599ae02d4055829f8072015c23a817d032a067c6d18d6d019e1f14402875b0f0a1d147b6829f017502d609d8bdb17be02d469890698a5e) (q (ReplayFast.packedGroup 6 0x373413e81831b4613c40be818d1ada03640bc83af0092143470791951a62031c8b55195856214740e0518b99ae09f40be8ef8a2d711d43e287650e9e44663f28f4c9f8b09f40be8cd71cee2f660528dcd04fa06346b6445b809a116a4dac6cb22d521d613e80a5031a373213eccd7013a2f6c5ef89b500923f1443a8bd918d6019473b80a909da13bc78e8f6122e2426c88c809104fa0b2288ccbd918d605444da427d851a09f411d80d70715426e88c831f02363e525eccfc517b214b4038918b1c1e11d40528dcd233613c42e9919510ea26d40528dcd036206d484d519b90ea335c73b89b4a3330b6c801d0030ee1464e00580849ca706d48c94bd99c2646646fe8fc5018e2f625eec4b70072394a5ecc0a51b9a46646fe918b1c1e12dc02e803908ea21d466b89b500922f645ee87c7100a1d443f487f50f0a0214041848d1e9a122c251827304da04bc2f885f3019603642a68da3076a059a8ccd18b1c1e12dc01c847510ea335c77c8de90bea12343f291918a321d9243ac0a51b9a335c4da81991b46464470784751f8a21d42968071036a465e2e99195899e3a1c2558e170aea147c85585c8a3270b6c8af5191936a335c024850d227621d289bc1511f553e363778f8c9f170aec8c8487599ae3f148c98c6b00ca26d489b8e130a3211dc0cc8da3014a37340da85d300922f645ee8765100a20543c285b102c6157c2b18003001205447c58874a327335c4da91371c2606646d180a51b9a06d42e98bd917ba017401c84b722c2157c2b188758a3211dc3b287c70f8a20143f288150fea208c3c2848d0b6612942e581650be2191c37f84251006457c43a86590e2144de7098cd71c1e143428c8477136a02946e685d3009244da8c8d0352239457e40287850f52457a72ece5d0469463e21087aaa31b146c3e24e539ca617d43e0515fa2be058a8c5ccd7136a4626024850d21d5461e1589185a06a19228c1c7571009460601f85f5091d456666b82a71fa208546fe8ef91bd13f168ac8fc4a2f7018428e80b89f8b34c44da917b014a373466b8049218a01540308e1302a23f128bec57f09553d3601c848b1e9a020a8bdd17b22b334c466b91590ec6143470784750a4220128bdcc6b1a6245f402b80b722f60b646fe517ba2b234c48be8fe90a3a384c2918e1700ae02dc1698f16a2b334c44da91591c1e45ec8c08da29e9b15747a6518199ae45fe0248199015545f605281bd1b9945ee23a85211ffe02946e6852108ea4314004904721ed45e62738098a2ef123c2ae90fea2eb015c29090c522e7405c3ad445b81b23dec22d83bca2d7091c74a515999ae26d402490eb89b643aa89dc56f224126d68b58cd722762f6c0209159096626d470788551c26146423a8d6d014a37344dcc565137145c678e84391ec145b62e48575095545ae6989159096644ec4da8e0f1ada02946e6916b1c2601ac8b68dfd0a4206f42b291070ba620543ac87fd017a172416e85751fca385a7aec52b1eb945be16e80bca2db44ec03591590966335c0208e4aa2d734c44da8e0f1ada02946e6916980c21594895516785620a8a8b2c2d90545431e0bc90c702e9458e2688854a2c3456c24548558a5a01ac25688550955446e035911aa2bf003c1514e5b8a46396a8aec56513d2456e7cd9106a2b326d47078d6d0aca27a43f58e67014a441c6e651578eb2454a8aac3930d9d454e1718e3ca2a30e1417c514f8362058a8a6c2a7228f1e7c246513b936a383c6b68565227602946e68c6b026211d482f8e1300e2451c2598e871c2e452e88391498a3e44c28a3c565007a27a48a2c7eb0fde1db43ab913da27a03ba82fc03d00ba12dc82f5141899e3a1a89ec009010544060989138a11719cc31c4935926a020282fd0c11f7e27a282ac43502f140b63ad877d1d9127a601e908a936b335c286804d2202417c4f489b51c26146423b80a51b9a26e62e9902c936b0194263852d20a926864d089b5093e26e24f4d14119ae14340269101227a131c24a884b0d9201ac698847d013a02946e68bdb17be14ac25584ad0aa217947ad86af0b06141c2d181bd0ba606a40ec89e8a28344046988e1719ae1434026905f014a3734291912b220e003489841f5887e07d289ed10119ae143402680a51b9a34c4709806120be44aa880d101227601c429680a51b9a35b4635813119ae0134286913d092a12ac2c385830ba6244289ec4c3220144ee0528dcd1ada31ac0988d3100ae44e60de85d321b144066358cd7009a143470991392276136c42584950aba02946e68d6d026200d489e8e17220e017440c881f0ea21e3404091011fce45046fe51438c763f4a8a0c26f0c0237a289ec05d014a373401a8cd7009a14343008de9015a0aac2e9913ca27f1dbc402513d842a11dc66b804d0a1a146c8168771204e15743cb80e7093617bc11b513b99ae31ac7098d3109b6143402684950aba02946e6805d225544e6709847719ae013428680a51b9a143c2e9913789b6125489ac55d205944ce7979106a263399c275512f8ef641da896cecb1c8d44ae88390c522531d8c40f5127a02a38c471e51258cba21343b0512383663fa2890c4c30929447e13085e9043d44762fa8e46a237134c743511980ca3ed4437814f1f293e9e1428fa6a22f056c0a3838aa22b43dc2e991139c6a40aa888c51f0ec9) (ReplayFast.packedGroup 6 0x40491a4119823a0464018524f897600e4041524d8a2e02ea925c05700ba2cd2924cb2700ae2b0a923c67d0c713d3e19f83451e9d49164038538a4871f942454eed9c6a1d642908eeca4831e04406523f901214e291ecf6b02c548ee02b8061180d48e60918030a46f1b5c36a8670a46b1b341b15223a446332273fc30704aa39fa518c517017928b6030851d017d28ae5188a2d07a628aa919c1c31a6d48c629c803d23c548be15d82bd197d48b635c9154a457139c2ce52298a2214e2913c6d70daa199a912c0570109488e15f8cbca44301cc256521f809e040a90ec67b232d35b618d808b1dd235b290dd02d2171486675980969d8b149c76252178a2a1d9290ac67b0a75484e0ab92118082024a907d1eb096a483640487e713d1482e28987c4a4130184252520788720be2902c50b0155480e049809504b6445a900ce670b6d47fe231832ea3fb018425151fb808e131c42a51f98e0616d28fbcf9b0b6947d63ec881ea3e717748f8c467042147be3c2881ea3db3e6c2d8508f8292010c22b846308d242cc75980d7211d47ae25a8f24a3d30d5408151e7800202e28f2c05d0945478e768848a8e8f01043a38f60a3c314bc7b047c38d6a1b6a376c07f0f85097e0188eef04be0e2a375c6eb0dda141a214c4290e21477e00b802504a1477617a81d11eb1476e16d82a4a3b312d429b51d78d721b3a8eac0710a5a39b28e9c6e30e21474635e839707be3afa8e7c06b0956162404951cd883e11228e5c4091dad0f060b683c0a3930e643678ea9089116662ee8598a38f19ec42851978a2e14e480980baa1c3070c8704fd5829a3f526e6cdcd10a104de25980a5232e04dc6348c03238e1fa4405851122d5471e4f48c291cf6311c2eb8511238a14da8d1c2c3016143b621e871a826f04dc2898039096643b485091a2a38b201c8e1c4750ec9468e6fd8dcb234635ac36e8de713d21fb476e87970e8608542fa82b50c920a8c11a867505a609a48068e14a37741ac4f450ed896646ec87651c188de0cc28dfc7651076192a36ec04b0db9462e10b8259054543b601c848d08ea39943e290ed101219d442850ed80ba1d3c3f98083010a12941cd90ec826f04dc28984b3214311d48d75055a0aa3fc209bc51319aa12cc09b47738d02428209bc05d007211d48df80e323161f9c246916b100e202c3f88751094a128c041808502260e6c09b8773106a463441551bf992e46f64f491bb8fd2202c8b551b98bde18141348630a36f190c24651b580da39d28d9c6cf1d52111a8d8c51108ee46be8058f24a35b05f42d950c1806a43028d5c75110163c928d4c1991fe1469e0658108a34b37f429b51a39cf6372a8cbd197014a467e289919ea34305640a2838aa33f467c4358806a33f12cc8b54fe78a5e03141788fe71cda01b473a83311c46189421e866ea0e741cc3a6519d89d6399c2d7519b842a0a9a8cbc4db1c19462e404916b8ba214da8acc2d31eb145362378210a13711bc1995051a0e6201a81dc5d70366145c7e88536a0271d8c408500b8eca201a7e8c8070eb23fa27e2c0cf204d3d760d980b89e4b175c29b4e179bd2384e3cc88449bfb1d5c408473d8e7a035606a87409bd3085411a4dcd8fea202a6d1cf430b6d35b640785389a63033c8094cd79fbe0bc47718469050e0ca2635c7590f5d2f7e2918d3120292f6e2908cd697b30b643ac8e690553396c13ec00b22cd02de23f8f5c814b02dc63582a900d609f40be80a51b9a2f6c5ef8bd91f8a13b427881831b4603647f88179086a134c41684ab095a049c30b838a8f3f00fc3cf8e649a631d0c3b08cd7837a02f243ac023012d0aa66fe8d3110ea35b47098de9096614740308cd7016e31ac020827d02fa02946e682a902a2060c6d180d9020642cc1d180989c1f0dd41b881de9bfb384c23b8cd7016e31ac020827d02fa02740528dcd17b62f7c03280ab015213b42778f1d1ec245c4169818d030635b46d1909b01b237f401880c7042640ec8b34de99a62147403088751ada0aa46f48cd7016e31ac020827d02fa02946e68e77205e02a42788e0f055600fc0c185f51b46123406c87ed02f21d0c1d79158855309f40be8cd71df2414205bccd71f8a14347078fd1096e384c259827d02fa02946e6818d1ada13c40c18da31fe203640bc8435075e06c4024803909da2f6c5ef8e171a62453479280b700ea01cc6f48dfd071608542fa81530552402c2474e1799ae3f142868e0f1fa212dc709827d02fa02946e6818d1ada13c40c18da31fe206c423a84ed1c2d3c9666b8fc50a1a383c7e884b71c2612cc13e817d014a37340c68d6d09e2060c6d18ff101b205e421a83af036201242768bdb17be34c405b8dfd05860a2c8a6802500ea01cc7928248a29b12ac2bf81de9fa302946e6827d19ae3f140c18da309e205f40c68d6d01b205e41d7850d1c1e00e48a68cd71f8a09f40be80a51b9a06346b684f10306368c7f880d902f245ac1d781b10a1a383c23a84ed231637f405b8d311c2f01c48cb40b78562015c7e882d90e861d8405b42a99f8a09f40be80a51b9a06346b684f10306368c06c8179075e1fb43a182a905a60b8c78b8e16a2d702946e6827d19ae3f140c18da309e205f40c68d6d01b205e41d7850d1c1e00e48b58dfd231645366f482150bea0ad48a6516b99ae3f14709805d014a)))) (q (q (ReplayFast.packedGroup 6 0x1fa49c6c80b22d54e2e021814920113ad675a8666a63f011498f53898fca1232953c04f254d4e1e13e92eea243157489053858ed620642d85383808202a29c0c56523014dfe28686dc877b01341de537d867a0cdc9bdc13101d94de62638fc8a6ef14347a85375a41a3c929b9c511097249da88ec2bb22394dc67688534a2bb06348ae486f832e0ee40e68172828721bc0498143012921be03480671c6e21bc04c536f834a42fa79dc0431e754db60218065226d4dae28b875921913ae60328eb8a6d307447d35367808e137c725536582923e5414690b4a4f7019402080ab0e8e13b493d5241a4823b9a9b1c2c91ce14d8643087cca6bf12d4731427d900e1d6440487a105b209f442d535da31a20229adc17509f2030a9acc7930f4545ae289916aa6af01c48a053558a263c92885c4e10a853ce62408f3892e70b6c4b94ee782fe442a3b7c5d7097600e42b28131031a3b9c3ab876f22794d4e26d8f20a6a317bc94250d182fe43429a7d28310a14d3601b826f2581130629284c10a854d2e040800b04694d2628a86750a713e7e26b86011f3d4d1e2c184a89c731a1c71c519188ee46429a2c4c5026d496e2d885131cce496a8b6c52122d94d0e02384c709293f4628b8fd11e49397672e848ca68301ac75c52c9837a14842e992c8a67f145c792533d8a4202e299dc5db0a8d136626c8542a67301947f750d9837a436284ec0651c52480c95d466f87f64272334c66f09f619a22e2c5d1242e20542e2500f81b205ca7d0c47f00ea403a7c8cf911f4104063668101221d195612c865504814cde35a9335873a1b3a999c7df10c21b7a998c3990dbd078609381e0a65f1f2c3dc51558d724552996c39526571ae48d953298d661b3a993c6bf069d4c9635c834ca6471b1c74a53218f960ce298fc28904994c763728338a2ab3aa48aa4faf80763f12150ce691c6a3ebc15051c98d66472298dc3a30d9609141b1531989963a1a857c51d215d4c5e1698330a62b1d440405313801a02ea44fc8a3113e00c2988c1cb032a3f34055802309da030a901c43924053b060218ec0a5934b242e4530f87624abc7d291daa61b0eac1c54c6b817a31ac18d530b86320e5418d530985564052983c5510b014c16049862d01214c0e10a8e4ea60309fc30b8266a4c7016493152ff89664a9297ec07100614bee098826f01014bce80f82dd25e54be63ac88072541491642d875924894bde067902c9fb714847ed52f590b64bce6358318a5d3012c97452f18a1639ea977c5d70a754bb621f840ea5d7012c16380aca2b30ec4957800f22b14ba616380b09c7f063471f52e790163b7a960c05d09724b02972c52d00e221b425592e3836215d42e452c1a5822142970c3a506b94b7e14c8098a5bb087c018466180e2198296dc06b0129455e8ab88069e873d0c2d952d98a0200c296bc2f123a94b568058534836f017c0db80b8a5a7054404c5073a0e6020a7ecc0551fb1335e0628cd69eef005c7bb52d18a3649da967c76301754b3629180ba909f19743d4884ea59701ac25652c990521d8c05c52c78256173c10752c58696262a961c51700ae14e4960cdfd01094afe0d992bd819e4a2295dc0650a9138be0208e2ea573073410352b780224abc1d892b58f064ace3a182a6a563068c16280a8a55f0ec40c48166839303740e48174a55b0e8c1ae52ab834602a2954c18f1ead4a9e1ac8248a54b01c474352a390124a82330c52d101e201c42687fd0b96171c0d88575019212c416986050cc14a862e8929f8a2614ea94ec5130a714a6e0238498a533095c306c5e10c193c5629782f11e294a5e0dd8fe8a52b145433a853a9f3f14247cf52938a2a14e2857c0610eb21fc485780baa5230adc1d884eb0ee21e043a18f7c9ccb00fc73287ed0e863b742fa8215056a397c153864d068e4a3e1d786fd08294a36221831ca517142c36e44cd89c6010429291cf09994a260c18162a0bb0104286905ca50f063c2e985c4a2b338d47348165054206c48ac5285856219ec29d9283907a1922940c0390976122a93fc06524fb3d8493dd171240545b63fe87590ba643140de805522d949e68c58240a4ef0174252526da4da14646bc527589163e6c2d752738bb2151a938c61d0a8549b62908cf710da143c0388e6d0872144c6bd84c9095a49b42858c9ea4df17642cf526d8a2635ec287854304ca144c6bd868d05f115060e5886c899b142c266854081bf037c2ad4369a31e0a9a09ec4c51f3d04d609e8369026949ae28590bea17b01d485e50d580e64352934c50d0929499e026849aa4cb015c28b91a5a34a020a931c05b1d1d498628d84a2a4bf0a2c125525d84ea3a8c36751d786a21eec42f91d6a4b7203429b4fbb88fe3eea3a5c26d0e95495e038852d095541162959044a3fb12ec29b50df802e437a547c5150cf214e2540c04f021200ac12743e78a3a47f21f0c5170a6d03fe35b86ce81ef03fc07b803087ab0f841f383d5152d28065408a8313fa0f1c5004a8395020f2c1e88a8295170cfc547925715160f644fe525980e23a92546cb0f24a62b8c28980b8950327fc54083dd1519495e54783d307a2283a92acb4906962e72547c341067e2a3c54083eb13fd494e57481c315c52a469298a9115160f1c5475253a4a62a341e98a82a4a70f341ef8a80a4a3383415e8e00a46b) (q (ReplayFast.packedGroup 6 0xd649e285ef23bd0bd6037806d00463f8c2978dd705625124a28815307163ecc17a93ed23520ee47a08503014a19b43398ef6a8a3066402590b7243e04141ab856b1f661abc2d191a8a89331d46eb806d004a012c6bb945328a2057414783a52892093aa29c475033a029406385d30aca1c0c8ce54519bae04c4158890712060b1c0c580a4862b318c25b8e0683e307c425b8c4d28aa0c54617819902a6514c9749450a8ab012c18a8c2f01b2066490f835728a602aa18ad441189907c625984751bae31d40f883150332054ca2992e928b1514e06c804b013e13bc278803123523f2e10d8fb2862b04ac1588dd718ea00e4297945304d209fc147815d1f66037406482d328aa0c5422180a5033a3f2c97454558f621ecc3d087511f5a459aa29cd77056231d401c8dd70a5e515416380a528a63bda0f8cdd708ea07c46bb80d90332487c1ac9459814a031ca2bd131250d07c61588dd70a5e11d409880c3120e06c416380a5018e110c0c581f10f8a1e22a2ac04b0aca04ac24785ef049609341a383a50426086c7d980c905a6459c3d1876b031a03d2a29c6730c7251262f79006a7d3302425b8ce09ca7490425993e900823d7c93d927d04d20a4428784ed0a5e02b41558065226e50dc23a94491ca637146b294271b35394e10a85f5007e394c11a8ddb1b6235ec3c78e351dcd51266c88dbb284e35729fdc2bb27f5432e865865ca88f0aec10a876528913e2e23a8f8aa7d34904259940f27d251146629447199d5146052944fa322513640a9286a8970a1430a8636a88f085415d85f5007e146423a9447232251263c7904b061237a2a23c5f508ea461aa22ccb900ca12cc1488e9328873274a20d191287f174c0c6856520554fa623a8e0719c23d7c93e82910a5e37cc70f911d27d220eaa1ed217100d50ee16392a6941b27f474f8a0c84a709fc1295439a5de3fe44035435901e4bbaa16c0dd02f54feea1693f8a48312d425d940f08ea21549e893fb18c135e62ae812b0b352156a079435008212cc93e84ed015a0aac297850f24f605f47af829100ca12d423a9137286e21546e18d63284e366242ac4b50cf621546bc4e53807e17d488e8e130469215625a94091b7211d472988549af335e46ec8daf24823b42a1bc19d059150d625a940f090a11d475693fb199950ce76888092863144c80b542f8c2a099aa04c2db05625022a16cf0f20e11dee0988ee702fe033c3bd542b855e06041d891db1f4a4efaa14c1b50b91509e8238ee69def4a1c3818ef68fc3029494387e12551509676587b0a847444441d542183024a42a0bc18d282d507e952941d8a5a01c42568617240d506e06c81990209506606c819b243d4eae16393aa937306344dc54178aca441aa0ac575282713ac41294118ba61722a07c52d096601c42568617254a481aa06d2a50a5a49f46728ccf00e212b4a05c605280d50268388f0f2239501e16d867708ea147c80153f98bea0aec3245199897612cc952847523323194a008c44a33312ec25992a50a5a01c4256860508ea4fe428a867b23314fe633d93f9189d481e436920723a94fae33a85f5056a4faaa02c5d52509500e765911ca80319d428a93ff8baa4fdc29d53fd88ea4fee33d93f99da24fde9058808a7eb0b6c32e53f383b605ac0184171886a05c40ed527d80ca010493e53f1907a3b429f7c04519894f1602585d3200e30bc1ac81a527de15749e2810b036a032c94453ef891e16bc00286fd054e0ebc20a53ed8332403a9f5d2831da13d5e0c785d3250e1f847ab53e990261d929f3c09f00ca011477753e585da3d64217832e9d87006c76153e3867e0d0c12850a980aa42a47bb53e1804605ea9efc06f1f694f76038886d039e3ed29edc6d70db201c425851ed8aca47b44f453d985da074406053d793d23dac83b446988d20a541994f9582923e529eac46f065d4f4e28a85111bb14f4625d84b518954f3e36b84b0a79b146c8f25399a7324d529e5cc2f1dce30fa9e4c5130ec94f1e095826901114f1661793af187d4f0e8888c78a7830a1c9d553bf836a05929dec345068205e242acb69096612d442a8d8ea777145493653b98186074c7da53b7896a14e2914c4b524514ec69d8866ca76b177410553b383624ec638585ca851b0a3404853af81b2066c02783590215428e2d190a2a53f019479d4ed18baa4a7a29eced10a794eb68d08206a7570d4c12553a98d963a52840cee321014e9e36c812707154e9636b8630a747119419747ff8ffe201a9d0d191100d4e7e9c7848ca65b0d641254e5d807e397273fc3951cfd438629090e0a207136c88150e583064392113c03d044d39be15a8e6e83830ac40e05033856240ca987c31326592a0e157930e87ab0f5454151eb8a2247aa8e7c4d1239d116e22d9266a32b01848ca539d8a261dc288ac1832229392e2728e4aa6fb00d49be52b780264ada35ac6b50d9d178e23d85e2a00f00f480344c18a121302992c3932649482628e9208a1d7014487551dd8a5e477289dc05122753926724848ca4d3013493452678a1a499a91ac3a52469472e36391ca9fc718ec7f1539b9c6605a29ccced109192f7e1718bdea72f139c31c53958236077a9c9c29101314e4641d864ca573195c2e55137808644da8f4c15323d144663a691188287010c79d81490326050c7a292b8a71f) (ReplayFast.packedGroup 6 0x3b9aa43c475290d4b9e73187e925cd521e8058edea8f7121434d86ab1dde2e7447ac6030bea23d24d2cf5f0082019404f867b28f6226428784ed1dde02b47d382ab134952161639480a90745c40ed8f1c9f031db407749ad89ce3d7a4d4c04100ca3e040cc8ef11ced26961348539134e203c31486231dd2268c4d489a506321f0c2f082d304b221740608835087a182c32c89aca9030694054547f845e3a7aa3ec77d251151ee0208065013e49f444c8eeea8f3202c9aa547789ce2562a3ac5750b3504b630293f4822f15740be85b080c70334031812d0af2045aa39c2d31ca54ff62738e92a36f002c00091b705454c2e4eb93fd199a144465881f1214149e60cd81789adb110c6b6427785624f448b383192616002c10b8277094a1e6c41a9278a8e317bc9e853fd8cf64ff4a37c511238a4edaa36c11b0715501e1ab921e9f130af47c453fd93ae4ff465b4171824205c24ebc065013e11fc4eb80411dde458a729c2b520e1275e72981f1280e32f4731911b13ad51ae01f85f505763922a03c52d00ca134c25686052236394c0f889d71cc6501c6634e538a5a11fc9f38e5309a249f2a34c1892521519e150883aa8cb15742444e539ca6446c66881f108ea32c433a943d1dbd3e0602280651f023eca9edc02b0491394e33d81f11ca64666407929c9ca719ec76e847f27ce0114268852d00ca12b425582b10c961bf41488617012e162488b885590aa3f5c217843d0e69215621d842d0e6907c60f888551c2e394c56e84b717e1394e25d84b515b1385e29693da90ab07c4259806510aa2c4c5e680411ebe024c0a8829116ba2ecc5aac03d0bea502c3f6900690ab1b6436b84b300ca12bc25a8b0b178a3d7c89b867b04d20a445aa8bab007a10562fa82f58576385c9e841f18966027c0f887ed1dba2154729919905ea2f2456d84b717de4a9423f807117e63bbc88e804b175d0bd68cc8e5310aa07c43f58e670fca1fb420a831505ea1e5ca2c84b7288a37caa2ccc5928a300fca05c5f524db0aec76e924127a10bd693682f4a12b060c01c8131019e42529e1c2bd1ed10bd617a84b727850bd6a2c82f4a78711d49e1526da4da12dc6eb9451250e505c05291df1aed49b68c88c74882b4664729885503e21fac73387e50fda1e5c76e841509664a9423a926d00e212cc29684ad254a502c88e944518f1502ea058df6a88b00e4158826f0bea37a220ac4b3254a11d420a926da222382a20ac52d096601c42568611254a12ac2bd8e3508ea502c6ed9287282e1d94052926d058e3c248ef81a506b210546d8540f8ba616ba20ac415036a060c1d78164a7a30ac432451999ca62154a0793e89ca712cc8cc8f5f10aa0a4413481f10fda1e5c7298bc9175e00fc2fa82bb1bd1466642a919919c2333c0f887ed1dba5114662803f0bea0aec9fc92418e861e5c6f4830920e1466603284b3013e11fc296919924fa0104777519989662154587940c90ab07c43f4880b097612d442a919927a251946305199a33221569208854a8cb19ec76849d78fd2202c4eb8cd11962518e33a8ed0a8c30b4c8ea49d78fd2202c3f68edd0cf63b4465d911d195d07c6242809f03e20df41b7837b0d361aac9208b0f17922e5ca308adb096e2fbc23f80711dde012c0248baf0c060a6c5ac815d04de17d409889d6a8c312cc03280411ebe024c0a8829116b24e045d752418966027c25d84b524822b1c55f8ab315aa19ec952847f00e22b7c777804b1da22b0ca018808a4831aac34d8485013e01949208b0900823d7c77782911752180c9f8c5f511494906032809f08fe4f9c777804115f62bb4579867b254a17d415d8b1727e2391a0f8d40f2482394c0f893e8a8ab37a48dfce130c99283633b91be8fc30d640d282b114191f661f7864b0fb221120f8c3150966121423a81f128aa1f8425b8e99007e511e2fa934b8a3243fea2391868fc3375c63a8dad1be600e40da826f230217d415d855d269635dc02485d3030643fc0d287e0a1ff06d487f878903e604ac082859b01ae036c2c050ff8efa1e4487f90f6a69704c477387830efe1e5c3a8934aa8ab0c54242847528aa12dc74c803f230217d415d85190aba15946178f7b068e517e10a87650f1e08daa2acdd718ea37cc01c826f230217d415d855d0ba615946bb804901b206647bd8105068e04ac11c878f0f2a1e5c3c98e690f161d5441f80810016459c9fc864d061616b40fd41f1862a11d40f8881328aa0bd425b8c4d187e06d43b28805102a1e149e585d303064a1c2d98165014a1bf41d7945d858e0d640d2841485eb204c23a8dd718ea36b40da82f50f8a1d944028d770f1220543c285d303064a1c2d9816503ee029437e83af087e0b1c1ac840ea8ab516425b8c4d18f219dca209455185d516e00780f2a8b3375c70f8677229235dca2ad1df278b029415e8ef6a3bf066402582c70151452623a85d30aca06348a485b083e30c5423a81f128a212dc6268c3f0a320ac43b28771100a477c40a87430f0a0b1c9e284870ba6514e0c185b0a8a3012c23a8dd718ea36b415881b505ea35dc8ef82c7034a0d6497484f30306279ca24811b03b619f44235449820e040c2ae80cb2229477e05280c728410bd601c85650ef507c618a847503e20bd425b8c4d0a320ac48c894410ee2201440a8c2f0e861e1494380a5058e))) (q (ReplayFast.packedGroup 6 0x14b49ab84cf1bee12b433b8e4f05b6147c302884e80b711d402d874b01a21d348ae911101a503460ce92e909e24ef427682b1058e00e48ae8b5d05aa17bc85480d104fe0a3c7d98175019205dc06e843307150b562468e490fca19dc069d1911af64d5c6bb40d1833a4ba427893bd058e012c76193ab049a3f2c0ba405b807206d402d874f0eaa1d4c797877d0fce3ba43c58ee72512122c24685d3030616cc5ab8b5b01a2034c2b185f103e607dc37f86470c82200c09984411f7e1d0416a831880b706d401c915d0ba6060c5ab8b5b22c2158c2af8bb1026604bc7df80850012016c3da92889f7f00e40c191610abe158c8ae8b5b16ae174c0da826d0f6a4a249df800f1f7e12343f687eb0e861e2c0fb830722cd3efe2f883b48f6b1dfc71a87e90f0e205424681f70b6617c422086ff0f692ec60c1808303e60024a3e8788975b00e49e28fbf010a020c134812b2971287e01c8dbb24fa398a3a5d1451a8d059e8c982b1007212342f8848b0abe158c8a28d5d03062ec45d6808501063d34139826d025e032c1da81670f061d0c15291db05ae0c24a28867d0e96287aa5cc1a506b250ec015921e9f1f46347c754b78a361d928c9c0391cc617d415d826f0fde39743ab9192a28b00e409889e90aca06348a2547786b206940258107021604ac015808904d250ea9e2c48d091617bc2ae94769d1327a474490948fc34f143f091c30fc952be00582a68fc3318c3f093c5a78a147c63c53c5a6ae146463a47e1989a4f14731803d185e316423a87e10eca30fc40a91df296d1f860c1803d185e316423a9421014a0b1c3f053c59cc63164626848d091617bc2ae94af18f219dc8ae8c2f28ee4f12a5ac0a529630af43818a0ca95f1234245855d0bde398c62c8c4d26ae31d48ae9191185e2054a3b94b68fb352b4a578ce50a3e52b4a578ce508ea275ca5682771972333c60494af03e2339433b946b198a00e423a848d091617bc2ae94b1193a174c3ec94b523062a02a5bd287014952d602e87c519c2208ca59c4cf25c952c60f889e89503020c042812b04d22a023ecc34706b2029415e84430e06063c3ec54afa95a52bc28c94b0a95f52b4a5787e526ae464467054af88ea460ca5754b1a6ae3382a57c1f1295a09dc60480390916157424685ef1cc633146678cb922ba3274a578083010a04ac1348a81068e0d6405282b108861c0c8fad287031e47d41f754af80aa01748a08ce0a94b5294042549f8bde527aa56c1f11d0552ae33a85f5056a3922a54c67517553a0e2898e82a38b4e3c7314e83a38a45aa415c82b04ae04cc741515983124562900c9e90aca063490087ea8def1bdc1e154a788ea444440354a584d2527a0c0c18129470ec49df54a1830a3db2a4fc67d0c6152760d885caa93709bc74f528d8cf60af4946549988ea4442a4bc269049d52160259484952b3b749ce4a8995123a7c54a54958c2612c2791c7031e4551de02582c728ed524622182db055e0c6aa3bc1a506b251ce085802b04a14fce072873aa20b066488252e7a8e6475292cc6751eb714545d5d00b0a712e7e2ff8f5a970711d4805885096db110c4ab4b4b8cf651aa4d4c52d24b123d6296920704ca3a921c4c5110f8909de0f888f504ee2c4c5e694831f562eca13bc8f503e226a413b8b8307122f4433a8b4b25ce2e7a5a5c38707060be45c180411ec213b405692eb05563bdc5dc43898082478484b82d303622d2c1c4879f173d2d2e36a869d0d2a0e0c1bb8bb908e2524415b8ef717050e2616380a9034a06745a593d716d909de13b869f070e0e0c1c48bab0082019404f82f9043e1d1c7b080c109ee4fca5d5c2f90082019404f87471ec2030427684f7015a076c0b5823b135909de8f082d30ca219ec70b807928ee09dc288946b175509de33d85391012203c4038ecb0f421f9c77487f11cc609dc5d554779c2e525406382c7056251daa4ac67b2927471429c54918ce6523e3848732935323d40f88aff1c2e2c2c288867b276e20243f38e6315ee3b2c36b93d10bde0a444d2c4e70c6923d60f88475134a23d466789a91c16520c6f094899cc6275e88887e49353478416989a90f3e37824d4d09700ca26a408d8ec6935337144d4915d1ac923d64d281f113ae23d4a4194510cee51ac6dd94510cee51ac032915d226e3572a28cfab1bed510e9488db0a81749b43f6479f8f3e394a93ed40b0fd923d6297948309ce01040328485013e49f434d86ab1dde23d45d7543d8e1619c2a03c14f280d5036002848aa61742aca1449d7934a275c66281f11f57398ca2887ec93af269458789d709a250324ebc9a519c232e40328ec702a2510a4d2c1f113ae4c2c4d28fab291250f46d954898082398c01f85f50fda1d0ca448dc70cea392415582bf015202b46df84ed033a069478e8d7f1a9a06c49eb5489a8e64782a1ed483261548fea1e8534a2a30e048a84fab8cf626947d58151290652249e9867b247e1f9c73189e91a9552362fa8e5ca91710bc2018470a91314bc8f0917105a6031488b93fb16fd520e27382911ebd3eae02080651f5526a62979097018a26a4a41548787be3a7aa3dc5f51c9149fe10982a2a4f703740184f6b867e0d0c12749a58082019404f84e7226e3d7c0498291028e2694a3d927f24f6143c276852f015a50dca4386751bc6359c6ce8e631ed6) (q (ReplayFast.packedGroup 6 0x2b6c56e8c63185e3b8c8d0819f05624d5c63a85192096001410a816718b10b9e062852f039e07447b08e6d15b62b746178023210246840cf810502063f0c2ae87ad06aa31648c082a1842202943f585cf03121c0c7944267801e412a0b3d48506ae02940838189076215741509242810f118402c8ccf04ce0b9c169816719ca147c0438f8b27de30220b3c2e705a6005c23a82b126ae33840b385191812412c022821519890b9e00b80c1002e06c40e58cab1cda143c2978ce51f16331402793d71939099e2308059199e158c60482e719ca099c169808684e7275c4f440878a3e19dc01c8b0d162211d43b291db0f8e1f14801874d0fca33843fa88490c12181c245848d00ba4f3432f855d0be615d42bb85790e1e1c3434985990f9204ac139808684cf01642308ccf0ac630241738ce50072099c06080230a3e19dc23a876510761f94245855d278627a40528c9d03423af2133c461199e01642b18c0900720b9c672851f23aa338433b946b198a2c4c587847503a2073c1298765231a1f943f9848b279a49dc2ae85750c0a477c0378266a3bf07448d08598a3b7147c03884752006181414651ad832e140c0bb514f8cee27a473993c282cf4774589852f161e0314840838d00722c345888475018639b40d881cb05a614641588cab0eca1f1482588050fca1fcc0078219042e1e1424691e502d217cc2bb816685cf118402c856318124d5c670851900ba00e423a87650f8a1d343f287f30106122c17391e49e030614948446180b211d42308e83096612ec25a8f01235a005c0208c61051a4d5c8a791d4a35b3ae463080710a5a4d5c8ea84ad229f319428982d30c0a19d48014f01a29e12d425d84b3235a005c020804b0a263c0463b8f8b18ad46de50f91ef20ed46b68a784b5097612cc9888eb90a2646b40388f018a5a21b48ea84ad03a23c028d6c67b08ea31dc61e85d1242e3e2c41d881518ae4f0c50f8c69290a30b28a7c4bb096a19ec29784b3229e005c020804b1cda0b4c9fd935718ad453e2898eb926224d5c61e91ad229d193e77a864ea35b19ec23a9187273a17d476e8c5727865214634514f8ba211d46168a1f27922052854c0411d713f2e33a947a933f15944cf4fbf8aba4a027adc19f01513d4e2768ee301853cee2e88f1393d23e6c50f4ea5836221b25d8c1b10b912eb68a7886c96b7005c00d81cb032a4d6a540c19f15012d5e0cf82109503030c01181030742081a50fc565030e16c247ac675247d206e33a84751eb5200e03888f523a9108e33d84228fc3144c5d547d9858e4aaa3dfd3a125391ee63e287f28f6b17d48c347ad818a4774297833f074242023aac2bd0e06193a3a9c2db20991d2e1aa83ac8e83163410845f18082158e2738eb888c3016474184b3097612d42308aff15f6300466680650a5a12b4436861703a2073c29ecfa71c6e0262230c4bb096a19ec23084b3283a121425982fd00ca055c79d8ec71936330c2fa82bb040111862598485254a12cc17e8b0b1612055c23042e78aba0b9a230d2df2169108e2899492876b41ac73143b38e0646b21a8c703031216ca173c57502561662146c52d1d4909de155864a844715d42cc41f9a01645aa0f8d38f13d1059e2bc83b482ab4dc44f440dd808a0554146405b8ba214f202cc1f104ee52b43ec87e100b6371406e8de11cc617d43f68edd00b20afc381864c80b3398c3f5876d0fda1d0c3cb87e50bea2f1c5e5803908ea059c15a82151bd2394c06982a71cbe09ac13884210dfe1c0419c87cd0f7a0db41a780cd025e01640c6822282cf02940598e891aca069473282ab1cc61fb43a187970fca17d401c8475042a37a4729876501a60a9c72f826b04e2147c35f83b3069e0b9c3d687be81bb016c6e287e108ea45746b281671b36477c0529287102a44448c880dc82cf45746b2818302ce029494388151c6a528a0b3c1b50ba6012c01c81a5278a0d64a2487ef02561d5c5d840dd9c164d5c70340d3891a0346739864c80b71f8402d8a1f01ba355406980a50e060af401c847501a220ec3a693c30c9a19dc2f78ddb26ae375c063805d0f8a1fcc25286052949034e01c80d3278903764f480d38fca034623a91112322376c9ab8dd680b71f8401c919300b6034c06880a5057a110c943818f0e063d5c40e9161036a1f5c2ae8d9120c20fba068d19301a21d3423a80dc81a30694024919308ea03440b38d9101b23d343f280dda222464406e41678072020c09581b502ce060c3f291611c6a1574789928881bb51449ab8df281a7016c3f080d3014a03743f0805b01a6029422182bd007211d4943818f0e0645847ab8ef7103a205440c855d03623b743a187d70eca1fa432683ef018e17bc1a38fd715020b4c8db41718886035e2e99287031e206a069c039278a2eb43f587ef00aa002402e878b1cce1d5ca3b855d222a477ca3b855d034a4ba40248ef109da0b1c1ac8b791b5a174ca0786fd28ba105c215843f08c2034c095921f2972035c0b8838b04b60322069c1a525d213b404481f904d206c4a1d80c904364d5c17c405b8fc2016c05280d301bb1d3c797928681a7110c15e9193007245745ab8b5b0ba64a1c0c78703103a207c8b087d70f1a158c1f783ed255207ec21181b902660d443dc92631ea63a3a02dd19300b645746ae40d18562002c02a805d1be6) (ReplayFast.packedGroup 6 0x64c7e153c185824f0292ec39d24b9510e252884d101e4d22714c5f501a5080e34684e51c52026c1018546a8771a041964b7d96f62df41c554198bea0802758c4131d62103278fc7430f2e17d478f540f85820caaa06c7eb0eda03d29f9c6030c6927f61a589fca21f1b2c88753ef89d64fa673385b4a78f01ac25753c5825603d27a2cf451fe541ce02b9072a7571b5433453a18b9e08429b2c02b003a042a7e1c0d91f853c7e7298f1f1bd14d6e0a4809a88d30b3c234532d85a60ca2988c2c12659476e23191da8b870a242e152df8daa1cda93ec211023608327d5c68b0a56184c93e92211f56388a96dc1c91c454aae33a864aa55319d4324527d8d163f02931c7370e72490e374843b0e3548f6851817aa3f314843b251e3a3c614e28efc4d325b5476e1608332a29f3e143618638a0d317fc363824a9f83184c31b4fab85de1c5c3344f858c7218dc2f286029edf184c3184f298bea193278fc269262d177e34585df1edd3c4e27b84ef0a893c4603884aa8da31a24939465b8da21b4c32d4ebd8aca30c22f1c3592831086610c85e29d7301940434e3b8cea39225bcc5f51b75037603280dd21692d6e2738086962305447634b0d8e161cd2540c5dd0e6d200e2b291f88fb3119c0cb820a8f934fcc04147ad89060874018470f8b02166a386c33f0211182613492468be70d2c54245bf90e21c421a9c3530759129628a865c88c3056c9d3445f8b3e4f1c31c4315879a0c6a173c3a107150826148863883a30a449234087808a38ea02cc05903a2021c259846121520824173941d06290b9e1048059010e12cc0e890a902ce11841738c3f096e50746d642e78412016404384b303a242a4230847505ce12dca0e8e1f08be50246f9848f80961f6222fc0a5018e51a2173cc790cee502415882db18b2012c3ec80a507620624a3393c28413016404384b303a242a40b3846105ce08249ab831485cf30fc25b93571b59082602c81d105ce118404384b3215203148ee852f041221b40618f5900da0b4c22f84b71be651149ac8e5288bf2b7456d8f84841301640e882e708c2021c25990a9018a477429781b1039e08240d1848f096e4d5c5f78bf10716468422f85dd0421123e62c8add15b6516401f85f5210246843f6848f044e1574617835786aa041a173c46100b2074423a804b0fb20294104886d03120b9a104c4750362029415e81892522031ca308f2683a3021c230805903a2333c672867708ea0824662942322390826259820927d201c429691db05ab0b4c7364209808a3ae20e8c52f08c22c4c5878087096601640e881571e3e477404c81cf1f4d07469ab93e882cf2d6c988408788c20164043816703a2082400b804b16b6030c6c88d9b0a5e398c2fa82bb1b621fb476e8e46841307440b38059010e11849888d9b05aa36c433b946b1b221f64052914f1a8e177410442d583a20164043931108c2059c5ba8b7920d10746043816708c211d40e8801700960124061850f0a5e0b548dd85f283a301640b3886d08c207441ab84a508ea37847058e071cc652dc3f244a588ea514433b946b1be60b6c158851b231a283442486fd0e06197c052870b0bba3c421abc1d100b2021c0b3886d08c211d43ec80a5031202941738e0b1c0e146c94842e7814a031c94841d180b2021c0b384610a5e425c061802303a20b9c252814d033e02a4103810307fe0b22173c47527ae3c4c4f485bf20d5074602c808702ce14bc061806d018a4774436846108ea1f6405281890e064a4430480c705ce2f346b291a115020e2a0b3c059010e11840e581671b360744020804b187e464c6c841d1839611d40e88db10cee147ca358d910fb252d20e8c1cb16ea2de40e781d1018a3b8c1ab8fab1b210d5e0628b7516f21f6405282b10e0618246a3819f26ca3f0c1ab8c3f005600e406985ef04a6093a304c47513d206447ce906a82cf06c4043846102ce0104025804927ae12962528c2e85ab11d4386416780b206c4043846108ea059c9eb82d50c121c366f094891c1518260d893d70be6067c05482ab08ea514428f911105b628343f2915f209616b4a0645f39aba50246bd42d588ea1f6405281890e060b540cf80a9055617cc705851f252117ce0e584750be6200c40945f3941a510a16acd651af60af4150c51f1419059e0d88059010e118429780c527ae059c01c82a105a60b9c16a84a51cf6067c27980a9059217cc9138bcd176619cc9fd45f383a206c477191a106aa117c08181070422032c2ae85cf09161f943f58e351cce05a42d783af0dfa1042252cd652326357216ac1b127ae0b9c15082d308ea0b5470b8bcd16ba2fc4a428519056202940c4915e85cf0d142f942d585420b4c0b38039018a073c0e881b11dc6468416a819f290a0d5c1738107014a032c2ae8189247a122a16ad3d708ea35949ab8253056235dc16a85190bde457c9d5818901490a860b3803903624f5c062852f03a2475473680230be618242528ee323421c340cf8105020615743d683550542122a386c03908ea35946bb94471ab9182636b86d516ba19c42798e7a8be70cfc5ac8599829a15e60cf8102894b14bc73680550046475406281cf03a211d477191a105ce35dc28c87c50fe612943028d6500720ac4129949f05a90b9e0cf8fc082cf06c49eb80c503a211d417382d30be2))))) (q (q (q (ReplayFast.packedGroup 6 0x54d633a8bfd0a36300c15f87032556541e76e9434a7c3026c60450cd842a394c15382d3075e4f840644af795ee146c866805d0da212e464c8cb5026246ac04150cd813630127fac05d19ba19d48608dfd25253c7e7fa862e96f30ec46d446d1aa0e1b44a5d84771b7654d466246d1aa8e146c5bc90cd0a5254fc15a86d11e3d552606c92789e3f398c3f685f5007e026c72480d30ce61c0c60184651e3d2de6aa3950716f2552402485472a97029423b9530aa93146c04d90cd1811551ea8395472976374aaa3d4bb2a8d550eaa18c66aa8f11dca9a8cdcaa8b017434585950b3e15d409584a7010218141348636aa87508461d55358092151c0529531831e54d2a83d5072a6252ec5bcc09b189a12dc5bc5531a97654c2aa0d4271b2154c604d9441185e12dca9850cd896e398c3f287f124ee0ad473187ed1dba17d4866879eaa0f541c6e985292a7e32d2a83d4bb2a0d54fe285953d89c21a363468542aa73411c83b46d189661b42a83c51b08ee026c6f78d7318e2017466e9507042a54e4162953d1f5e36a40ce80a9002e39b4169904aaa7b13b4057819d2a77509c6d45539831a54de05295358e0654baa99c39d04e94b4638185b696f3026c6268dbb16f24b42a98c09b1aba30bc2fa92d19cc61fb43f2879f056a3b743f890cd25a154be88888151e7953363638364a9031f3419c53399ba64a2c65a5091856e3bda725c7030149026ea66809a88c3011c848409b80ca4d9c725809b08c22c1a725c09b00ca4ce404f8e4b2902549c5f5552d89664b92a95c199205d54a67098648aa27544c7734e4b8136019404f94812a4e392c5f1847f1dde01045824e4b8136027c0329527174a11dc28d8e4b00863bbc77884f71ec20b4c10a8b05015a0aac825552788fa011c7774e4b867e026c032809f174a2d447258be7160a01047778ef10cea13dc0568f61058a0c8c5e9834b11dd54960e580c32a4713e40bd4e4b8136019458280411c95548695b9420aa3f11dc33a935d1dbd545626e8ec0aa2750a4a88c7851051543e7fc8814aa1b011c26e950c909f213c838550da22e024aa84c2b5198152062309480aa0f0ad46f754df8076062c1a580eca9033ccca4054dd89da39b2a40c065052e139c04c809500365204345806502b6051c7da84f92a12445c17480c1065a0cc40ed840307e205e2a40c68b052e139c04c9509222e0ba4a6e4e41869608da57bcc99007633024d6c83d2551151e162948084070ad46f4409ba6da533499c8203013626b42308cc68137026c25982971ebd026e2428547096639045798af72a264754a6f809a935b3ccca838461040626b4a668cc4935b26b403294d5852e3a424d6c2030066011465786751dbe20243f394d509192556162832c8407080c230c2971359080ea87846104064ce467291c509662552230c4850a8e4ce4a878b172a1a12cca8a852d10da4754788809b05d20bb4230550daa1e4ce4a86550f9e6612142a3950ea8a300fc15a9450aa1f0a5ca8784b30132056c0a380652a2232e45898b0f193a3ed4296944119c154462fa951105a60ad47298f0f25515446a8785f50cea4754a8882b50401543ea55950e9f9700fc7e554ab807e52aa575caeb15d20e2aa8ec0452995546e28f9426aa33139c31b5147807e451c838551781ea1e563b68794aa2b339425a8ce2aa27331425a8cc2aa23327425a8c9aaa1f32e48ae8c9caa1b32ec8ae8c9eaa170a5c8bc550980ca0bb4060842f0661541e242854789ca151aa23c1cb288d54160ab85dd20310eb61d683650d2e1b1c80e550382f605d40cb83bea5770fec0bc4547a5760ba42948e4126720a5c346809927e6151c7d185891e2154060078236a9ff1a2c31953f38dae1a5434f93f2a9bb0a5ca6e53d786b21032786c359009e4f5a3fdcf410ff60bbc78654fd880a0422a39c76d278b0a247bb824b1fe60d1c9e2510fa21e092213dc28704f60e2a770c1b31dc24a229ebc48d091617bc2ae9472a58f27a43f58e670eda15949eb80cf143e06c496380eea9f7446c6ed51d98a22476203dc231001201ec07654f586e653d2a7cc525106553de2ae926f89c249baa7ac37106013dbe7b7831f1fd553ce0a684cf20f153c606c819302f1215e42b8174a9cb06842318210a11f06d46824b37966a2cdc3574f4582923d14847410f8eb21fc4a7240d5821e0352839c52120e5538e91394e2a9df399c79e54ed8326040aa75c1b3251153a61d786fd0825438e021809521c60262a73c4e70c6553961f385bb22f5538e1c594c306625386218866ca5a7139c96954df85d20bb488b54dd859e0cb2a6dc06b27f9530e17594c28e1b0d1438654d989c6150aa6ac5ef29a9535e16094c8a9ab0a5c34593969fe3066c7f854d388a23acaa68c2d32945533e2328332a99b139c72054cb867e0d0c12454c988ca5112a63c68f24e5531636b8636a9870bbc1c554c1a23634729d2c06d085e4e92a56ce2306594e969d294aca97f117419854bd9c4618e2a5dc4e10da152d6169866ca95b093c173c33f05cd52967339286a9471a2ca2e549f8d1618c2a47c2c128b950be037942ea91317bca3dc4cf28cf1a2c31c545d88ca0caa9d1c68b2745516608d815ca8a317d472993591bd1512634a869d0daa523aa23c197040d16962d28506a10f11bc3459086a88b0a2c34583329f87) (q (ReplayFast.packedGroup 6 0x175476886610e161a2c73a87330e6e3c242c481af19a6062c4e746d18cea145425d8039295614e440487e7091a17bca4486d11925522601c84bb0cea145429c88090fce202c3a88131011209a4a44848ca8f70ad432453e1993a452466e51af9f660e2c17680c8a33339d484246d1851651ea02dc09b08ee016c4eb91af0092151c3688c4d296e311a368d1af00b6462436847ad8bde04dc42546d18da212e48d7805b0092151c4eb87ad2332527c6e494ab1b69466633a8edd23311eb636884b9235e016c024854713ae11dc24e86510dba0b0c276951f0f5a17bc15b8dc900724f84246551f88ee016c8d780490da20b0c36e84ed093a1944aa787ac8da346bc02d80490a8e275c28d84770da2029477c817d03324a446c351af8136275c5fe9435235d519623b81f8a7c3485c3f251af9972275e02d851b08ee026c4eb93e10092151c8d7952b28ca15bc93484b32a3d51960529421187d46be9f0805b13ae519402485470a3611dc04d91af096a550caa68c552a0f066477c5465a7c2016c024854713ae146c23b809b0da2029477c9421033230fa9f0c9d700b651949f0851b013637a43008bff056a19d46f485ef2a0e1922a32c9d7093a026c17e89d72a3e4f825c1c5ef28c9275e5c1805b2312146c23b89d7097246ba9ffc67527fd275e5c1805b0092151c4eb851b08ee029436894211df206646d4554b8c0237a2aa3c675269d37a6028856f09b612625c1cb831bd1551602782c105160d64aa9549d88ee1f126f4c9d700b6552caa386d10a3611dc662876500a2136c2b784990bf217bc87584ed006e0ad48c688230fe61d3c589851b093a194441d878f0c9a19246f486fd0ce609a423295452aaa3e8c39985cf1c4a01bc385949d01915556028856f09b6126431b85ef04d2080aaa9c10b00564a9aaa3ccdd2a770a2c3009310aa6f0a2caa350898092151a4ebd0892a6e121402d86d1007212dc23b828b262217bc4eb848caa6f4224aa550ad896e4282844c4b70a36428273fc28b29952e561d88155a08e4efa073c7e52159016e0aa805b172a039c04d8e7f1886085415a9089058a39c462484b51f9542266218c230076311c1a595370bde17d48448c48aa6f4aa4709ce13046d3a861628e709707146c25c95371e492d1625a915c82ab016c5ca80e7013619d40aa953b09722e0c5a28c2b1ce20ad41628ef718512d16073805b172a19d404d81552a7612e45c184b32aa60b14738818d056a2d140ce8ea0aaa711dc04d954d1ce2554642582ab2a9f17bca11d4232551553633a8c67056a3bdaa9dd51f172954de8c68808a99317bc844518d88ee4632750c68b14152e0e04d8c551ce20aac1628ef718a5055625a8155170652ac6124b838cea146c5c14155896a19d428d8154973301744288dfd21812d1628d8477284e30ea139c46b0e71016e5cc80e726fe0b0c77c8b9500b6354425a8ea10136308c9bf8d5100721b745a282c300960a2ca6584ed1df206746a78703056e034c2f78f77049651141d093b880b7039c5cc937f172a11dc04d805b189212d4139405b972a039c1618b9926fe11dc02d94b729923722a5bc703056e508c955405b8cea12e402d89e8a93f1c0c15b92aa9733039c9bf8b9501362e6473f851b08ee517c6154e7fa86a2e525ccc0e71df24dfc1618b9501362e6473f84b51d4219d40ce909118cd39fe0738b9505862e6477c851b0cea39fc750d4c9035139fe9bf8ef9013606748488c6702ab175c0aa47ad85161eb25ccc05d15ef12e457b4b95a93e3a84073851b08ee026c6aa8c4d172a2e646dd805d006a1b4410a902f1ce205f415582c5014a0d2c38194b72096409c3c787d1019a08c473f83eea93f3a8407384770da240bc738817d058a54da99cc55d1e3f136c9344ea181ce4dfc161804b0136527c2ff953b1e3e4ce462684b71d4227a2a9dd49f0bfe17bc073937f0586012c04d8d73185e12dc01c953a9e3f039c9bf8ef9288205f423b8f1f2a5e0674725553b891a3a863f6874305161a2ca649445065a029475082d30492084c15b82a2a93f039c161804b05161b74276849d0ca21eb604f8f771d861eb47368e25293d3c7e28d84772a75039e78f8c9d0136302465c80e720be3372073d1bd01cd551e3009466aa6b0a2ca334ff58c0a527a78fcff51e3e146ca7fc47728bf402c8f54f1f9e3e3fd60738ff5013646f46024ff5a8be039c25c91bd1fea3262a3cc4db28cd517e04d8bfd286b12e49aec47726ba4d228dec28b23731a2c8d5c60109b618e2073c0e72356331404d84b517fe324c657805d15ed46ae07384850da2039c25a94aa95ef2bdc860514b80ba12d4404880710161f9c3f88751091a4dcc8dc80849e3f324425a851b23792bde3a8947881cf039c662809b17fe12e402e8c93195e04c401a91ab0105039e57b8f1f01ce00dc15a914aa35712e428d91aaa29712e433a9349269e4b0440385ef04d21fc49b9860509b653fa073ccb91e3e00dc02e8af7193a0ad4073855d031a11dc8a540e78d16136c28d8477286a17bc0c6851b08ee4444a2f9027102a039c8835435961e2c4c24984990c7213b400b8283052a030c7d9942719553c7e57b93e101362ff4a9a82b50bae19d428d94350a6a203c26d8f1ea86b19d428d84b3286a3c7e33a8edd109a4aac95486fd0bde11943458f1f0e65) (ReplayFast.packedGroup 6 0xdec1bc836f06fa11dc4eb8be128422df2414c37906fa076c04d836f02ba20a455d8abd1dce033c3c09115101a15749aa886d135d20a604d837d06de05741bc81db0a62242c4148fdf10da45ac404880b0efa1d4449c8b5f13ae2d4a49cd0c11dce01745b9490b8baa144c48587891012208c9aa84b3097224e40da8ae892170dec1bc836f06fa1df45758ee715cd21e62ea85130cc2026c1b7837d121645ac404880b10223cbc3a8878d215a05748ae887915ce430471f805d036221b458448799e5e457404f8f2f202e21e4026951e90f32d4409888790f89547e23e902f1dde067402a90c1250e2d328aec09b15762acc8ae818d159e4ce488350ad8cc2242c8b588090a2642b4797809b250e1f1423a951f156542b6330890b22d620247978513226a42b4943951f293a2c22a8fc0492a56151c5e950ad8cc2242c289913522d620243f3833f250215747bd90ad161144d68b58807013e0d0c1a2847f00e200c40288049160a11d426792a522222c5a485c09f0a620d0c1a284b3121644d425c84bb2a3e11fc038803100a20124952828d17d5547e19f8be30ade3dec58451359216026c19f8345226a2b5425a8acf00a215bc6f4810b0bde18040cd8ac321f62b2a89ac09f06860d1423f807100620124559490b89661754289809b013e0dbc1a1837d068a0574a8f882915760634485847f00e24b940188823009a3cbca0b8ace9217026c2ea851315aa11dc89a89ae905312cc2ea8513067e12e425d882916a62f8c098937f1ce2242c5d482c506962f52414c09f06860d1423f807125ca21b40188829036201343c68e3f16a1547e259809b0a622acc25c8b09254a0a3458b49af89661ab41be870e9273172471f857524ae2d4a330cafb12722e04440951f158e010482c8bc10cc22d240329527168a2eea49ccb811102547c563804120b22f043308b49127226bc2e7837906fa2ca40ef81bd00c245ec3ad8f2f2a62436407585b0aa630d041a2817d02fe05cc5b5505986860d1423f9058aa3f19845a48b8111020d0c1a281312a3e12e425d8bc1177611fc57d804d00620154038818d22722ca2a8fd15d17762bec23e8131006a22041a18345009a00c402a8083271b1d449c6466197022204330847f2a3e3bbc0248afaaa3f2e044408661277e2b1c28989af0b9e01540388b29218a1d6440391fd177643ac2868afaa77f11fc1a1834500864162330cbc10cc212e425a8ac7177615bc4bf466197020cfc1a28661158e010c8b5897f02a220242ae81031e5e05f4883466192722e04298833f22d6547c4048afb16523cbc3be8661176e063c79e910707a615749df8f7b16d5547e1a08fd115f606c40d993ed16d52606032952692ff010c0a8870c92730cfc4d7893913022d244bf8f7b15f525fe19f858d0ade25fc5dd84b509762f0456394a780d63b024c0cb8111021a6c35680e3031a529c0988ac7130215742b9952700aa01948958b28930324e45c0888106f20df41a0833f068a26042b28bbb2a4e011c26e8065092a077c278817aa94f2e040c680e30b9e22041b7837d067e242c2c7815d130215945dd952700aa019486c8b2892732e041bc837d067e2dac0ed81b5127126be57d89af176e0de41b7847117020d0419f85d7131e260c1e38996936f0d0419f892312420f1c49249af97021aac34d85d7135e0694a42902f173a180c5dd85f5136d26be5c085d70d361ab45a494a72a3e2eec2b98565135d547e5c0888106860d1423e902f009a00c40ce805516d6033c0328b290a2e4392a53cb4917020dbc1be8ac702ba04c44884661834a3d3c2b780591775173608283a502150a3614685cd0cea198402d8ed110123cbc765946319b64a1c66a953b198637a42f782b52551518e33a9439a94e3b42788c18328710a362e694630baa0a325d8c00d242d0a3628a88070ffa14b42678f110aea19d4407884d00e20a343028bb0a96f4a1c580549f856a466a368ce2328cd173602d8ce10cc21b442e6547d8f0e07ca968c83b102a19242d885ef0aba126293cce351f630adc7d846d180a201c4296847f013e15bc26184991e2212b428f85ef0bca15d493c8cab01b200c413086010da2331487d80a4a4f3174c0da930b28520044a3e8822a35f03641dd9278a1f74a1c38182bf1f5117362e686609f47063c96845cd99ba11d458780710a5a385c14684cf0c2e3c4428f85750afe173465591af02a60a547d180a508ba1d2a7d1ccdd08ea54c22e6cb0f036a4c2c3e285cf104617343458e7521f51b46a9d821e8cc3016c04d949f180e527c02d86611f46326c33a8ed110121df47738ca910221e3440587511e5e175401a8131161619440c691071e7a38fc0fd855d0dfa06c421f84db0d161b4439984ed09f210dc24a801b02f5527e7d1866100e214b433a851509863c4425685750c0a1754768880f100e21343fe8bb1894a0b4c5d88fd69f47026c7d18c08a91311943994fa39f4632729f0c1b101853e8e0c681310cc2016c670852d098a3c442e985750a3e3a944e7c1f30b921ff43c346d18d16030c02a806f010209a47d14661a7c2026c3308c0501362fe433a8ed110123cbca0b4661a7c2016c3308cdb0ede326a330c6d1193219d428a86610a7220244058751218200343e24661960a04c4038852d1c2e14542598f11095a185c308857f0af6))) (q (ReplayFast.packedGroup 6 0xac433d81c1269e12e42f78b9924ce15bc5a64b3785b225c2550c11503820c0c1bc836f08e21a9c34d899d88861c241a0833f12fa26341e9899c95372b7c1378bb4863b0b6449e42b9928608b44be41c1970a0454181837906de11c458f805505722dfc33d8aa1157e0c745c780711646145c591830306f60de419f82f703820b644b883c712d90c7615e867b009a0d0c1a0833f269e471c2f78809101e212c1278ecb1dd209a4316864b063a0f7c1e68a9a9543045423e93e716463e4c5c7851710c61d64403853913af12cc790490b8bde4dda15ccb1f022a19ec15c8aa100ca01c455f934d171d0ae608a8b85057219ec381864b107e1e4c817817d23122d0c1a5890b001e00ec11b49a38ade3d3a485c34b00760ae4026850d0c9220fc3b5879301e6416c2ae826f24d2137c55f4661957a2aec1d8834b1531151e709864c837717bc7a841158cc204542a381bb13ae2b8c14b87ab164e1aac356869b0d4e411c59b84e70132242c5988603096a17d44d1490b8d4e39c482e82c50b1e3a0459685d71215411e5718f93813a42b258fc09d08fa013477749d783762b8c73f8b2715723e4c25984bb09722cc459a850d24d244ec2ae8b1d0bae06349c281bb157212e459a8ae309762cc4286913b163a04c4259818d24d2157473f8b27006e03bc07a80cf06962c7c4eb819d16593e4e55c809d06f60d0c1be834526aa202440587e70ea2398c598847d009a00c402a80772182131458e8e418ade49a25bec4650e1128be3ac8f9321891c3e14b946683771aac34d870f013a06ec517804120b21eac869805500c2549c7778ba90c064fc45f147ab85861eaa517cb7d0e1e275c0dd809d06860d145178199033a434c02a806100ae2b5455d8acb08fe00c4026804b01462b3c4cf8ac2945f2df43878a2f0375275e5438abd205e2dc43b784bb13ad06ee3878b7d0a2e1e1c4038815037639045438abd0bae47f48178b709c8305f428b85d7267e12cc7208abd23fa2dc488492689c834cfc25985d702fa06640ce8e411ffa49a2720c5d70a2e39045a891fd157539062eb8e41037a38fc5674e418bae1dbc2b28fa3159506ee403870f013a2df4353869b008241648238a8702fa06640ce8709037639045a991eb16a139062eb88150f0e145c19f8e41037a2f4c0f987031f4603ac4c54e418bae483c2b28fa317a906ee26e92690aba0a5c04c812b0b1e06ea4c7c2150b6f00ec72041bb902a201c3c3851706820cfc2eb92ef03e616dc4a381fb1306263c4de81bb079a4c3a823c09d008241645b991eb16e23efe2868e71205e07f4556c2c5035128be28b8759037a02748bd8fe916e642b455e470f96fa2ba45568a8702fa02842eb8a2f0eb61d7c3ac8f2f0f1607cc3878ab302622b9c0cd94b6945f145c355869b06f21ab41be917b01723fa4584805515664efc82c952715ce0114582857315e6180c2fa856503be28ba5bec51703663efc0c18f8715662df4387c5d70d5a0df43c38807102a07cc99f92950b6204ac2598b170aba446c3874fbf86f20df40af81d70366145c7df80cf21ca4a240069046a15b010482c4fbf813a06cc28b8343068a3efc0208885110600c402a80b9213f1d6c28b87c49f7f3efc7c38aba9f7f06cc28b80490bae060c5be8787102a07cc2d8812b0aba1c327c3c51703663fa43ad805721ca00443e24e7f8586012c73f4f2d80ae438272ec80725292df63ac8e351dc12ab60de8ae2950f0de41be8341068a077c0b949d78bae00e458f8b3f267e4994024880902561f9c7df870c935706f47e8497fa18a1d64403933e8a8f04543308aed13ae2e244bf8abf0976151c0f88b42933f1aac34d833f04420d2c15f85f50c062a1a2a3c04913ae2e244bf8abf09760274353869b06f60df42a38b850e121c0c45889ab1dde133c03b497f8d4e0d0419f83450082267c0a8897f0a8e040c7408b8503321c0c7968b62933f2e2404e804120b22e3c25a869b0d5a2d0c2738573133d2a8623e809d009a3bbc1bd837d0bde212c26f84c500ed275e23e809d009a3bbc1bd837d13ae01dc261884b0bde49a42ae850d22762d0c4eb837d06de057455f8aa1077a05f45568b7d0c9a0ad47908b7e96fb210473385d10b6d2ab61a0833f0dfa1c0c5c28465081d2a8601a86a70d360cfc15582c505862e143848b7f0e060d2ca2a89e300fe2a824ebc50d0d4e1a6c19f81fd26fe39c45a18b7f058a2e1438489918e064b12414c343067e3e1a3d5c2892a3904563308829022a026c55f89d7171212ec04f853106860d145768fef1736016c5c7847f23aa00c4169804b0f3e2dfa08ac82915da20a4330853100e22e3c02d8b9b05e2144402a809b157e275c5c484bb155a02cc340811516fe0b0c84f4115807211d4355869b066a0d041108e63042a0ad42fa879f1cba180c3f28991084209ac13887f10e761eac08a91e493af026c55f809f0d4e1a6c23e8aed009a39c477782c500e22e145c784b909b61c2438189aa937f174494a47778eee2b3c25c8be28eef12ec3bb490b8e0626fa43cc34b076225ea414c66110f20de41be81db0a2614c4414890b13ae2c2423f809f06860d14038803100a2026c5598b05097644d24ebc5310a260de41be81db1052242c04d8ab3135f11dc2898939897207e2485c0491fbe21b42a3890b16e62f5415b95209217) (q (ReplayFast.packedGroup 6 0xd0419f82c512f11d5e3ac8757101602e492791fd036204ac2e79018931b0d041a2819502e525461a0834512a126061a583b1167d25f62ba812b203525e6231840c92e30f9c2dd853680f7002c03d4951832e05ca1dbcf310631097e1a0833f10f107061a083452a49045608a830304be0dec1bc82f9076e070408a83030a620164582896d056225424b6c09f130125460e0825f162e045433d83030a620edc02c8b0515da2acc8ea8b092a8e12e42f78b990d4337a4573425f838204541db852f04be47547368b0900ca144455984772016471a12fc1c1022a0ac433d83030a620edc02c8b0515da0d0419f82d312a2097c57982cb20e239a441d87af1e963e2418d86fd25da2c0212fc1c1022a0c0c29883b700b22c1423e809f06f20dbc350837d068a4f9c0298ab304be471c0388b0892a30ac41a1833f1012203c76587a11dd2192472983190bde2bcc1348053049d0ede0e08115076e0b6457143b7822a0ac408a830303820dec1bc82f7067e25b44a882cd078a0b2c1108e9f12f1023e16d83b6811b023c04680309287199431b49058072452a1dbc2d916790ae62eb91ec83af12d45a541c183ae3e4c0e08115060614c415c8905076e2e245c78937164523de3ac88070cf64eda1dbc531022a0c0c0e081d7057224147c9804112860edc4b8851111ee2f4c598867b057a110c16c81bd18d525c659a89478cf6145c9c348f786860cfc28888f7165a19ec9db8809101e3b2c77493d1251a17bca4b4943974a2ea45938937896a018449b43b780820d0c19f82c7076d2416020809d06de0d0419f80651de23bbc85f80ad09ee22544498f1d2916225c1e38059174a4bac5e942b98442075c7c980410382027408a830305722e245f1867b0a22241459880651de23bbc85f80ad09ee0b2478e819d03623c445b84905855a085416c81bd00c204ea15cc115060614c402c82b891ef12d44318759100e4d5215cc67b16964fec25a82d91669075e0e08115060614c40eb82b915862b3c02c867b15720c7616c93fa857304540e081d7060614c415c8ba5097601644a142b98382075c08a82b9063a0aac1b7837b06060a6c1be826f11ee2e24482815d034a3d3c2c785d7128d241619f8345120a04c45a8896f8092069408148f7842a09bc25d948c863b0dbc1bd81150606075c14d81c10d561a6c19f831d15860ab449d8953045a180c4b0431d86de0dec08a830303ae0a6c0e088f7174a12ec18e8943964e492449bc67b05b2465a47bc26f055a24ea15cc1150382075c15c830306de0dec14d88f7170a2f4c5d084bb04de25142eb9145128e2d342c980490b1a1c3247bc1150382075c15c836f06f60c0c14d8341067e23dc2218b7f04de24fc1e3894091ef04540e081d705720c0c1bc836f08e20dec14d8341067e25f44c6894307a20ec413789b716fe2e945b484bb033245145a342b986060de41b7847106f60a6c355869b067e2afc5618acb08860ae4301899891970f74525431d86de0dec08a830303ae0a6c0e0809d0a620d0c1be834500b22e245d28acf0cf60aec137803711964b045f18071006201240ae8b51026227520ebc11506060de41b781d708e20704353869b063a2e244ce8bd2863b0454181853106f60de402c82f706f60df404e804b063a3bbc08a83030a62016403b805506f20dbc0eb847111ee12ec55f8acb1572110c59b48f7822a0c0c298805906f20dbc23886ab0d4e24dc47b82d90c7e2c8c59684430cf619f44cd493786820cfc4b6896f12e20f1c90e8b2c91ef0b6416d8b3d0cfa3faa18ec11506060de41b781d708e207041bd847f09ee009c3bb831d055623dc17b893708fe0d0419f88951126225c44883c7060e0c2c5658bd500724b0249bcb3117c62b3c485c51704fa471a47bc115060614c402c8e6d17122f4c169867b1ad90c760e0809d00960d0c1a2803108fe1ddc08a833f04a20924314862b0cf623da0ebc04b067e0d0c163824904a2045431483c50442075a0f2c2b10a2e40da0ebc33f0cf6271474f898683830d0c19f804d0382075c163860104a1075e08a83030382143458f837b06f20df40f2806505ee2a840eb936f063a2dfc5938b6905b206cc49b431d83ca242c18e4aa1833a2a1a485c115163e01947c9805512162cd428b82d910b6268e7188e529217045428681bb0a22501218ecb1f03ca01947c9811512162d0c5c78b230076218c936876083cb070458f89a303ca0df41b7815d022a2dfc5a38ac3026219ec18e80711752242625c8b98863b0c0c1bd8379164e0bdc16c890883cb07044d1836f06f60454181829b163e0de40f28abf04de00dc33d92c1171e01c417b831d1645268e0d289a283cb079481744e98cf64b020f2c37d06de057408a837b06060a6c0e08e7115422c7c02a817d033a100c0f28abd15760854067803b0cf613a425984c51dbe2b54709c809071311dc1c444e98cf6175c026884b25a217bc39d84e9250924ce3c0907683cb0de41be826f128624140f281db12652a8608a82ab055a07041de81a5033a05f458f8b7f16d22d1c2eb8aa1267216c2550c055102a206471a8751257e2c9c032807115862ea44ebc4b92181070658f811503822a8433d89d71f26019404593871659275e08a8aa10cf62c7c02a83031ce20b247098bd500e22cb416c89d7232d384e08a8aa11596) (ReplayFast.packedGroup 6 0x319c15a85f5054631a48ea82d320e2451c73484b3107641242a1416b814a567c95a8c6908ee05aa9b7d4ad0a0d4ad6052959f256a319c23a816aa56b01c47f78c6d0cea4754169959f1ce24dfc1558c53109e18142628c6a8d1b14a428684d70d190a8e23b92b5014a567c0b5c7650fca20ec3e28809014a05ac63482a318a61b749bf82c309da319cace9228854731a40528303159a2b2c15a935f18ce143409b884b0bde4aa43248c6d0ce64dba0b5c4eb0f021dc43a1809f08fe01c443691d505a605ac15182b518a50a8e3b8874323aa0b4cad08c6700e23fbc63687650fca1f144248ef9094a19d43028c6b09664b544f485d71852067c623416b836241c41518c53001e084c77c804b006205f40b5816318715686738937f055641c4629559f8a2a144463692d718d156765668acb0cea4e1c636553f89ae142472a524f830e493a6d1c5d71b463c9211cc037010108ce11c80050465549e2719272a56b14a4a9f41818762060410a92b4a7d337941d88d8c8bcf179c10f4f75842a193478782a69c534fa44204a298762360a513d5271cc51aa601f8e288bd71a5c35186028b4b00bc10f86a90d4617ac2d245498a523dd42a44a2585c628a45128653144d566e10f911f0bce18baaccc7f7097d565e3288e24ab2b0dfc1b8829aa0df148483755939dbe2112ac8cedf103d563e28b9037267d56368bd901323b1562e0be83bc9cbb485c72e558980c225fa2b1c0430ac5561e16984a4ab0b55dc05b5511a0ee54442e45583a3222052802d00501dd56064d69294aaff01748d2557d856a4052abdc0611f5d55e604c809500d2445aa56c4f3295955de2d185a11ee53ac62aa855302f10c16116948684570954182822a952f0e8c991444b84b63ac21f4c33f07460e2a1b3c44f06ce112a1ebc3e907ae2a5a535c26f0cf229aa35cc4f909f61bea0eec6b903ba48b2521c41b0832290aabac2b5197955ce1e483e307b62a72ab8c06b098e011c83680950b0e18849e34e7d9cfa0162ab7d0c520263b42ab6c50d217d394601b826f1ca155ae02384c700d6025a938c50b24e142960da90a488db177423654d98a1653628b1cad522c550be13f942e80c706e4031477b806a1dea2acce170ab1116e0cc845aa6070ab49814979834625e2ab4c50b1c71415606c90549053014c414470d80861c328fdc96d23f53ae62728eb8a6530e749944b97822a2e5a78cc03f1e3144f601a913caacf04c489a5565832a481290dc0cf030e486a938c52524e231aaab1c7af063140ae2ae902aa5bb013404f816708fa14b40388559098612ac25683731096048c2f292dcaac3011c30082910932092c0808f0aaabf1c4c333555d88de3b52920c2ad248125f63008eda810725f4041555b80a205342b79008aab3015caabc2e324992d5e0a68b56a3bb053402490089d83134476050518a2e015c82891fc90b315d42ae885907cd0436336866705a618140864a2f8a4228ba859c099205242cc11f8102a1d314bc06291dd2101429677385d502fe04c4874446d88da4292252c675094955561698f410cd9554e263806b052218047859053a6f24a6c2769052825b04b4635554f82ae139c9c9554d89be3c8281bc809206e201aaa1c06900ce54c688b8eeb9cea3baaa93cf9b0b65549625d952185c6465aa8fc5391bfa430aa8ec4db0c6d53b62628faaa96f522c95554ad8c7a440aa45c6fd27e311bc3458ed4a7bb067c77c53bf8a2e19ec13e8538a70f3fbc03682f10d024f94a565385899e3eaa9b7cfef05e247548da806d065e0cc409b828b1c460b3c42587170c4219a28dacfef018a46d29aac4bb1f954d3679082c8a34b144425c91a4a67b40d472352fd9c8e3b3479a52ed89ca3952974ceb505ed4b1e25b90aea57f149c4194ec589ae3b12957c4cb1d8945be291916ea127011c849528d89ca1a2499d524f807a4b1a814c01b205149264b289690c822582922c1490342081a90ecd97038634928f6c01b004602528d7c025003a02528d1c5211f15457680c82f89d6310e49d344538ff2219a219c37108a610cc758514b99960aec6605135831a44e2719c1c320ee38cc8bd51098b4646ba869c195217d42b60679114a0fb17bc93348038322200a3e4c0350f91416e09890d8a08f0bc480650378efa1d647704e7780d612b43108094994b069473b46938cee4f0a2b0c5610d2521c6438922c9433222c3b24a138bae19ec97788091e5e3c8a508c6790a2a14ea500c19d25d11d4e156875287ab28041ea8a1914220f245094a1987b60f3c50c4251809e0d64128411d823604740614121992e061c65240f9824205ac07c907ca03339b421c80c29f13067c85f45598a5a4f72091c559024603827bec04b23453d3e02b933c9dbf1e143d48f7c9d6f04545f34dcd9b9a4dca730c053051620a26b6c0070f8931ae038852d09592e3e0218b8e9753143473d4b99819e085439f877f255d2e3e19f8345029253b25c4c33f068a3ada5c2c0431cc12dfe3ac880722d52dc6482916a9687133c7e04579867e0d140248578966f04542ccc33f068a01242cc424f86860cfc027824e9647145c02b924495ab027c1a1834508fe4bf255fc58120351c360a4870c954315744eac15709ce41e212fcbd517522d4c12f8b72936f3ccc08a499d813601624ccc341067e118c160840c92f3)))) (q (q (ReplayFast.packedGroup 6 0x147c4f987cd119a23440aa8b75033a2c3a4f9c51f067e1ef443086df11ae29443a9834c919b147c1bd8379067206d416d82f9119a457a2dec37b06f20b6c17c8a46884b05fc21f86fd0cfa1a9c1bc85cf0e361cd20bfc5bd02fe029433e8bf30ce61a6c3568341067e10945268a5511a629941c9922d03ba217443280e30fee27cc534872314c6169c5308573090a136c52f8f8f097927ce5dc831722221eba212c33f08ce1cbc5cb8425146a293c20185ab13dd10962128a3b14da100c2d589f6884b0e4c0ee818d084a100c2e98a38884b174c4fa417f814a0d0419f89f308ce1c943958b9714e6296c5298a3d14e21b9c2128403072648b44fc81dd10ba05fc99049f3814a0d0419f8a37149a29545338a6508161c741c9922d13e629a40ee885d030e1b9c21293208b7b19f43818bf307a2234c53387290e3a298c53485bd14190f461e2837906de0d0419f87250e561cbc2388a7314b6294c53783d113f207fc2e08a209e8f0d0419f8f472bb30d0419f83cd07be292a42dd3d11d9a216a718ce3124994fde5598b0908ee4fdc42855d78f621e8483855d581365742ae9c99d12da2f9aabdc4770a3a55eaae8c99d12da2eeaae7d2b7252157360d1902eab97012c7b555c98aba4672ae3c03704de0bd2ae2d02f1ce24d4cae055c3966220a459355c183460b22adfc64b2b7b464441d55bb95f62c2457995b91d1e2b8aadcc99d12da2c12747c2d91346218a31ec7e3002e131482284f30c7a125424b85511ee508ae25d803900ae145c3218539232e29f4961880704aa0e6c3ac8e8f045556de25c80570a2e4d7c24686430a72465c53e92c1100e09541cd875904ea3a3e05c879b084f109c0888e8e94ff0ac453f55b5890211f42b955b38df63ce2ad8c47d0c0509e6994839d04f156be35b86daab5b0ad46be540d88fa120c3014eab807a401c2b2940c9d3b3a747558d509d3b060c0c68d42991f323c74e8c90991f06340c18c8eaaeb061c651551f856255d2217c42f085a195a96cc2892ac929f628b951e8a0b141496c4a7b94f629f2ad5c2b5195d29ee2438a7aab13070c8db4555824603842aa8594aacb3ddc04353df870e4f7aa7fc5d32b5552be45588910612222232bc065018110a632b8428a94f029463384b91c1951962e985d11b894e3e02580a894ff19dc16d8a7ea69b4d346cf81831b914d360c781891b054d162e89500a68302940c881891a8d43be17b90ef05f117a62f484cf0c350b9e21781da84c710b413182e6a57303ec0d44d9584360932090c14d1b2a0482935c25524b945e602d8c4aa22732ec02d8cb6a07b1b5c31a4ea38c3618d26fdc6d50e6137e636a843105cd36fe07d815c9b2b06440c48c8e9abf54cc3598ea30db5348e03782e90181332662e8e050cea380a62ec67b0cee387250ec7030322159450e458b8b1612b42c04bb98dce21cc16d84288edf2ee43b78dbf18ba37e46648ba91abe40bc0ca8d95019e40f40be85130ba24d14934855d0b6242a440a8d230ffa4b948c88dfa98bb52ec05285d1207a317425d80390ede36fc6649113091627a42ae8d5f029a0124a0d80591b2a348c0e19050a22752ec052903d18ba42ee25d938e9fef055c7fb50b382ae45e281ed03d199142a676485d1222540f681e8df909ba1dbc6df81570132212c7388243059140f63b78dbf207a348c85484e3216540f63b78dbf08ea0104859926b25e255940be8d5f1b2a033c290903ca16702943b78dbf008242ec0ab91331bf6483c6af819f0152139c40bc0992052205c859520f93d246443f2513382ae01ac2689210a1771dbc6df84b3096a4d046fd4dff83663bb4a3e476f8ede2ee6a5d80a48edf1dbc6918531177237e40f18dff29fe37eca32941e9bff33243b78d23177237e4020936d0a26458c6af920f1bf52ee6664876f1a46175c5dc8bb70a1a013473882ab2176137c7a890490bde56046ff50bb9ce24d149a64ffda68a39023b7c76f1bf23ff485d84b32b1e3654a958cc8a1773ff43b78df92176317402b8cc92a56427c6ca50bb8ede37e47fe8051217602648148299052215bc6f493a9021142ee0a88ffd9abe4ae42598ffd226637ec03092b90966357c0c6912b21764b2295cd1332b1237ea899c76f1bf2130c6af818d0bae44cc62e805720b544ce6af876f1bf241b47fec12b031a1dbc6fc85d7037a07cc664878924d23cbc7fe476f8a2e529c6af920f26ea15943b7818d1bf612cc62e806b1d0e37fc89992b8a94f145ca538dfb295e47aaa53c5170bae52bc8fe933f18ba12cca5354af9012201c3be87a10eb23b846648d95009206648bf80a909e20aac8d4910503620ebca5780b8a57306f428b85d70eb6202441180bd25724bbaad5d417031a207c3c681f2ab5315d480d55a7831a441aad2c18d2255568e709916a935b26b49a44fbb8c7a3eea9a2c50d09aa4d12ad0c4b52b11567e2948832a8cb133c26d8dfb28ca37e2acec057259141ce0de9072a8cb31740528511096e5192a7fc0a50a2253fc6df410d80c2147408655018a2e09f490a509f8a2e06cc87280b90022427a986c7a10f8a0b6c95ac01322cd4a2e02080aca28f06f48b750498a5e01940628093012a406408e930c92e3145c3f287e90eb21fc4405897122f52a5e11f8a968d1b540407942a384b60bfa0b5c16b0a164a2c294868d18a6) (q (ReplayFast.packedGroup 6 0x12ec961417f86f601f41b786730cfa188c314862d01460a6c08a8f2106be014c9f1849709da3bc40538c6b02fd0f2e5598b09006a4b020bfc67327ed029e2ee86a706f60de41be807709520b342c3871b08ce1cd42058210814704541a186ad06fa0d1405180a708fa3d4427684f52596023455f40a784d20a440bf80a72b72232a053c291022a0f2c2f880a687972e74a0c8bba814f1a6c07186ad022a15cc14880a7034606541bd837905fe0d0419f808f059229e453b8a7514f64fa44c08bd2814f1a6c07186ad022a15cc020809d06860d1405584ef011a41e2051c269052205fc28a81150796105446585991692028c05348cb95f62b8c5828af3106f0f6488e441580b24a7c5a843cb85224ddc7a884ed259656ea0bfc115176a05fc01d803f16be2c5c5d48bea82ff05fc5f59377162d05fe20a8bce80fb0f2c0bf807c87b320ec3ac8bb11cb505fe859811482ab01147b5407d8cfa0f2c0bf81550ce60f6403e8adf157220dc2598bd910762acc95485ef1196572c56148cba55244742f7884b159d20de55c851504fa4d2203ec26f119601f4428934f100e17bc3ac901f106d232e5da8b3d1052015c5f584bb011e465a03ec26f00fa4d2440488071d961d64954901f0bde20de57195cb164d01f613784bb00fa570c72d82dd0eb61d84765884d25524aac25286bb253220062f08837100217da1ecc67d079605fc0aa805907b2232c559826f15e52336a3084a49197045446595c5159d232e08a826f2b8a2e921ecc05910522b3c5f583d92b96012c2f78ad52a8e2f8a1e5c17f02aa19f43398bf307962b6c1378baf10522f9c02c8adb1672407c3ad8ecb161e51c4ae543cb8796574c59c43cb8cfa2fcc0bf83cb0ce6232c0208b0e9197232c5f385bd17de2c3c79a93770eb617bc89648cb840217bc2fa8f6b175d16f67c98b0e879705fc0aa867d07962fcc5ac85bd15b6010c4668b3911962f9c26f91df16722fbc587884b0bde4bf2466c06527f9232e5ac88cd049e2ebc2fa867d11962fca466c67d17e617bc465c52308ea4cf22dec26f175e20a41278be70bde01647238b3910761d6480f43cb82fe055433e867307962d7c9dd80a315ce029e08a8341067e029c5a684670af2103437e82c725562d1c224c83b1cd24c0a053c7bd2785028e08a86a70d3605f457381a30e122d3438193c3141a210423a847711ca399c5a88b53014e028c89085b4879704541e58b370892068458044498796045422487dd0b7a2a6a3eec33f068a2e122dec1150b7a15e437e92ab0f7b3b74372c80f254116f65d0826f159515e61a0833f08ce10421e5c11507962c5c0cf85790892052454d43cb8d4e1a6c1e28709022a1c0c9e1883b0b7a04540cf921708ea2394582882905a105fe33e8673179204540bf83cb16921b94395c19f15f51b965e483c5022a1a9c34d87090b7b2a2c224859905a111260278b88879719cc33e817f078a1a9c34d86ad067e038c1e587090e06064450b925510522eec212c57314390f4641495cb177617bc25d80d2879719cc33e8bc902fe2f3c0be81150e064aac41d8e6915f6065493c8b6a82ff2f2408a876f08ce0f2c5e78bc906820cfc208840d0dfa4aac41d8e6915f62f3c1bd83790849055633e867306f60de41a0833f02aa2f3c5e4811502fe1dbc23383d10822103437e92ab107639a457d8425858e0be45ce90152b7e2ca48ea8bc087a31dbc08a83cb83462bea0bfc6a70d360f420aac67d0ce61a9c34d815502fe0f2c1e8c3c50e121c0c7a383d114cd0f6602c8b04879704541e583d903460b6c58b43d985b62f821e5c37b06f20f2c1ec8ba110522f4c02c82ff12790f661e5811503c60dec1bc846705f20d0419f8a451466290c520838f0816112452487df0d7e1ef41a643cb822a0dec1bc82210796068c17c82cb14650f2e08a8be1160214540cf8b4d00763e2c5e9804d163e015497a8b2d12da2b5456592c117a905fe0bf8341067e0f2c74283d1084a0f4c1ec89ee884b0d0419f8a4b07d627c20bfc34102fe109452a89f10e561cbc52d85ab14ad10960bf84250ce61bf4395864b11a62a52212c17f0cfa04542de8341067e1b941c9922d1d3e217442f87bb0fba28dc533841108491f7633e867308ce1c945f087dd14e6109451f47dd97724c0c79883168dcb29943958a6513ee29c439785ab14d916f619f8a4d08ce1b920bfc11503c60d0419f817f0b7a292a372cbe106f60de419f82db05f229022dec41914a20e64999844882ff10fc08a81e30ce60e3c0bf841908921f7c3ee87bd10c21f2c91685bd0dfa192c46b8a948b7b0d0419f841114e21b9499384250672061c4f644258d7e0d3411082c882ff04540f1834113e205fc52d8341022a16ac2ee8a5682ff0e3c38e88ce82ab19f43398341067e2fcc0bf843f02aa10940f185bd07960294208871d0c9620ec465838f119a233e52e8a5922aa4732466c38f083211243ef8861245a235c88848cb867e233c88843cb86820cfc46683cb119523361a0833f13de0f1c4f845bd8d4e1a6c2de80a50e123d1a2dec1a3161d10960aa817f0ce62e5c2218445084a05f432594ef10811096052843f06820cfc20887290ba6293c53689f5031a07720aac17f0cfa10945f98155172e17742de4155887e0d0419f86fd2bb20294208817d17e6110422286ff0e02) (ReplayFast.packedGroup 6 0x2b8c08b877d24a60dbc1bc837d06f6045c57580570a2e045405c90770eb22b9c40383e1096615bc83d411780ae145c2e881551e5e1e840b081b101721d64403916b252a045c58b4161822a17441a0834512a205cc1d98b00822f17440538b0900fa0d041a284b31d0e398400b8af31ca60b4c7f58f170a06125408b817882ab174402b8517014e2c2403e8341068a1d6c40480bb01724a5416981b1162e05ec2818fea814f11dc28880a7008e013449c8ab2814f144423b811508fa3984053809f01363bbc02a815515e62acc25c816115d2072c7ef85d111ea2c5a0b0c09b156600dc08a851108ee0cfc1a282b5042a3ebc81388050eca2b9c3d48815054e0ec40b08b010ba2068486b85b082ab11f404f8eef00aa045404d851108ee39c42868167175225e405582ab02fa05541a1833504d205f408a897902ce05bc01b82ff16de2cfc1a5821523221e3c11843438d4e1a6c384807d067e05bc17f8b6f167e0d2c3818aa4866b045433a833505ff0bfc0b74335a08e2dea17fc51108ee3ebc9488b4c82df144423b8ba125222da20aacabb157a3ebc56140a7893a04541bd837d014e2c7c03b82971fed029e24e837b06fa029c4db8076814f11f41bd837906de0df477780a115d62b8c030847721c1023e0538b9d02de2f2408a8155178211dc288808f165201645dd8afb02ce2ea45b5848f1692061c9488bb6811f029c5ce85bd02aa0dec1be808f016601dc0b78bc9158e2f0425c805d09fa029c5ce8aaf00fa0cd41a183450a0a12245dd803915f60bfc33a8bcf258e1d343f29225091a56dc134864107a112260aa837b06fa023c0598077163e2bea0aac08f158e05bc5e480a7173a055425984bb17763c8457d415595f611fc0b78bc9014e2e7404e804b1dde2b5402a8b2916fe05bc5e48517011e2b1c0aa811485ff05bc5e48b290a2e023c56381150a72201c3ac81559fb602e45b581b11319023e27e808f02aa134c96541559782029c5ce804502de2f2408a8343067e0a440aa8829049217bc5dd82ab096a0bfc5a4803d15f6123c5db870301a50bfe0b78bc9022a1cac3ee408f82de2f24ae88b29022a029c5ce8605011e2f041488155105217bc5dd84b524121fcc3f38489091a157401e85f0811f184c0b78bc92ba2029c5ce804500fa1aac1bd8379179e0bfc30d867520b2023c47544fd8af205bc5e4807d06f60de427e8bc10a5a14ac5e782ff0cea023c4bb44fd958e05bc5e4807d097213f402c852f17762f3c33a84db134d13f624e84fd09ee029c5ce837b06fa01dc77785bd80962bea2bcc4fd014e2e740229059178213dc777805509da05bc5e484772ba22ca408a90e116d6434c57d416f814e2e7403e86ab0d4e0dec1bc837d02de2b1c02285791702220482c85bd0a52149c0ef8b29179e1c6c17f861b037a28922dec5bd00fa442a2dec50b15f515e62ed816f158e01f47cc416f95f605bc26cc50b257d05be0538b9d0096027403c84d917760dec1bc837d0af22f0425b816f05fe023c03b8eef09c223a20b7c0a702de2e722bccbcf014e2e74025809d09b22eec23a847f15aa3bbc594808f00aa148c80044d9814e3e7c5ce40a78b7a029c7c98578814f2f0426c8bcf0b7a029c3ad863f177625b4313463f89b22f3c053875b17820dec355861b0b7a088434d84850c06189c03e95d509ca18ba313d1531651029e0538b2917821f9c2de896d17764d7c5e485290c4e2bea053c7a109b22f3c98480a68c4f16f403e94d88be31c345a444d989b215e678280a689b316f4053822100fa15e426c8bc9022a570481744d98a1a149c26c45798b7a01f45dd85791792149ca6c4579807e16f47c98bc1014e0aac1108115096a17d416480d303461bf42bc45bd958e16f45e4811515f657145dd847500b212ec7318b290fd2145c3e345bd8442029c2de92bf0442029c2de84e1014e0884165807d1cae0dec1b7829b00fa1aac34d837d29f2186c03b8633163e180a2dec50b0595029e0538e7115f5029e11086ab0d36180c5dd85f5056a258203ec68b0b7a01f415585f1173a0adc57d876f0096029c31494ca8be30ad403e45bd856201f22a4c2b716011056302884e85f318743138c6a8477135424b417f95662b8c02b952480fb1a2c03e416f8a162f3c294809f0d561a9c1bd837900964bac17c863f240e48145db8f590a922f040be816f08ee146c9488b6a811f023c5e782e3165101f6344807c814f012c16393e281470b7429192f480fb01f4051862d014d028e0518bc90cfa2fcc03e82690ce62ce416e852325ea015c0308adb0b7a2fba053c0a300fa18a4587884b00b22f9a051c07d04d219f4339837b06de045431186290c5a028c14d817f014e08ec02c83cb96a21664582423b9e421a82053c115079608ec20a8f2106be014c9f1849709da029c778441597762fac598851505ba015c97a43cb95be2b1c55c82dd17b2558a11dc03909761054961805524962c74256847f009e13f4777417f8ce619f403e86230c5218b4051817f06f60dbc14d826906f20df41e5809d00964f8c17c85f10eee08ec03b8059177625cc5f5423b813a0d1444c823a8be311fc6358eef00aa232c2f88035082917c65dd8beb0be22cc2465cadf158e2ae42f8c515011e4bd220ac4bb010a4b0c3a88b3d10164a4a1e5c3cb18d62acc5718b05006a))) (q (ReplayFast.packedGroup 6 0x3f2c6c486810f3e0de416989551b01189e06a8c33052e10046be84df194249a42868e71205e212c04c855d05560b140be85ef025639e46c082151a820d2c2db803b2a2d10062008ca08a9f3ddc12592b91fe5100606a8c3326fe360c77c817d05860a2402284e725a64b648d780991a8217bc124812b068e3aaa126c2b71ed1039602b88070eb2555a06acca101aa360c73882c5205e143487581a881ab3284a5d8d8716ce2d8c25d80d519f203946be95ad06f24d546c08d89058a08ae297938681cb328406a8cf92976361c25d803908ea2d9c5b182c30dba13b4072848d0fca485c6c482f10d0a151a072c0d519f252ec6c384bb0bde15e440d8d8881ab52ec6c384bb007232845b08b6500ae0354926875b0eba1e843f387511cc612349128d7d0bde08ac134804b058649fc12640d5a976361c02b84bb19420b4c31385ef0bea35f402582c30516497c1268ec304260b8417182df1b121a0419580d51efa13b42798f171b0a42bc3a687e51e9a27a46a040d5887e0d1c5b080390a2e2d941158057097611d40be84011b021984940863f0ea21cfc91290c30a9e03941cd80d48c7f1f4c31f46618fda1fa43eb863f90160fbc32085388c4f12ec01c8475091a47e43f245f19ce22ab481745bd8cf64a8211dc5090475166690180c28af30bc4a17852f0d020a2c7f78f590662005c01293a48a8f39b4036832d27ca09ea19bc337083a39142a3454983d6472221cc43928d9151e35f83df069904e60b68ece825304a491c4113822604e229ec3fd1f191416095809889fb17bc9e244c18e064aaa244c29723bd10962ae907c87c30f8403480670a790f860498095050a38da1e5c0d3066a023c1e5897916090f2e19a80d30d4e1a6c5e987090796034c19a8703160a034c19a833f07c24b145d24415896e49da1a2c07d09c249ca0e0c5ef24bd05fe07e815c81a752ec06941178a462012069c0d3161e034c08b80a502fe0cd404786ab0d360f841628603175e17d40e08b75056a023c1628b9706860d140d28183140d0d165cb8adb06de0df45ac815d0262277a0e0c341068a06740bc84f1015d05fe0478979161d045e06983350d561a9c34d86ad06820cfc1e2811707c2180c5d785f502fe16645ac834b15320ec40e08b7487c339fc047424f856e0de20bfcb97022e034c0478e7f175e17d487d4117961e034e08b817f011e04541f08af306862acc01c84bb082a15241458b01066a1a9c34d86ad0e121c0c06985ef049e2b9c2b985651365105623a8341067e0b044cc846302fa06842078ae70dfa10521f0c343156612ec8e2417f811e045419a859912f239fc1a1817f15862e845a384bb07c22da40c284750e0610567ce91ba87c32d1c5d086a70d361ab40e0c1950e1210920bfc08f022a39fc4bc81c1068601f410a817f159612ec3cf948d05a609a48e0417f8bea023c08a8e7f12f2070419a86ab0d36180c2cc834300fa0de425984bb0eee2aec56f817f133e3a1c7b78195002e0ece27980aa86f308542fa8e630d52397c3f683d3256505fe1a0833f0cc1045e08a8343066a023c03e86ab0d360d0419f85150cea045c0bf8e7f02ce25e42cc860303820de49aa85f515962a8c4c08aa886f311d45618b47097646ea0e0c2b5056e2e820bfc343156605fc1d98af282ff023c08a8343156612ec28a847502fe26640d091bb15cd05fe0478115022e0d0c55984bb007219d428a847506f60de41b7837d0a922c04724828b0bde3dac127801715ce07047808aea822f1944047834306f60de4180817f1cfe045c55c8b2707670ad49aa41178cea01f408b417f8cea05fa1a1c3b30686194404783350d561a6c1bd87ab1f26180c30d807d052e539a1d9c3e1161e26dc047434387660d0a1e8c4b5241d0ece799808e8687023c1d98b9717360d0c57643b386fa023c04d837903be045419a86ab0d4e1a6c1a0833f076606f41e883e1161e1eac3018baf0bea0ad451182c5014a1c2451543e180fa549a1e8c335011e2fac58283431d6d0ece047809b16722b8c59e834389c655a219ac0a7011d0bfe30284a482ab136c83c411785c625da053c0a7022e2c3c26a815482df015cab34155814e045c587807d24e5045ea5d850d009a1a9c34d8341067e045c4bc8e7f1cf602ac0528709175e2d640ca870306962dd41d88a9c822f045c5f7850d009a055404d8e7100b639fc05582ab058a2fcc5d7817d014a3f7c10a81b102de2dd41d88f55054d05be0528adb172e1a9c34d836f06fa0cfca95870916b2057438181310696278a0aac11717de11dc58f837b06fa01dc59c87ab0a3a2ebc738821505560b1405281552a562d649bb870300760d2c2f7854682ab2e5ca108b74822f013428680ad05860b14353869b0e12143403e8341067e13040528baf0e06262c4ca834b07622d648bf8b74814f045405381171ce201342868b1f12f239fc73d80ab055601540be819502aa05bc83185ef098a49a42ae85130d4e1a6c384811505fe2e845a68b6f291622bc7d742ff8e06097e714864c82df2cd45ea8b730a2e573a0aac115009a143405581951cf639fc4bc8ad504bd045e0538b09022e2b540388fef23aa014c58b851305a62bcc33a84c5056a10546354117814e2c240aa8117156505568468114822f2b8c2988057022e05543ad8a8c82c3005c8a041558ba2) (q (ReplayFast.packedGroup 6 0x575c18c4253855a094a3f7c51109723c923d5c19d058a0ef232cc9e71d9e27fa184c255061254ca2c5c2590cb2090207dc0fb25c1047e08f858a8f3f095418382748eef147c8ce4757852e4b4a355c18d20b50a7ea5d80a5053e13c42868de50d56314c04d80411a321d5c6da8777096a12246f347778a2e01049ba933f2b1e356440488071b1605443f38759283646a42ae81b123ce122a3abc6ab1e66314a355d4bb014a0a7c2868de5097613c43558db5228a35643ab8d191fa240ec0d891a91b151d5ea5d80a50eae14542888deb25ae379a3abc50d21423792355c29f0a1a3794a5d80a5097611d45d18ba1217627a49408d590aba01240a690091b163cb468c877324b237aa14fd4bb014a1e7c62986ab1b6a39ec6ac829f1bca12ec3d589e91a321f943f787e900ae145c3ab429f8d5636d473d8d59053e379c3cf8c5317462e8481792dd02fa065468c863f1b151aae14f8de70f3e52ec0528ba31742027418181e30bae1aac6f2804d1ce240bc7fe84c3055606a442585ef2b02440cabb8fbb1bd51aaea5d80a50f3e314c0f1829f1bce11fc04e84bb228a3564024917f1b1640ec68c86ab10da01c48ea901905d2076c2d29074853f1e7c62994bb014a127425c829f1bca1ddc68c87ab1b6a016c8f58deb0d0224123d5d4bb014a39ec0b38d591e76362a3bbd4bb014a12e428887770eb21eac6da8e7b1ab21f4e4b889e88f57448c8a28d8b22fe35623bbd4bb014a1f9440389e90eed1e7e85f817d0136346402094bb014a17443cf8de7226601ac2688db5012606f40958a2f28f91e7e04d8d192976029424e829f2322379440384b5241e1dde99f8d591cf636d226ac057097625fa14fd37f053e029426a94c6853f1434181879f053e36d43d58d1900c220a47fe877718a51eae181809b02d63ff402e877795ee356214fc51108ee2ea48178d5902fa06546c588050f0a41dc0d8829f1a32026c7ef87771bd51e7e298850d06061e7c7998137205e1eac934479f8fa614343cf8829a0ba42fc3d5c55d02fa1eaa3cfc5310a1a0c0c09b92690aba0c0c7fe879f00c226bc62395a518511f4e298850d0606026c0b58137205e12e4934817d0aba1f062e8925a8f6f399c406916a8f571744ac185b08f3f144423b879f175240bc677819519fe3ebc02a805d182e1374909479f8a1a0c0c686879f20ba42fc2ae817d2b06441a3cfcffd182e33bc02e80370262175c8d247778a62143418184771ce204dcaa8476185c60ad4893472b85124b648d7809904921b2c76b43e18d020a5c78d83e08e1b01ac26980968d5b0aec3b744cd857609bc26646ab88ea143c0fc46a9874e096c14d46a783864e6c7ed46a1a05a3f6a1afc60109b60d7a330cf71242918fe97b8fda8c67054414894b881ab3bb440a40a381aa35fc15880a28c3340640ed453580721f04912452580ea186425643159ee214d2129c2db109d028e0518d7d04a6360c9a98ca084a732841298d85014635f406a831519f239f402c82c71b0213646c495bd01aa1a4c6bf431584a63614292875b0eba1d643f387510fea201c18a8c3304a6361428e84b724ee181406a8d7f007201740428269238e361c24685ef09c218fc319867f1b11197675c8058862b028c6be8ca104a6361406a8d7f0cba3ae47178cf909ae0b1c2928d891b021d6c3b0867705b646547658ee9062a192a32ed54d1b0603546bf8d87133a144467c88f70a4b03544318d7e84a7094c0518d7d0997011414891de84a7328412984cf186603546bf8d870cf6028c6be8f211b06016425d8b2319f1094e06a84cb04a6507c67c4253814635f429284cb18662d9c5b1863f1b1219fc309904524423f042bd82530c5e2e7c75a463f81aa35fc33b901f099a148c16e875b0ec209a4765884d1c8e19742f786050d1218ca313c4b512e10ede1db9302889314547c5423b90121e8498140a381aa35fc65080a3096608ec619803704de11246c1884b0bde52ec6c384e98cf60bd2266c67725e5112611d8c330146328425d84b71b0e361428594f88477028c2598ca101aa35fc11d8d870cf611246c4911b1b0a11dc25a85111b06212c2f79186889303546bf823b1b0e19ec6508041014611246c184b5223a01646c2884519f2477c3db82dd2071112605184b3194203546bf884b0bde0de62248e468477328402080a3096603546bf8b6716c6133484e83791b09028e65080d51afe028c6c185f51cc61fb476e8e471b1208ec6198b4b1b0e135e27284018a16395211dc0d5232635fa051c0d51afe189c6c28401186600dc13780a309d2361a051c6271b0a1004619805d01aa35fc1378ca10a1a013426b823b2a7e362433b80a319f214a42a186291289100631f8d89080232842868f510bde189c6c280d51afe19ec28892830a7118fe650850d1ea217bc26f86271b0a11dc0268b6716c618fc67c909d2846361a31fc6271b0a03547478d7e8c4f328406a8d7f098a212c2f786271866133488d8d871b124aa441e8a8e8c4f3284262884b24d2143404e80d51afe09bc3138d890cee18fc9798cf88c7f362406a8d7f24e231ac6c386210c3a29aa313c4c508fa2d9c5b1863d0c26411429585070aa23dcc37586f3268e3d8a200d53f1b0d0de67478cf881ab328420095ad01aa30cc14b804123be36143138d832976361c25a84011afa) (ReplayFast.packedGroup 6 0x1a5e277801f07f2195605582ca8c8f1b54399462d84b6140401384f721de3d9c91384388c37016466445e18dce16fe2df922c853b03ec27b8501053a19b42cc88b11166224445588a71db221dc41c88610caa2294456922d1126091420dc6cb28190a7607d829d0862106c458429d81f60a74458453385b60b8c694429d912222ac456829d1156140427b866b0c4214ca14ec6b3090611f438d84370d2e22542cc88a70db6217441a8655114a0a7444682430c051666241847f0c35106e44b889111560c2c20d850109ee22b42cc866b0c421bb22ccc3990d6610dc470889487270e4c8eb458b8d7e1acc478444b8b3239b21efc02f003e009c0168897113e07bc43d40fb8c5203ec1d3872f0e4a22cc311807d005e007c013802d114e22b4452889f0f86217441a858b0b8222442dc88850896227207dc32109de007c32380fb015a0906a8f888c823f457417d40fb8cfa0c8401384f701f639b480c8f6681f7225c323867d0c5218b43118321005e007c013802d023e22c44538899115a229447e83990d9e217441a82fb1122096420d858b0482183445982dd093e1c8c44e889f104222140f491c910660f141ef820d01f6083a08fc62d023e2262151c5f51c05047e2f086290642047c47388a4823f225c31188a70642191c33e8629093e22c445688a5113a23f41cc811f10421b3caca888510ba21a415188350e9222442c58e2711661c8c45148e788fa11fc2fa8e0091cb349425a8d289043120423f88e4823f188c00f8481004e13dc08f93048bc3225c4588647064222b447e86290c5a188c2778399290e1b3c4328821114e229444985e1074617dc52386cd06c63a5465282ca8c8f191c11f88971162224c11094871159191e31488b1114a191c44648e1879a46ca322c64511ce2404470464591f6191432188fe86430c84181848308fa22c434588ab051622b435986db10d21d2437686450c0622343658327063e224c44b8891071e0f7c4bc46ed915614ce32088a486d7120c23f836b04aa095c4a18891114e22cc712865123a50c8645888890d1622ac456932910ba21cc29986ed0e6622cc76c889106421c9e322888c8ddb222434588ab115a4ca4434874910be1eec241848108fe1c9c44b83311332199444a86370c623a5c2c9858d0d9621ec44d91d1112514ce45888890d1622b43598303005e007c013802d113e1ce4398846508d614cc43d86ed1132250c92e8221144a187c452822d11263a543668a5c944b22c434587390e6222b435983031112250c92e8a2509ee088422c847d0a0218c433585eb0e352896110868b1112120c23e847f064219944468631045228943014943890611fc12a82571122199445346ed915a222418184b30dda250c12a88908a6722c4345873908ca00bc016801f004e227c45584ef09ee54f42c888990a66392a2c8c59114bb169c44d48fd890611f435886bb0d66180c47e4a5b803e009c7484a59823650b24ccc39508320f344cc4a5788320f342234a558e06334a526c70319651f760c48a4c8f3f1f747a2438388620e0a32ec09b0cb917ee1ca879e87230e4475f416b813605aa1ebc3e307ad17a62fd90a6827b180409e426184c217a2529c04928350bce179942e945701d4980452581a628aa1d6c52b0a490dc60698bba80f70dc41d64001800201ea4e7c5d3139d294615a90cc949f38d48ac4a4d9cd249e2525c4df2ac10ae60c682b8949300d49bd428d83c60a320a1cb8f028525860bc8c8e9287120c23f894281d30f14449888d12c2100c074887e948f229444c8487113529160e180a29487096444843838a0213fc1c1842b2b6529061fc8f40947f40d47a54a3d856a377251dc50109ee10b4a7049018c82237247dc8fb0c8e240251cc6c50ae528de5bc80a493c7278c17182db1a4928d636a86e91e7128ce997834c94570f2c75b461b84ba186a329c8a70ca622ca512c6cb112523661e483c711b103ee07d8892944713bc00f80ad080602aa510d03725dd287644983c71129285e44b88b107be224a3cdc679276d109e33a952084eb109c3cd8274940f055c2739210812309a4095809093f3159491849f7856a51524fac043033202a24f9d29526d6201a4f8c2d3134649324f7ccab030e32724d9c7130df51dd64d9818f0ee927b68fb900693c7381416c8d388c9f14848274293a4d2212c2ae85ef0c9e16d2140c9e305260a04759950c93c7011c26e957888730eac21c49df9d5225e24dbc2c7077926ce3ba81911921267e37787089273063464a4775927232ca354c0a100ce49ea2a6c39f1d4e03fa089c54d02261dd42b34325864a1aa24ccc313088d14f685585ca886b145491f416d82da10d429e4995880e2a5a4c6c3f90271260611f92ac902f010c40b4205840a3cfa4bcc41b088d11361cc844d1d521ad24bbc4dd1e1500567c0801492e743cc064496187224c9a4a8c03f23c5251636b8265071524f633382650cd924e60c6818f192d24162868ca491ef407c16e8523224923d6abd80a291d71b642ce443984b610e2474c213292d05560a6856f02a92396093858091af073c9b448d38db21b5c25442538c0a094a468c6051351233e1d28dbe91970eac2ce4881a9fa0412427c2bf069600ec954904301e520ce23e8d0f08fe344427784f7106507761c981dc906712d44198d129053)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ef207ec0fb112e22b41cc80e9245a21a43a48e27104e221444a816d10fe07b41ee836681d703ec44b82411e2603ac07480ff081603f43b780a50cf622aa07ec0eb01fe090407e81e30242090c074840b112a1bbc0b68843110a229420e844d1159090e0748895115619bc185889082430f1c09080e901d603fc20587090dd20a7207fc0fb04824b7c074848308fa12040f483711e12090c363899f01fd0bde1d88d9a8487090407e81e301d607a424080fb25be03a4241847d06e23c243b788d90e6e28d43618243060a237417b841d08990c161ed88ef0c8623b217bc8db02da2322121c8f107b6238a120c0e90e3a0a72102c41f083223ca07ec0fd115907a64468311115503fe3b7888d0792225207ec0e901fa090c07f848309022bbc78440ff81fa03fc166888c81ff32c415e8cb281fb03a407580fb07be03f48e588a3112e03a41cc81e91136224c07f88850d6e217c0b687bb112a0f1c1a7932501c608840d7840b0481048607486c7112503ae07d80e908fa007c016812107be084410286b10d8a1c1c36186c7216e1dd445b88c11186231445f80eb1aa217d41c9420581f604841ef82110486081214ec29d1145090e03e8f13172d05fe07d88968243048407d84ff08fa00bc00f8027005a225c43f889f03da05fc03e8371277a22ac7898b97171219ec4f7417f805e00b400f8027113e05fc38380e8824303a427f802d218e0482102c02f005a007c013889f02ff03a451a829c824305fc090887e82ff3e4443f411f90d21b7a07ec0fd0d8a56d207dc0e9005e007c013802d0e421cb412140e981f6296c07488b1005e007c013802d115a0c3c44b811f10fe05fc2d5889e82ff0f9439188b3083e16b42a4889b0b1e21ea08fc0fb1112081407488b1060e22441878897061a223445686b3073a1b3c42e88730642009c27b811f11461c8c45986e3083e1c44328817f079a22544c680c305f505fe451872311661acc1ce86cf10ba21cc371841f0e220c3444688690e9219cc23991cd222220ec4038e471da20c14449840505ed047e07d8889040a03a4458830711220c3c44b830d111a0c842e786630e6a0d3452085cf112e22b444a84190b4e472408f91511136078c1ef837302fd0d361e283cd1e822252187c0e9005e007c013802d061d0c1e017801f004e00b41838897061f1c9439782439166090c44f42f78d120292114c4b705ed081645880fb111203a4017801f004e00b4456839d0dbe217443488730e920dac6af8205113e08a4392829d9166090e2e088850b72208444e4229805e00b400f8027113e088407d8889115a0e744588321112e1cd4713888514ae22541148a1707c6090c446422984421dbc1b381ed10fe1a5c1fb888d0452224a121c4ef003e1bd41fa83c101560b42102c221116203a4190872f0e46225c459841f088e0f141f182c9111903a607d8483090203a41028889116222ac44b83950e6622b436f88690e92266444a8e970d96090a13cc24708350816074820507fe09e2102c20501d20e8419f80fb0642120c23f847106fe0e0c51d86cb21e9081610282798c8a22c2102c0fb053a0814190827905a222244588891044209546af88ac84f303a414e83a1040a13bc73d835d06c209e411086b1112249ac456429d81d20e84190842d08e2081407480fb090611fc44488b10bba1cc445689430cca357c3188221275109e607d8888840b03ec44488b101d203ec11f83a111560c3c44683ff136a1bb2074c0e901f608fc27f802d111222ac4568893061e223410281dd01c609e4511846708060fc44b0887e84f303ec44488ad073a03a4458858b11264cd442f87bb040a0d3411088ab061e223419082c8840b03a407d888911560c3c446823f295e10b444988b10642140401384f7078a0a741e988951e82263406190ef127a0bea074c0fb0642103c1108889116222b4449822901d221ec13c83c5053a285c1e982050856225213cc40f044222b445880fb1112224c11480e910f64ca44348749111a0e74190848308fe1dbc0ee82790c6e113c39988970cca25e4448444f89fe00b4511840307e221fc0bc957484f322c4017801f004e00b42c98591113d03a607d888911624ca442e887306d609e4434874910be1eec446839d11260c84315876f03ba03a4098844f112d18ae19083c50591104602c8d2a881f03ec44488b1115a224c916885d10e60dac6af43258cea334217bc4b518c50a76458889307d621fa12dc889112608b445242438dda22c211fc88911560c4c44b40fb81f622c411f8243116203ec322424384861bb208fc02709ee047a122c0eb03b908fe11f88b101f60c8412282d10c89091611f832109de007c16480ac847f22c407d848308fa08fc34d86030dd908fe11f829d064a0c8421680fb003e009c122862b0c5a024a122c8b101f61bb211fc29d04b603ec190848308fa11fc3998665047e0dbc34d829b0c06139c317423f848a0dd4323823f081e0a7407d87330876096c190802709ee0bdc20880c28c8f03ec45883210d2e191639388aa848b0a7412d83210c8e0a6a11fc0fb048a1afc202823f064213bc00f8654848b120c32282450d9656c235fc3a3053a096c1908027047e260489b829a88230c8434b82cb082206740d181da8c8f03ec323829d04b60c8400f873308760bdc7b384e72091) (q (ReplayFast.packedGroup 6 0x11ce622851108f910b61ed84730082045429880591ba237045c5867b08ee1444216904888ff40d4126447385be14c402c8c4887871be41e144718ba216ca1edc47127a611cc23f8dc31bb219ec817817d1ce20aac986880907b6028c0ce8dcb253a1c0c259829287b719ec15584831b960b1c6dc93031cd220ec1ed4483a56e51a223fc4771ce211f423f8dc689035534164447f8556013428694230bde137424b447d8cf611dc817817d1ce20aac02685d11756464425992d088e711c48178e7127a60b7c6278c4b08ee311423980a3033a4d4c1644473a8d2311c3a982c7188511c6298805927a60b7c6e88dc119923754624806508ee113c6db842d010d113e981874308ee4e72226c84927e910b62598baa852b0a54a5f44298bde107e8df898e883b0fdc65a43f18eb21fc41f8917a88373dcc7f044199a1a093c687440f8dae4eaa201cfef002e14bc340822b015a13cc91343f792e24d7a16fc9af05bd0fd601b8809100e202c3f38751091a122c04282250f910fc62dd91e487370acc4c74275822a0f1a12ccdcd04b212e49608a7d073609d21f2c2c305e214bc2a343e38ce612e45b843df8ce62dc21eece13238d0da610a82b506d2394a1edc4db06ff51c442541118222214217ac4b9271a0c7a16fccb706fe0bd416f8db9006e2e4c08a83db1ba2013428683df0966212c93485ef0aba15bc6a985d1078e34441ee85b1103a205440c87971dda1dac05187ab047a372a1e3c01f009a52b4286809d05e214bc1e3850687bf0f6c6e882f50a1a013426d8e4124d2354c2ae87c107bb05f40c880b1058a372a1edc37f05ea0b7c6dc811508ea12ec1ed8d110a2e0ed21edcb9304560b141278dca87271a2c454437f85ea37641bf8d1100ae0b7c6dc839307930b8c718901485eb32dc17a84bb1ba212cc16f8db91b8609bc01b884b0bde13a217ac2df1b72370c13780372326374465b8dc30cf636e4a6482f4878f143402684db2206212c37990dc878315bc22d43b78cf20ab216fc2df196d0b862cf834d0b390b7e1db8dd1007212ec1e0830304422e445c682df1bb24d241bf81111a210b7e1db8dd1007212ec1e082c3060608845c98b91171a04541158d1122d6044602b8517100e202c3ac8751017602e491290c305c20b7c0888e8c87830edc6e884bb0a62370c02c93bf1a210ede9a98cb6873b14e41ccc80907073b2c126437f8a62016c1c1839906fe3744738937f0a1a0b146dc8dcb29920854954883b107e39a43c9919b0b6e0ec46a9917f01450dfe1c183990a62016c01c84bb06fe0b0c9aa8db886ff0dfc298805b1c763f2c2f78db90dba0a2c2768f771cd90e0e328853122260aac298805b0a2a39c46e884bb07050e66328853122250dfe1bf853100b60bc41b893d31ce2374423a84bb29510e0e1c18393856a36e21c1c475056e372ca4291bb1aa50dfe298805b05e20b4c155911305860b146dc8dcb20e219d4734883b04990dc604d9179189d0ab616d826f055a0eda19ec193201d0cee19d833d0e750dae36683a306c50d862039322869f101c4da434d8d923e0a1a0d1ef257908f615f81258696516c2db411b803e0364024910502ea41540ef8e0f0236049485b823d020508a61148e070976318207ac67711ed03c607a800301e10cfe809914686431f2c98e431f89723942188c1db12e50bfe03891d50a5a0b4c17f84b0861f0fd4080430b8ba20292184c3071bba0af46f24307857e1ab2182c3d90c910a763ff84a484f312e417e425b8ec6045a123d00b2529090e8059214848301847ff8e5a847f460c0404205a6c24c720f4c4b91c0105fe178883082db3ffc86741218ba2563207fc061259103f67a0817881f7018432740eb80c2413a074cfa70c7100be2b29007031a456a016c6b30732277c3674027a30239cc9fc401f803e03ec07485010906120427b87290e3e05fc01386050cce22b41cc802f067e1b1c01688ab1166194c20f80eb088e0f1407e86af0dc21bbc388889510ee0f24430888d0d6a048207ec37717a24c8c1459445048e18c2075c7df10c205fc99888ac805b00bc0bf80e9003e1ca407d802c805f007c074871f116622b4013860502fe007c074871f0e52107c01781e904861b9c45588930ca616fa017c8ad005e224c438817f083e22b41cc80270c0a007c074871f0e5222ac32988950e2248b4995869110ba0f6c41a888d0c1619bc521402f82fe107c456889307320f1c9954027915a009c074801f0e5222aa013c8a70dae009c017817f003e03a438f8483090222cc4498889083e48b4987886507b628743ce888d06821bbc33786af11221b0c12d8308805f009c01786d702fe007c074871f0e521404277848308fa120427b85990c4a188433685430a4a3c240758893114a22341ed947e81d705fc074866f063e28743b7402f82fe007c074871f0e5203ec11f81e90b32090c45988930ca210642f0402d847e26540f44027803e03a438f817f0dae1b1c2418481067e1abc37782050dc211fc013885d10e622cc21487112b2e2242013d33102fd007e0758241005e00b400f8027113e03ec0748f1301fa224c19f86c7146a1cda07ec0fb112e22ac07e80e9003e13bc05680ab0816090c1e3867b014903ae07f80ea824309e445240ff805e00b400f8027113e03ec18180e901fa224c19f86c7146a) (ReplayFast.packedGroup 6 0x79680a8f0f255506ee144854e81fb40b47db400581fa06ec28b80051ce20aac0f2937f058a07e46dc8dcb0906028ca95827d1aa507e607e81e5000a06ec0fc8fbf060a1c0c73882ab0a1a045414b84df1ea21a048f685ef0bfa17e4a62864d10761d648bd8e3d03620b4c91e833108560a02182c0fd000a07940fc8e71058a04545c382970d020c14140427d869640bc0be8e710556143414b84df1ea2026493485ef025615744c7879501e107e60dd806101fa07940028e71058a4dfc155850d0a2e07e43818483014654ac1c18d571b7a10a47a841f98b320a7a0f2c0051ce20aac28681bb0a2e07e46e181e525d636e410a82d92096003482741f9800a40bc28681bb03ca3294975819d014603ac6d9957b1a9907960028e71090203f2002c0fd0082045400281e503f22e4c13e82c509ce0a5c340957908a20cca13ec0fd000a07e46e881bb0a2e372c381827d05560b0c6dc85f50c9a20fc3ab8793131e354a13ecdcb0e06374423a9469056e028c4b489f51aa615944ad86c50ae61a9474041f983ca03f400281bb03f20b148449383033a028c0908d5100c211dc28b87c51f5e1d6c6db8e3d05120b4ca1d41f983ca03f400281bb04fa07e45c58041022a12cc14b86812af20c161778459066107e623b851703f109f607e81bb000a07941d9827d013a0fdc1ed82c3060a06648bf83e789e2046a1edc04107ee12d428b80ad13ea13b4279830505120f6c38182b7073a25a433983330e4204321edc4b5241e353a182c4b5241e352a13ec5bb0375079607e80050376145c0f28dd11bb211d433a827d058a42249c18d5302fa06742b2803d0146478c90b80cf09661d9c14b850501dd09f623a80fd1b961d5c6a981910b8907960f282c5270606742dd85430eb638f414b94d083cb07946e483831ba9079602084b50b72373c1278dbd1df20b0c273872a800b06ec07e804103ca00146e18dd10cf609f4051819d01520b1c16c93fb1b7109f633d84750376145c07e804104fa02a416387b51b7109f60be81a51aa6159406790a8800b079400281bb04fa16446e0427d81d606ea0f2c1bb0a2e079413e8dc283cb00140dd853103ca37043b784b509d219cc18280a30a02162a182c4770a2e51a20f2c1bb09fe0f9a002c0fd03ca00142a441e581fa0c1421341bb81fa0ecc68884770a220f6c2868e71055607949bf82c51a12343410a946903761c0c051864d2a5620fc67487930b6d07961ed83b301fa079468543db8766344407e8d0f096a0f6c20c82c521124e0c674817d0aca1f0220cc4771a1e12d402092591a2a144459281151a1a1c0c20c9469073a0adc68480a30ce60a2436e82c306660cb427684f109e625a4235845929861fec52c904087b70ecc6888d0f096a342c1ed85a70cf65214914920d19d10f6e1d983db1a1503f61d982df1822312c07e902f1ce214342df8c47194a0b1c0ce8c2311ea310a07ecc11189212d42f08c4501fa42243e98c2281fb03f460845e1926e31222e0d311170655122dfc703056e568c259884b0bde56f432643838cea0e0c8a940fd988e11dc28b84b50b7e313c1fb8c4328d251bc05186730c4e27a4611819901b23df427684f109e603f408645bf896a16e22ddc121014516e68a990132691169e68781d71a1116661e48dce86ff55dc1bf45918a6212d409080a328de19cc1fb8db3140213b427990af100e162ea3291d887ef12d41fb45498766342c6e18dc7084e55343b08db28a8f004ca94823486ff52b488183bb0e0a26ca0f2c50d0766344423b85110cf606ec8c340eb80c20792002d3d30cf600142a380eb1bb22f6441d88070a7212cc1bf40eb8a8e4f4c07545478766344468a84770a1a55347a88d090bde0aeca114005800a151c6ec8dd108ea0aa616e81170ec61ea415445478cf6218c3ad8759100e48a42a1d18d1ba9001633d93d30766344468a8d0f0a8612d43cd81a528d6202468487a10fce0b1c78682db000a459a2a1d3d31a2234546878ce90cf212d44fc45019012201c3f387590fe227a48bd8e3d241235340d882d30c0a4fb47a0866889d30e6491444279b86370425a83b31a1601842138dc684fb19ec13e92a087cf24dc6e443db9a2234346878511096a19ec1ce43058cf60f6c27483e709d20c1427fc67b10c60e0e1c1875a860b143433d8dcf2a9a3d446da85ef05760c12274c50d0cf60ecc6868d1527860af441f8edd0f26203c9a484b32a9a3d449348d090bde15740fe8ce9032216dc007884e87b719ec1d984ff07b60f9e6ec84e91b950f6e1d984ff27a60f6c28084b507cd140633d84e91ba913fe33d93d31a22343468a8d0f0f3620f49e144f78aca16c21f3d3d310c61d6c3ae87590fce1fd440383e7151e14dc2ba8dd50b9e27a491581511aad13be33d82bd0e060a4a090c1c3024113a61ec93c284cf0b6c1578a83256e099a1edcd0d1b9e0f6c6e44473a0ae05921edcf3520261e6a1d9c2df07b6026c29883711fde005c7ef82f1189604541d98c47085b0b1420143b38362144423b852f0e0617449059191104620ec40a85cb049a16cc385867302fa0ecc33643db87b611cc8f082d3212e06c4216902f02fa143473882ab09d22414975819d014613bc6a98db920ee3e9472944ef88ee14448af44e988e610b42408e7088e70b7c6258473085911f600f957726dd))) (q (ReplayFast.packedGroup 6 0x1fc426d812b0262198a1b4c56f0b350c7e18f836917fe164460243698ca2175c3f78809100e202c3d087e70fe21d449b986d306d2164401b82b5160655fc10a8e53054e462c099812f231d0da62d38cc084af175c29885430cca0c0c02d8c0b162a331c58c84b900ba1fbc01b8809100e202cabf87a10fe21d44099812f26e6021412b83688ccb175c2888627180232f466884b90fde00dc33a88072afe24243f8812b09b6198e64a91e50cab15bca3a45438a62150c02d8cc70b22337a2a1c53100b2150a18fc5310606016418f441f80ca107a316c78b101a3c9208cc00502da0462282c6fd087e1cca1bfc2b70c5908f614f876e8233046411e837f0ca90ece286809b2ada50dc945437f8a1a00142eb80410a2211dc08a84df1ea20ecc2f786630cca085415a95810c5a14143d58b2b06fe34aa282c76f165e0a5c9b3868b00ce01a428246658bde5012331c4df24d215742868f510bde175c2888477280a3efc67e913128a5195628680050bae144426f8f51076617bc32a94051a2e1eac738829f055618b232ac4df24d215742eb8cfb030619847df8d168233046411e46538caa13c48bf4119800a05b408c464787324bba08cc041013a144408a86270c8e164432986631666349414b86431a5a4a1c40e8e671dba203423e8f2525de34e425986731c9a025404c811900d254c2331c5910a2211dc04d8a3d042a513c825876f05a606743a346558332036486389308ca7164428884770caa026c6cb81b503064ffc702865323c119562c8851108ee3494680829727fe34e43408215056a50848258d2d05a62552329c2d3147a457a323c5310c8a26745a28ceb0eae345a322cd1b01363772048c04100ca3d8478e82d303620c6404881f28c870b140ce93828767137c934850d1ea201040328f5f012618841d94637a2123dca225c0650895166625a897e86770cec1b4423d8b3208f2316c703009a143493484970aba17bc7d48fa28bf7067481745bba19e44a49434599800a05b6288847702d913061ca8e430bf508f600285990b7216ec13a823c88fb0afc26042758bae384c94a423d809a143400285d70a2209d42df838910123c9497784b30ce649a424b855d0bde18b423e8c1521d630340c6803b0b62207440a88190f2e38d43b58ee7181e1eac11e8c1688fb175c28881150a5e085423e83c709430bc4207447d8a1a43ac02684b3092e02745648c2708fa00ec2508c368c5b14346328c1f1ce243ac1628c3102d618ae38181f88b7f144400285d70b7d09d66098ac518b6189c13a8c508c4f175c305c5110b7d16ee2988c55183216ec639805b089e317a2ddc0050bae144408a85bb0bc3317c2dfce13242916ee20182c5289e05aa2dcce130fdd049615f818b024916de16d91668b33166400245a7896a017401c957f26e60214415848c8b33384c8f54591a3d620243f3935e8b170fe41954573803621d22a7c4b912fd152601c93988a870c7c66545078aba4452250c4771dce033ca89877f09421cfa27fd139225615d46bc431f980a0c7c66043b38b1e161c4d0431f8fde37f418f4371831e060c61c401f94a63dec1d29322800b007c0028cb6861f0eec35c42df92625334490401f861e0dc434083b3000a0b7c5fe8297003e137c3008638865b0bbc196833108a20b3a00fc00507660b7c1b8830f17fa32bc04d8c7f00c2137c14b804715de1a042888477022a56ac10a84ff19223ebc05195192896447c00f85059cea4c5c825450189be0a5c340863889ff0a5c0238aef0a2204546f4856f02a24ff42f7802300ce0424435883b0c9a293444083552986528a1b8c005061e13fc14b83b306e246e46574371800a0c3c16f853106e231fc3b08cba89ff0b7c0028bfc87d3011c26d90eb0ade37a40a8951525a613b4279902900ce01a431486210212489c75a83e889d3137403280470a5e027c0fe81510ade37a44168e9309e60a143148621244e3ad42cd838b0bce04a200fc01f0d51120600f90748253007c094408d803e023208cc01f023111ae00f93e68857007c7774429803e1baa213c01f0a0d00c600f803081ef007c26f80470522025c300929b01ee086c20ec21d1d450c3e1d9800505be04545fe8aef083a10a463f842b0203137c3008fe30522109c9c98f512536559486f84f109e6040418783a5080e3acc7e987190df510ae6588e8f195d10a600283b305be2ff420e842903a3137c30081d08853137c6588caf057619ec0238511085209a4142829908b20b4c21585d126a237a222cc2bb105110ae658867b15de04547ee8fb30ba2323c8c892d0885310a42f785d1250910a626f9246884f137c043441d85be00145fe841d197632c433d83b30a2211dc300829105b626943029002883b0014658841d195d107e134828505320c647d99010883b113c65d441988ee1d4a1edc67b0f7d0ece00282df0a622ff47568cb507660f6c20c8289058214c44ce8c7f0a2211dca5182d31ffe38f21edc0050a623ab465a82df17fa0ecc65983db08321a0415b8289133a31fca8c93970c0a17bc90487f31d96293432644198a6232d44ce8c7f083a32ba1edccb507b632ea1fbc289008a2d6c3ab950b004a443c7bb43db8a6226742dc8c7e876714c465a899d18fe4efc658438385a65172182c291272d0a06159901484fb17bc0fcc2b3083d) (q (ReplayFast.packedGroup 6 0x242081c49d01ee0c947998339093a03dc0cf832527063e241208049040e052428884b3102e40a4081840707fe491410881b10b9e45ec3ac88070a7619cc76a420789e613b40a4851106760d2440387590fe242bc8bd8e3d24124c140d882d30c0a008c0338069040e19c46fc8102869314dc2e791f08677052427388168673127407b819f064a4e0c0a48ba9009214c4ad184b3253e205c81488e502060ffc9d0860a864b090424e80f70a2214c423b83250d024f7473d9089175213b427884f306720cec25a84b91d32529c097946905a630ec3368f4122090cee73d84f309da067c28890af100e14dc2e7846f1da50ce618183cb0d02489c3b981012b450c968c483252b4612d425c80eb18bd0c968c48531064a26bc60a805918bd0c96024849d01ee067c8c48b8904820f6c25a84b902022b4423690e884eb07247e142638e0616ba120c9af093a03dc1208263175209d425984b526b631ca13ac263093a03dc84493dd048226bc13a8f3318b6093c636427597523ccc6394263848226bc24e80f7033e0124288853123122e2413a8263096a31cc6648e051a724e0c03090b3055609a44f192f484eb016473d8c7317da13b47ca917105320a148404263a312127407b89af0482144423b826304ea4efc632897126be378c7c484f10292067c2478ec70ede008c0349469280e215c6ce427584c601842988cc913c6465a131c5111a7234ac0eb867b1a42123c1ce8d32848326bc24e80f7033e012433a918904824f7484480a905561ef433a92a90c961c0c0b5829f0bea1d846964241935e462424e80f7033e1444298847726ba12cc25a824104ea4a7c62f814d296247cca534241833e01841208c5f02924e0c9c982ab04c509062888477048109d625a84b30a62239408081492726113c68d42599c2251a46d5410f87be00e402e84b90a2214e48cb8259100e043cac64263879237720b6c5ef068e497a080c4b50972306207bc06301ee091c0b681150522180426f903d0201090e1668a4a82db091c002806301ee090c0b685d70a22384c8f58c87013648546654247800a175c03180f70486144470987ef23d63c9460284b30c024854a9a8c00848700140b68511000a045412182750dba13cc2768ef902fa0a2416185d700961a041238333244e10fc1318ff3010e04ac259862d03f5098e012806704c6092213ad3530266384c3f791eb1831090e9a980050bae09d425984b5064a175c288847705223d7c1218d24864b12e425a85110bc10246408878d101e3ba4297809084eb46c4002424b834a0d22123c291058650ea099c2c3080503de031800501ee091c13a824b0bae04cc00285d700c6014c19c86011816137c148832506763364160931f1b2a107219dc4df0c020a44288908b0c8d0c96a808cd0849709d40298c8d0bae4a5430088091e5e1da41928bf709be0a4494d855d1f46321419d953b058231ec7bb824b031a025c1a3812b01e10cee30084df25360a446468c8305f6026416d858f12e90c963008675121237a463d427584ea0c942eb813284eb09d46464247800a4d4c19d85d702660cec030909f06d256846d589471c0a0b0c123436980c256842a78c72867709d419d43498516170219dc5d71a722d148f58cf710123cbca428f231a650c96030859919bd091e32183f681ef018c2888477000a0cec2eb8247064a39742eb8c0b0c02137c04d80f72536334464f855d031a1982192c2470a2211dc25c94a90671091e2eb851108ee091c192433b800a4d4c2eb84770b72397428884770676026ca2f8c72867714c402c86271c0903de04f806501ed0ce6300805d0fde202c3a889d71bd2327a192c5d7044214c466f91eb00b21974404880710160c0c60587e70fe21d442d3431f8e1619a2129c2531349060615f8180847708ec7684257a14a36aa031c00502da018a12ac67b064908663b08c0a8267455c94a412f934638f207fc4ff01fd04660a880d903363bf2031c11900c604bc09982551902001412b815f19022b94570851108ee085415a862719060a5c34085010bde4e748c8944f20963b743a18815190a193415386ff0e020ebc210833b0672546463d87cf0c0a063410c8561220d095e26f80050bae323415a844f2b02320c2f7870e84ab001463e84df0bae144423b9427261631ec2ba815106d104ce031809b025e137c02380050bae04642888477022a16fc57f940119a213a4a5689390a5e32f4a8f82150f8a412c3b2882305a64b447ee867303624ec2097c119000a04bc6408591190d04be298811900c600142eb809b133a182c6654063800a175c08c851100c62fdc64084b90fde164401b8807190e55fc3f884db025604c48f2865518f5018e002811904ae0c7c3138543025e2ffc00285d70a2204cc1c4880925de2fec55a8ab108ee085415a904b0eca1f1c402944f0f1e20543d48c03054e0ebc210833b17f2063401d80630b66190498e8203046e1f3412a834906d90cee87584f12a9104ce26d8ab7000a189c2a182f10d0214bc2eb851108ee04540c187c50f12208c41881b52852172c0f985750e1604ac33691430b3504be32885d708ee12e402e87ef1012201c40587a10fe21d449b990c10c0a1b4c78a84f30cc600dcabf8085026604bc135833a8cc743ac64945438bae14446008cbd09721fbc01b88072afe) (ReplayFast.packedGroup 6 0x45aa0e2cbc3177e38040e381c48c0f1dbc0c88c2680eb01d41ef40018f2e1dac00045f78986495a116c921125608b448d45f388de4ed22afc4b31f550d5e0d0835680e74504039855e8bc315d42e1c4b32089157e7118b4287eb062477642718a5e19b49d98fdc844b09a404041c78386174482841c5897611d401b80570ba245ac828880910160fd40e281c70fce1d44940848d244a157c138826b044a1cf22e0c619018516fea96916a8b73144c2e895108b5f1e243c3877d0eb23b922d3c4d11fc916960358ec08b33010c1f04597896645b22cad11f096100a601485a48b23145c5108d988ac7563c6cc4561a2660a6614c8a068a9f16044654543a00e3e6c27b45398aca27b2292c5d11ee24a8222bc2ef08ae0cba280c15723e513fe4048f2f01d513a60e1907689471e6440f4473989a0634617444f866a149221cc1bd148910865ae8b590d5d10760478c711ba6017497d4407834602921f1c1c308e50f8605080d900610f7e974866a87bb06446ae42fd8516476a11ec20d087208420ebc14d0bc507461ac81a1243d04463b5834701e1043e2b4849482034d9495340f7852246aa047c49d011e078c07b408f935e0404031849d000a023cad184b30a62170ca9b82fc821b136c0eb40eb8ba216ba047c08f0202074407584b900c608840868af915fa043c665410d83a2242c075408f83a203ac11e806300a63f8c30084db06be37a424b85690ada242c25c8063044204040478aff15f22bf464a86af006a044427984ed0ce61c4c08640eb80c6074424e8005020203ac60083bb808a0a440ab84e7012e0a6603384e702ae0f7c4ea41d1935e08f424e800500c60404288829919062fdc022829102ae139c04b80550cf6074464384b52452201c3f895a909450a6611e8063093a0014080853108ee0a642308c0106c719ec1ff429980b22c1458380dd180909e62ae8596847b040413c806305320a2c24e80051e66302c25c823d0ce646ac5b88cde8533040413c8cd1093a001414c80eb19190a660808cd10a62016466f83dd077509e614c849d000a0404799836304f24d721b1d1bd00c509e6298849d04f10a660808255047b11dc1ff412f9816026c64640838bba4532031c9af093a018c0418101025e3ccc5ff412f825e12740318083047a040455b84b506060f2c73194ab12e2302c3b98bf6847b127411e8062825f020c24e8063020211dc097809b06060f2c55b87730483302c10cc67507fd04be24e80630106040409784db1e663012097c083093a018c0808f3317ee018410c812f05a61a0428884770ba2482c12085752aba17742ca86fd2b9103fe03080fe847b3ccc04141f181b643ac278855a82431a0409041d78d020c0c1e58297008e53141f0412185e2103c3b940838202127404181d700c632f40f88c83020200fc090823d07c63002090c1010a2212d44a882990aba15946008c952716048465141f18106075c0808cbd093a018c25a81f118020a643398101096a07c45b88c008533040428884b524522544403855d0aca1fc464a822323c907c62b181f11929075e0eb8083020214c402c89371901088e0a68222847b12d40ab85dd13aa216491541d783ae020e080849d047a0a641b18063197a101c60084db006e017425c810119a24d24403880b0fe21d4404193cc880f04046688cbd08c21d8464143ffa4164a8a1b1c2990202332a17ac26912ed0a6614c823d05ea04042278cde85eb0d8c14c823d093a018c08082f5089e0eee2308c0a86c70a6411e81011d1e113c646431f9e5e1c0c0c885b485330404660849d00c608f466380eb190211845ff84b900ba19e442888070fe249844048ecb1b9a181ca8f8af115ea4aac95486ff0e0217dc417857710a508f624e8063047a040418f8c8719822c146658b0705320bd46024299a16a0a64859431f893a018c08084071906040423089af1801091e06f8f72847b08f4080849d00c603ac665810109be17440ab8cbd093a17740aa901b20f232542a885810ada38cc1ba812719460d8c3ec82d1060e17cc3b742418fe6208c25385c70c0a0c7a11ec9af02022ffc7478c008207065477c4101893a03dc081954f020208f4081849d048e012c288853108ee12749588ef9032a568c25c84b50482529a080c49d048e568c11e81030a2214c423b849d097212d462f8101187651a424794a6820308f40b380eb020108f6081919f1e41040e24e95a301ee12e425981030a220eec11e84b50972040c1ff92b1058a068c0208c551856107461d8187056a247220ec2c5034602bc27884b9096a4ac40208ad10036118c18183cb02ce21bc0e481011c464cb409743ff9e6612d425c81030a2214c423b849d18aa30aca53834b03221c0c16f8195048351a461d423d909649a4ae686c91ce20aac1c48f3306ca17bc23b8241047a0ffc1b489910e1211bc34586e915010ffe61a946918a508f6181847700c208f43158faf187108f611e8c348483090461043bb87761274ad180f709660ffc25a84b918be101e2e8860a87ff281c0ab806720f20f7e983901a87b717447a192a08777127419280f6873b0eec0bc4389832a40ba1b4c16b182d08f62418faf04790d260d189b68677175c0024339807601747e24325ab9a4d8a120d469185103f603080fc840f0b140d283bc812342fc945817d0556)))) (q (q (ReplayFast.packedGroup 6 0x20643cb876b20090d7e00780ee869f387c6fb8ddb1af60174137818d0262441c3ea823884ff147c11f82ab05760af41de8df31aba36ec052819d08ee550211fc51f1c8e210473381dd1aba569c6dd41dd8cee09bc01b8547267903fe62c8c4d185e11cc38840f581fe131407b8485047e18041af8de903ba04f427985e906be15a42b684ed0c02014c26286fb235618bc147827f0c0a184c12e8ad515b62fcc07a8b3884bb177446986af071a19720eec62f0c26339433b81dc847f1c1c07f84c5093a121458786d919ca19dc4e289a712ca0d3c22984bc81ff03fc0aa80ff01ee0974604860109b646ac31782690c0a338464e84770a32017401a836b203604ac11f436b99c211dc2ba87b9094d09c637e87031daa119c052425d99c203dc07f8c0909b60dac2ae85690bba09c4317863904ba0a6c1ba854e84e317bc2fc827086d703dc07f8c0900ba146423b84db198a09bc83c812b230608e21b0cfd320f109c63838b0f198a2c4c64e86f104de02943168703069609162da84a3046503fe07b848509b603fc300835f1bd215740ee83611972182464e818d1812338488380350262017498a881883bb15744d389c1138a1f0c43287f7097a464440a8cb92b4e327207fc4db01ee07742b685690ade03fc21783610c5e18e436b86150c1e0dac14d836f074e1abc3898f7f0e0a1bbc05282d1035e1dd41e740ff83ba15bc2b484db090a124465c842f06c21c1c2e98ce101fe027c06285e7059604a44ac895f12ce25742c7849f120e258c1cf86210dbe24ec432807f2b31077607b84db03ba124c24c8de90036005c217836109da13cc91387070c5e18e430a860f2b2a0a6c1ba836f07560e8c716859b0b9e160434c8391048a0b2c6dd855711161464138439186de383c38a923d0c4e06bc71583f92491091606182cb0362256c4b3890712a63d5c12241dd81ee1c1c26d8485072207741b090eb09e613d4276805101c6136c24282cb12b2256c4b384050f4e179a202d5af0d6e219442f87f71d5e12f42b3854b0aee04a44ae43618cee33920eec0e312ca26c44e282d1078a07744c3835506c2101435289c6872332e421786770e0e33941c884bf991603ec6704391818a0b2c4ac896712b656bc432885f0fee1eec25f86c912760a6c1c883a716d91b261378cc487234c6c14d895307560e44483442f8e0e1b2207fc0ff191503de07b842f0a1a1b9a388c03b0e4e441a217c0f7085e137c934809d008e281c2b48157004a1c42217c0f7085e19dc26f92690aba212c2f7954d1c821c742aa852101f637cc6bb864f0076490400687708aab347c67a855500761c9e936881c8e3b5534ae980652126051c38e852f0766170238ecbf5041110be07b84df085e1c742908725909617bc327800d230d1c8618f875a8e3b212c2f78d3b0e3311dc28c91868aab344cad38cf4885f137c720926910965534286809d00ca55b49458f5f212605f41558285028e163c1498703014a06741f4c5550bce0232104c50d008e440c26f926900ca3d7c8498285222e163c217870e81ef03dc104867707d2446c67243e98e0e3314104867719ca33841f484611d1e322a1f4c51908ee137c65c871919160fa407fc0ff031a327238cccb90ba62c4c0238b0f295a09c610a87c52096208c16982708e2b19bc0d38c8f12311c46094901a871b3bcc387420989be0e343008208812f48d41b580968e1f1c5439b438d8e0e137c03c8485071a12fc1658a92871b1fe4433870712ca27141a7c7c30dbe1b6c91686b313820e344c3834f138d1c1e15d8cc48a6b133c3098b430c5e09a42f785348de3119c37846fb899e05142bf901a8df3015c42d46f3827a13141d68b4305360dbc36c46f19e123b52376c5f528f512be03585830b1e12bc310870c8c2301048b14553813a143429684c524d2212c03884ad0c22495c1a685870bfa10a621485830e621bc42a984268dd717bc15d95808dcf3d44ab893428db3136c3f190450c2614ac00b86d90af618bca56955f1ee51b8e262941c88ab15ec63586111c2e3c2442a84550b061ccc24c87151ee51b8655091808dab03cc88685b48da719dc15646cb8aba0d7a364c2cb12c91b1e01b80008d8b11ac84046c3993e061c65644f7830613dc88690948d8306d429e46bf899e495a35ccd3321ce31b235ad30319851ac60478e0080030d2c1598b99076206147b6878300021dfa356c19119311aa6291821505c60acc82546a58b5a24b234bc4cf0c8219721e7c92112460f3c48e44a98452380a0cbc57b095105de0cb81768a9312ec2a44243aa9a090a0f2c2b503c9008636a802083e315bc0f8434d8db20d3229ac4bb0a6911ae1bd869681bb11ac06e43918d820e42031c22100c50e3e022872a866f0e3c19b44358cea10d234dc2b51ee91a5e1c293de8d23368c00246898a4a02922abc0051bad154e36a86f30d5e155c2a9859a825304a42c0467180d6134474d466f8872423c68946658872343c0da8d008cc7234c32e46619956327490d8c8a87e7069c1f9923c8cbb43548be838a87ab0f54052465580364f6a316c62d0149190636c93ce8b0b01c42c28c6a80431b14010462d83223272315c1ff0665189e851817487af189c54883d7153e0f3c5534627887e55cc54845858b0a12c230cc18d0a8507160e28d268c17015c89a44ff89fe) (q (ReplayFast.packedGroup 6 0x536c1428fa71de610c4387820b03423a02074ca39086240940744239836a3c42119c4b3253908c66d583511c21031e1ee80c68447184488d8d3881eb1774267845e81bb14aca4a40d788ea0ffa063c24501ea037406b82230462031c6e982b104664d5c70e8c5d11a2097a119cc710ba6386423b851900ba513c8c880a50e9a1e1c40a82c704ba36a40ce823319920bcc11c425d8ba606d40c186c103ee3cf43858504847302941638be717d228040ce84f3108e08cc11c8d73026200d40c689348473436c2f14233814a08845448a0b06b206346b940c782ce36a424780a5057a062424180c723aa21b416981b11e4d08c611180dd01ea035c63882451bde08cc10a82311c324d5c70e8c5d055908c66388dd304de00dc15d84770a320174a2791910f8e1cfc052874d0f1e032c20e8239046235cc095834712dd08ce13782bb0466386429691d500e240648a08e1d18ba3d9c28f88d50ea508ce0b38da917ce2fa428c82330906387405290e9034611b2119c4770a3209c4506422381ba03d406b8c7120de34da0eec59f06c6167206bc05901ba091407a82230466307468985d303ba035c05282c7290a4e3c1a7819d09ee341206bc3c50e063d5c0c784430cde035c3298131069d077602c8c1d00722ce468f82bb0bea2f748c9826f03ba34ec259852b0c263a1c82283ad0046005c5a1862f053617ac1d583df24da27dc279863b103a1c0c056834d08422204052423381ba088c837852109ea3132111c05908ea0374119825d183a0ac41118d3b167209c40cb82a11a7d088e01c84750a3212dc8c887c50fca1fcc24589e923ca15741118cf484bb11d418941978c2614ac7f184cf0df62d0c0cb83ad0c5e0a3c2ff825c8627148415882d92096002c32740fd896e015c1fa81890e9a1f9407e80cb1e990c164018f9b13d1096e12d901e8467016406e8233183a347c01c826f0bea0c4a119c0dd0a42128c8378c5884033c648c040dd848a03d4100823301ba0c14a418d36860b374c14cc52109e903765f4848f014a0a6469b845901ba38640638e1d08ee52c214cc5210532332488d83ba8533123c05282bd0532004c9e1883b1cd2459214cc48f08fe0292119cdef057615846e982331c32446c3088e1d17be34da119c4770a323a3c69b8be717d2010427390490ea63872100c29900b209148998473046602942a782010cee129a100c30505620804a428cf48a9f08cc05282c72236148417d84f514fe376a119c2331a264a1c40e8edd0d26129e88d8d3e846711d42908233296253ea239c4a7223634fc33b851f08e5129e89985212236128c23a8dbb1bee096c8a3429980b20a647a48d3b094e155c27ac1bd20660b6425fc75b0179129eaa784a31be50a6602c82450532129c07d84bf09ea02922a5c151297113d668994410c6633d225fcd130ba60af43818f23031e110c7ab881d103206c433787d70fd20fb41d793ed19ea401c182c5ef0609129e28c80fb1a3e128e2fa803f08ea43fa218c73908621cc2239c4750f6a347a14cc29904890d8e2a88128848b11cc12280f506c612460478cda86c711cc23a836288e709142398059097d11ce07a8cdc88b301148b144538dc2331a217c8df1cb909161ee824501ea10bc66e80592236331464591a319c91136295916c885f132c12244298a56165a210cd13282e33d2122c421048a3022210c0f500b23372206d02f02fa1492203c34b130510162768de929b61884783420b8e6e421421e820a87df001c1ff43159096499c2ae84b30629098e3aa842504c50dbe83680470ba20dbc4dd40ff81fe55c42c3937909da12aa07ac0f507bb19ec454836287ab1814ac343cfa4ae4b8c7eb4275a0aa09d21d3c1a11dfd0e8e2ee85d113750e4631c862f2b2a184c842436f8b1e473c276934286d7188476d434fa0de33d211fce1715aa08fa122cc8b00ae091212fc51f261a11320e6c2d908b105de0e683b902ed09163278c8a847f14b492b8c6b0b06161c2f2842905c108ce0de8f5681ff4d0c2768047098e39dc24c40f7881a0f5207ac0f701ea097c07f84c524d2157442585f90bde143409e8e410ad21bcc11986e3047e0ef415581dd0a420d3c6fb826f04890d3e7e7883b1c8d077668f81dd1a7d08fe934855d02fa068c0ca80a5057a1c0c2da8293102a19dc3ac8db11fb634fa07fc0ff098a49a42ae884b0bde143409e8e410de608fc13fc04d15aa154a11fc555205e39c402b817d055644ac11f40ff898a143409e92690aba212c2f78e4101fd097e07a935304bd08fe11f8dda84bf03d407b827f04be0aac15e84070779097e07b80f509b6390442585ef0bf249a42b4827f046615741a78baf176609c437880a507ba097a1a7c26f006e136c42585ef062709c44fb424597ea35ec5f986f104e202941a581910489077628f81dc8467136c93485690aba212c2fc85ef1c822b7462c8adb185e1bc415d8271014a0d2c0c885b5052620743cb87d704660c4c1f7427f89b649a42ae884b0bde390407f82b109b63904934855d109617bc13f850d009a0d3c2fe85f9013a0dbc297836b175e2ecc6ae8dbb1fa652b43bd84270b4636421b7c4db1c8249a42ae884b0bde41bc2aa436b806e09bc2b4855d0a5e0dbc1b58d77084211dc28c8831071b0b4c826436f8aae11dc9a5436b806e06340989107103a) (ReplayFast.packedGroup 6 0x82c02f80591b82016420e85d10a264bbc4078807109a1ff49ab8e05099e26a41ea83ce80bf031c07480f5032e082c2e882710ede08a415182d108ea017c0f48475037a39748288c6485a33494664823faade00341ff405f8ba211d402f81e99cba104202fc47500f2174428981bd1cba07a40ec8d9d0306427c8db8dff0012017c11f8d6683d306f423a84d100d628bca0988150aea505c85e81e91acd0a8e88d83ba845317446e082291a1509c62e885130e0609c46858d25250e063c73383db101a19d48fe841122363052138c5d1038a3704114c4751cba371c88d85351889082e6e28e0300b234a40de85211c0611d40e280a5045215d405e8e0b048a318c2e1820a848b01ac2d340bd9a52045c3b18533017908a60de85212825065e063819704520164358422981ea065c00285d1018e08a40478e010842349a114c0f5032e03a406380050ba2144c0478e0118c2349c23a81bd1cba3824273944b038a1dbc11481d91b32060c84f91b71bfe002402f8d63047f44540d2854d13d508a627384750eca1f1440a875b282e43146b1805503d32c4412241c5a50e28bc40a419781ea031c6e28e031c0e11d402c8d2901fb06f428c8fff22f503d607480c701fa03d208fc2ab2b1503f69a9844f01fa047c02684c324d20274286884b0ada08fc2b4855d0ba217740cb81e9038a1dba0f4c5d10e0603ac40a8e67101a4a5436c8d2b07ea36720cbc4c324d215b42b4884b0bde143489d85dd089e39c40ca82ab2b02065c0e2c46725be0a8a0cbc76f06ca1b646f18d670696064450a411f81fa174422795cd0ede40bc381817d0b66399c40685d122d6023c5e285dd0966212c9348e410bfa15a46b193530546377c3b78365080d03d606380e904e2071407e85d101ea047c62f81970bba119c96f81a30ba2144c227916b1012201c40587590ea208a40f489bb018a3322114cd251e9e06c490e87d9025635b486141e990da11b477141978966177422781e9032e33241b18e0483d3119c76a86fd18be17746ee8391229e00dc2f782d0823f03f42e881c5089e3a0c23a84bb023e3974632411f88ce3b5437e819716863144134803f0bea27da07ac76f01ea047c38185d122d613fc404855d1e5e0d442d98d9702fa06446b080491fa9047e5de876f0e0617442ee844f0966071c6648e0511f217143bb81910aba41ec6b040f58ede113c08f83050e0617448b584ff1012202c2ae8f2f0ea20d441148039273e17bc07a411f88ea1dbc2e885dd096612ec56481c718ca19d42e28aab023e181a0e3c6fb0bba065c30983ad0c5e3bcc2f588430e71071607e86b1038e068c07e81e9038a0b1c047916b18c2202401c87e71e1a27a46b141c580b2071407e41c785ee03f40f486b10ede1c0c07e804b00b20c1404784ff18c2349c6b1855d038e05348048d9885ef03f40f486b105ee023c6ef42f7849e1dba0e2c08f038908a661391dd186d071663081c51bbd07a611481e918bd09c62b080e881fb03f4ae68270854717e437842718ede40bc5d4817d032a35946cd82710986381c23b8519252109c66cd870324d215742da88151c6a0bdc7b640fd8ac203f41cf8c631c06016469480570a4211d4227820b096609c415181971c1614cc96781168547119c76a8c631c0600e46f082a3229d0e7e70180591a52318c254820b807211d48fc874d0fca398c24589e91bc21574a3b8d6481fb158470180591a521dbc07e8c6300ae148401c8475073e35940cf804904161d943a687e5102a3d3424580cb01b2366c1a885a90d410e7e290836f88ea44c4401420b8df617747018059179a113c0cf814d06de065c10582fb14563bca1b7c561096641ec2b8876f0e06380c63180391bc23e14151c2a305a309a44fb40fd98c6380c70384a90a4200e438183051aca067c02480fd029a366c529855d24ea122c1f887e484ab068c28040e9818e113c16880e9196217541b78c01073e332c0478ccd0db209541ee8cd0873f016425d89ab19050dbe65885d50a26023c666839f0a762024797843106de332a218ccb10b4a505c64a442b9cd63192210c1bd20a1107603891410c350f7e36c8dc70cea0f764548e5c8777133c8a08613208a015431785750bde4b2460a85491a490e8e33a836286cf130c0a6856f0b3d03a606380e905a2177423381e3078a17444cb83670fbe218499889bc81ff41b403584c701fd0b460638cce81d3031c074876f0746333c28994651962332c94388151cce1d643fe880d05a230040478f2521ce333425992e519050b46a3282d08747333c665808f199a174422785dd0db209544dd42d18ede023c6669553223632f4168825519a20afc21740e980b2031c0748ccf074632c464184d518010e8e1be84750ede32c40c785c522363342074c0c7089e333c1d1837d090a03a21d1c0c7199e01641be83a31906095429a8c00873f446c12a437d811e33321bdc70307b50d8e47c8e5c869f385c5f2425d8baa09721a6c08f19110cfe82a93950bc50c4e148870c85e717d4a05918083bb0df41bd807708550066148804502ae3b1c2738019004a0772150c34714910a3eace85e112fd097619f8a10848b0104acd83e0826b13c482a411f83c6038c0a689e5026a0e7c3bc811e81d313440ab85dd20361bec4ea88eb0af603a426881570bba23ac4ea86fb2236))) (q (ReplayFast.packedGroup 6 0x36405891e909da13c482a865c84d714c4227826b17164e14002426b8a62113c179822b02c209ac0478f87073219941c98da68733175c28b808f0d020e5487381bd0eb61d7c3d0878b104a071471f85cb1c1a35c438582c5033a012405884ed09e652d472943958a56133c1b1c8d31f550a3e8a08017015109ae047831f1a6909661d8959082c314c4227816105e508c6706834f1b4d05861158161051e08c4002833b011e2f9469a8e1b00ae439c0de897f0ebe12cc3c58f8705163f8c0e28e3f1b4e519c7068d710bfe0674851826a8463040c12c8230851f023c6f64161845605841b18395063e015c14782d11b6d0e566f88dd50a2634e42e881bd21ce015c3ad875f2ade3cbc3c588250ce64a1c71f85cb051638446ba870b297211949d7858f0e6d0d8e33283150a260e4c1b1934d06da015c7c383e3145237221b1c66507260b141b1439381463404ace85e11fa10d8e18f80571f0e43846db80110d421a9c0be8e9d075e11949eb43159baa34e47c38daa82c308ac1188259020606542e881611bca1c0c18a88a110fa22bc0c8871f1ab63c0c73d43159a36015c28b920b0eb60c5405d416182c24ac212cc25906c6367c6c68d010e060adc1618ef9111605f48fc8391902a11c21b6c34f1a590d8e289834f053e34b41618ef900ae070c870828b0d0218ac441434f856e120a12cd089091e356c68d8d8d04af061c31f42319be234e42478ef902061744118817d01aa36aa115c22b18e63fbc00b92d718de11dc28882571892513c2168c6684af059c9588c3b28d205aa115c25704b2023c1a783631c363f7c7f782f100da1a0411591b5058a0cc41b681d51c450d8e1c885d723aa0b4c2898e530f4a2094a59425984ae0d8c0b3812104b10db66d38e0d056a0cf212cce1b0a2636ac23b805d04b23ebc8448d7486c7059c96b91d510da144c6d582d303620ad472984830f4a38443c0908920ee35d212bc363011e095c1b643919baa4b5c00242579df20b0c2018dd50a26095c7089287056e286440a4257a112067412b8d7486c70d8c23b851107222e9c3b98df08723059c24782c30dba13b4279825919ae0bc491b436386c60db66f892d71bd90d8e1a78167091e0b0c66b8e111b560d3615b833d8a26120a179c33d05e50cfe07289be867b26fc403867507264f22179cc0505e63304298844f19be0cfc64385172a1208542e8834d1012201c5178f2f0f421d6465a82a71fb63d3c1b183af194e06c46698a55067a1ab42384363811e336c28b8cc10ba21a04a848215069a202440387a10eb2394c1538fdb1e9e0b4c1d78ca7036246b47f5434d811e336c583855f0a6d0cfe04792d719b50c7e5999384862f023c6378ad127090c561698681081e4e12179d4d705e6337c669867507324a8217bcea51c7d0bce0478cdb05a30a2c3408b42844f00fc8bb41e7819e00f40c18543200e089c0f38e8a84d70cfc7f841578e0605268fb918080330064230826b0292573402f867302ae08a40478ccd191209146714157803211840ab826b02925734114815513aa177491585690b02049c3ec8ccf1916339416e86608293052423080188547174418a427181f200c20a4c14904d70064023805f04d619c20a4c56102920df42b08cce84d7188c3148f0709da4de20a4c019008e017c26e81490ce2188c3148f0709da3f220a4c05f00320524114815513aa1574135808f19aa338c64483d90d2509ae0528ce519c2322c64e87211e69052626e884b0c523fda00cc0190292380c0478e012266332a0a4c5610291083e83591808293052423a805f0ce60ffa0a4c019199d009e28a8d2a803315840a4801900be009c64c8b0700ca01f433981571d8e42cc2ee89d5229609a446b855d0cae083c169843f08ce0c5c669831f0f61091628b92a11f9e201a00cc01902924d1464341498032017c33982292a9e11d42e892a1101239743f384528033158400c402780ca010c0a493048033337402f89d50bba055c2ae8673004e33140228313003108a633e805e841720243d086b48413023c66141bf8a2212d49b8935e81fb446c1a640e9807e0bca05ec7631459017e05e80e900be03d406380fd011e1434227827f000a2f141048c61037e366485290eb1ac506fe0478bc5009a143404e84db21d6440c9348d630b4615740c685250cea382429794ad084d03f606380f51b8a2f3405e80e900be113c104827f01fa381a0dccf651c7d03f6631805d0ba62f1c5e591891aca063401a813101fa1d3c3c48081218238fc0fd8395096606fc0dc92690aba4d4c2d88de1103209ac3b5836d01e21f7c1a5844681fb1464a4e40bd818e03a407a805f017a03f4105850d089e130c89d92690aba08a4676818d0a4a19d436c8d2a8453017c07480c701ea02f407e84c324d2157442585ef04165194114902f1ce205f4155912b0b62560402b8815089a3192114c05f01d2130c934855d1096143489d80c701ea5194026911b095e0e8c6b3818d2b4a16c400691f91029082ea32844f07bd047eac0811f0a4903f60478d27000a07143b785fb0ac63664259909f24d2002428340bd80be03d407480c71b8a34a407e8e071a5206f429085d30a1a130c89d92691aca15740c685b12b4a2054006916d017a14ac70540fd88ee03f20f4c5750489065e3f2918080bf03d407480c7032e) (q (ReplayFast.packedGroup 6 0x34f40e38cf7040e04dc69941c7811e34f42eb80350262130c934855d28a644348684179838e1434047817921d633ca0e3c179214a00120bcc531089e04fe295804d098a1a0430988d300e652b475a411b8a1a14c4227811b0146175c047813f06fe12cc11581c7096608ac28681788457023c2eb8035026249945908d07270a340a09fc0a3011e143409f8179038f43ac6a24179a27635245a09384827f04c43058ea119fd046e2898531089e046c381813f02f2001419d818f06fe12cc7a18f2482f3071c286817922760e546ab41c7838e001419d81e589b60dfa0e3c7030986212c93485ef0aba0e540fc8d211b7a015cad2413f8e0601342868f7d02fa04fc002833b06fe1804259849b0aba1a420bcc5d7026f130c1bf411ba0ce1eac04781c70a1a0274298844f03ca05e409b8bd71ad6212cabb8199023507963d5808f03ca05e63d58531061605e20e3c7ab0a62113c1de8199011e071c6b78d6b169e53b20e3c08f077a05f43d581c703cb00141188d2e838f1eac298830b077a05f40bcc4c324d215742d88395102a373c3ac86b8803f0bcc00f851502f208ac0f2816718760d3c0e38c6705a64ac416281a3002e537405741e585e6007c0bc822b1832145417181e51876071e1a78c67058a123c0d1908918aa30ac10a82b5030e071a0f2cc190ca2040c0ca8c5503ca1bf43818c6708de1a2c1628413065e0ccc1dc8283060108ae298826b00b631bc11582df0d7d08ae135853100b631bc8ea82d31892145433a822b212205aa115c2c5033a422477c8c2b18aa0634115426b98923064119c5d7252a06de517880682f3007c1798531089e05e40db41ff8ba221b40d890772a221e042ba880d0466495a0bcc17904d6059c28a867503fe0bfc0be836d069e061c6f283171ad2085415a82d30092412c054832311510db66c68d9f08fa20ec7348e5305a647548c88da685ff0bfc1a78de5042a0ad418b82d31ca6412c3d2847700221e045d68e0c862f14c48ea8e0d294e1efa0ffc67502f209ac0b385150a623be40be82ff069e17440ff80711c1a529c23b92d483ff3be436e84ed018607fc81842ff86f6367a135c16725620b1424781a32112005c05784ed1cda0b4c33a826b05fe0ad472987431cd2203c41d864b0b564a52135ce6d05a6145411593d9174e11b4362422b842a0ad40e3c8b9209505e60e381790cea145411580572ab21d6c765846f206209ac18b422b86da34020e3c179058a123c0d19089038e08ac02b826b05ff36340c38d5a845734040c38cf0838f145443e891d056a346c7ff955882f305e433a8103038e015c13595591d9a0c5a0e3c6751a3634b43de847c82f3065408192b1058a006c05784f102ea05e40d883af0cea14549508809100e1e843ac8bb10172527c68d41b7803e145417981c7036e08ac05182ff069e372217fc00510da06c405190891aa241dc3c1884d05fe0b7e29680710afe1702115c22b05be367c18fc51505cb19d4323422b8a62016c8448e9d04560b7e28a8675047108ae2eb8da71a8621b409881b103e61e2c4069294836f007c0db833f1a1d06de179801f038e175c94a8809036e3b2c40387590cea0934aac8d2c836f175c16281b70cea0ad4345842e836f0b142eb9295100e1d644048f2f0a2a06dc0d295591a02346c0c18ffb06b24a3c2d941b78a2a19d42eb9295101e213432d88110f1a202c3a888070eb220243b48e9d063e08ac7c39297036e0b9416f8d42863f145433a8d010cca3c4217bc0f10ed62064883423180ae44020e3c5310cea071c02d823105ee4a8c76587a108fa4b9c70642f7846214c402d867505ee36dc6e48ef90e0605f41ed42f78cea14542eb92ef10122044765878d062e3be40cc824d1c1a0bdc6b44317849a3792118c675058a06748448ef904620ad444583fe8463356c6db85d1031a21f472e41c7838e19d428a833f04610b7e02b803502624df404084c103f508ae02b822a8463343c3238d2c838f0b140ce81c704620a8602b826b856a0f22118c6750a2a343c97782b510123b2c3d092ab23361194a7441c7867e071a115c67525f249320e3c19d058a023c33a85150ca2027468d8d0f1a6a012c50085d725de13c440488110ed21e3414581c719e2036482a8fa10602528a0e3c18d1c7e06c40ba80cb0542195200fc531089e007c18b8c7282c313c4882401f8a62113c179822b02c209ac00f8d390a2e071c6d58231069e3842118d08904ae35d20e3c195038e38443818231009239ec06c84f11f9a431c0d888af204108c670882df1ae9071e0ca92b1058a006c05784f1056a05d444581b12041007e179826b02c214c4227822b003e145c047831f072608c41c986810a56133c46981c687271a0402b8463058a27c4197431f811e0c7c0ca868100ae145c10a82b5072a38343818393009239ec06c8fcd09da13c427981b1220a555409d43939c1a35c416fc2210696064416f431f832a4ac41628315002e02bc5f284ed0c81007e1108513063e34d423b805d003e34041b690891f5e33c200fc4770ba2144c59983151a5a1c0c3b2919d102a157423893f10322007c6784315832a1a0423182c5015e0ccc22b84f125b509ae298844f05e608ac047826b17da375469c83151c36175c26790e72b3a06f43af85750f1642f40e28e3f1c2235d4162819d0092) (ReplayFast.packedGroup 6 0xd3c620413782f204dc605417981d605e209dc2e3056a0854825800d027505e65fb81598cea14549508123900e00a63ac82e326264442012c515069d000600f800100520094087c4c324ae15d443681b10ba2043c94a411f8ab205641ab410f8462201a083c4c318d6041c0d6846c820f130c028856f093218743008468805300a401280eb898a49a42ae884b0bde030633a85d1023d00a601480c10a2a0cfc63f82e51909030601486750a2a0cfc6428703049a0d3c4208c7d1cce11c40be81911df631ea016c4c3021d00a6014833f18fe46f464086750a2a4bbc40487a1005a394c16993a2805b19d428a92ef10121e8476583c505560b049558c811ca61a2c23289c5005a266a014c33f0cea4a844048ecb296e0ad48de8c80804b50d429880290cea14540128e710a1a0aac16280c1000a0cecac086470f59030601480250cea143402680ab02fa39c415584db29160a4a012c531089e14c4146800509b619d428a80c119aa1c0c126834f056e20ec4208ca91cd2399c0e580eb020e157487e80248183136c298828d000a2c2c28a80c1004a014c300828b0582125c7bb93c11b2a3d4a060c531051a001423186750a2a194401b93f10d162a0492182b51616048c654846309b60cc414a826905063b8c0608f590046005c02a84ed074e125c64d85ef0a8e3eba091c4630396511c69191a127b2008c437411b8b1e2852083d07123360b4c1d780e581823d640119522805319d428a8029000a4bbc4048f2f011e0cec0728c891e4634bc2fd8d032672514a072c6750a2a00a400280e525dd00a628a808f005232241c495cd1a060d3c6974029811e145415091bd004b330c73883892b9a0aac0bc8d8e8003007c298844f000200a4012810702f6130c08d82250986495c2ba811b0a26048c64f8131031a3a944e741238986046c2eb8de90bde048c66c8703057e3ea479141238986495c2bd8e171bd23dcc635861d0c42014430b857f0aea046c289852d221232b40c181b5139e04ac73a8455024505ee65d814b898a046a091c74b0cb9046e6358071013e1434026937f24d202ac88f827110d9041e012801f000200a4002833b01b7023c6718e71058a079470a4025803e0004735801f000200a4298844f004a001404782f10a5e1a0420783c71952429464d80510ade37a48758831295a3dcc278866b108e036c2ad86150c4215f473a90db06563bf444081aa804b144c002808f06760bc4297868109b6103c1e38831004a33549438815103e1ff43c68107036207540e981771c7e52f42ba8c9b03e23dca083c52f05e220c4340840f09b60324011801700da52b4881866d0cd6211c278870b0c1e52f42e38fd30aea046a012c52f05e220c4340840f08ca00940ea81d31fd900961788681081e0f1c26d852f0192041c00b80250ad23f4ca56841a823705ec37a8246820f0bc4207852f0192008c00b8495093252b427885fd0bf23c540bd8ff102ea0fcc310858a805314c4227811b038e156408391d505d21504436852d00e2027c286804d26fe2ea481780290062048c07c92570962187c93341078a2621b40d88541195a09ac1a78c9f19b2052c1aa81a129ca041c2c185f6838f144c1798e712b9a4dfc5d48389205e0aac0be822b08ee017417f81c7069e3ebc6b742ff8a2636943b28703072108ae1158dae85e717442898ce308ee0bcc17f8cd90e061b2c8ce42ff897211dc3f0867305f90bce25c85d1198e0bcc65682ff19b2062426d85dd02aa06b450d42ff8a2600dc02e8477204e3ebc06583a7193d0bce66384b908ee144c1798cc719b20afc28982cf042a1f84825867305a64f52179c1cb1a46118ca23803700ba11dc58d9027019621bc8d042e1a56e1b1a135c5d10a2654442ba85f684b3144c2e885be84631ff40bbc5130ba2172208dc531089e0482000c01f000208c408d826b02ee08968de8cc682ef14c4227808f19c6131401b805702aa327c12c817719b21c0c0c8847110321d441124259993e32b4361863e82ef118c58d85dd0d164fc4842870502ed08969f8868b08de2a043748e810e1241e42fe812b044a51e20bbc17710de13c412c426b846214c422785dd0d0a11bc96f84db15021c5c389826b0bf20b840a291a11c461854a8e426b8d0a11bc54087130e2e136c2ee92df297a18bc0a2860f06c1096600d91028237046c00f42318a620004227811b046232ec0b78c9f1f0e32b458d8de92b3a07142ba825919b108c608d80010a62113c1188137000a3e1c0478c9b195237a4585959d038a15d466a825983e218da118c05700e6001419d86aa823714c42278001023504fe12c8f22826f14c422780738a56130c46986810c2618f475a807282373234047839519110006298844f023640bc0be8e7105860aac02692b10a1a39ec1c480010a2e023c09b813f0c7e120c6b7422b890638520e3c34f1bd504fe04785170c7e04fc1a78d6a82f3120c6f34137826e36bc6a48da51b261c0c83281f8826f04dc09f8d44826f04fc6d081371b1d00060bc800119ee33bc1a78511027e33ca000c035038e348469992b70001071e09f81c7045611dc288833884570d3469741c79a3a14442418d1882f3339c67f8cfb026f1c0ca6481f88237046c2868531089e04dc7c3800504ae05e489d8d5682f33e1c09f8004826f05e468a85d7011e))))) (q (q (q (ReplayFast.packedGroup 6 0x7940008531089e05ac9588017044e12cc74382c5034602bc27884ed2562005c00d846303c2150443781c9046a05d20f0d2b1002e0b140d180af09da089c25984ab095a1904247908908c6090430b81e108660cbc311832883c307849d6424188da1562113d2b1002e0b140d180af09da1904278801b2112118c113854110de07240ba831508c608d632084cf1c4612b425583290c2e53d49d3422790360a3c112cc41249e30c20b5c24703ca0004298844f072a058e23a824080ef4d642fa839a804b091c0f280010a62113c01285d1011e01dc289870308ea0adc3b2919d1076201c326848722d501de1ca8c68807f0adc507402580ee009401f824703ca0004298844f02c605ac289822518da071460f42258cea4bbc403831f145e0da20b5cc4f188e0adc381829c82c7023c0b58163044a0c7c63b422582c6175c23a8225063e3af4381851323390896a83822482c711d462780052932482c403882304b101de12381e50a62113c03b808f072a301a03bc03f03ca300c0f28bfd063e302a012c23503ca00fc12380010a62113c2e8807708ea023c012822702c609ac16f80c1038a303a16fc4b3159a3eac6344227804a089a135cc11188e028c28b9290804b023c0b5802525ae001419d80c118790096012826b063e3102135c5d7018100966278025014508d60f2803f000201dc5fe8bfb08ea300c2898b94844f174423a8227046a39740e28c6c846b500460f42279cba313a0b1c0770ba2058c38187b70b65058e6238c392b1e0da203bc02706e2311a01fc24703ca000423a826100ee0da428b85d102c630e40818c53007e17d43b28179042a20ec3c7904b046a4aa41698269201a31b20b1c36908ea070cac48c290092048c9ee819f0556314c2fa8765100a20ec3c787e50f0a19348c082270b5a058a03bc261048e0794000826b02061c0c03b85130ba20b7c150c2bf0bea0a8216fc475184a15948ce42a18e0611d4138c765272101de0b38195020601240918e7b055613b427884f329e241540e483af1e820efc351829d00ee09c462d429da5560a56a4c883a84e317d434d40778d0224f4333821f00ed09ae23a870304d60d3461085650a2617448ce426b8e0611d409193dd05560d3461a85130eca17d49c84261848e07940008531089e174423a808f1cba301c1ca8c0a848f047c06b80008473012404e819922fe0f9c05442318dae1a5434f86030c61076e80c81db10d9089629680711c2e02740248127044a4ee20edc1db06ea1a5a115c07110da0b7c2e084ab0962098424042258a5a01c4024819901b217341f0911f0b09049e038852d10da17040938595090101de309807707c107fe0cf814d010507960f2800083e306c42f941e589763a0a0e3c475043106b61f582368357023c6374179856a0adc14f4159801a3eda09fc08f1a6904f682180f0824701247ad40f5857e5602075c68b1501007e21c8f4e8003000400f8c5f01d6048c07a811f182a145c2e8853b10123b2c73882ab011e318408f84c3109617bc32440f58ca2023c2158c6081d7000400f8c5f024603d46328515027a30dc33a808f18c203ac11c8c4481d72ea40758c26827b023c630850d02ce31142e88675252a20247978ecb1e461dbc5008c5120ca51ea07acc650ba203d460a41238002300400fc01f0002048c358808f023e4a8440484db26a63b2c4258ddf0bde51ea091c001003e0df2060c183056e04fa00fc01f26ae030200fc0c1003e00040918e05027a370428a8531099e495c2ba815903625044412880d0c364a820acc9a90c0a381428a85311fae0b4c30d829d25dd04f629680710a62113c0b391d510da40646cb81cf0c3603ac6b0819f08da25144d44123803e000466540c1803e000469280570246030409e8dc081833494665852b00ae145c08f92a1100e1d6405c81b1243a065430984cf22824114011857502ea140c060413d8a62041cab74123803e0004702800102b2349207ac51702464a5200fc001003e39ac37140eb8a2607fa013c18f0312028a00fc001003e009c286867d0de5030628b85d1254205e4403401f8002009c00f8e71055603ac6958d0b0bae0302075c001004e007c07a80eb1b8e3e1c6ce40f5804e143473885fb027a0b2200fc001004e007c0758d2a81834194ac0401f8002007c01381ab098a212c93485ef0aba14c40608d9d1fb617443ac88070a7619cc07a41ab80020e24013c5310452009a0bdc531045105e63ac87fd0176171c169943c823f14c4083c67300bd009e17d8c8319a25564171875b111e482a00fc517004d0006298844f003e0004083811f021e023c286804d015605f473882c502d60aac56c8179000a0cec1bf8f2b0ce619d47f38c7682f339c4162816b05560e2419e8c3c826f300c1a78bfa823f043c0478c1b023e30f409b8c692b9a081c002833b185a563c0c181aa826f145c1a7411f98360e242fd8005038a31a2087c08f180d041e000801f026e052c00f8001020e39ac09b41078a62113c00f8001026e302c0838531051a2ff2083c5590a8221b40d88107023e17dc2ba810f186216e4620411f8ade047a083c541020d04de298844f02f204dc039817a835706cc259907724d238d4815417b983e145c26292690aba05ec62785d706fe31b42fd8207188230c40d9834128a505eeae68c6d0712) (q (ReplayFast.packedGroup 6 0x3740de911b13e6337a0abc5650322055a0b1c53100020c0c00c867b00d600140478ed110121df40b18e0d290a0b1c6b8938f1dce06746d341e79df20b0c1c741638bae19ec0b141ab858a06fc33994ce82f715940f341779e6600020b5d22f2445043e4c2861d130d0376035849081230244768406b8a620374114806a81ff102c95d40dd8002029c035809389ba0a5c34093672a165314aa14063997e018c66a408581ba0a02035c08f01fe01ac2988001010a026c00c833b1c1219ec0498ce281ff023c07f40938a1a019402384df1ea2025404992690b1e18a44dd40ff80d60004042809b01fe14540878001010a026c07f80651ce2090c164410f8a62000400c8005199a284c66a40ff811e021403580ff0a2a14c4000809b00320cec087850d25d6377c11a8a10821f145429880010136006419d8ccd0cf22844404880f1d961e844268485042d03fe03580850442000404d8065013e011c26f80ff07663d7c482884b24d2024c2c78147050a0fa207fc5310002006419d8ccd0416284206ed35907350216042806b000a036e29880011e660062042c0850bae01ac04780db1c12540469e40db811e02142eb806b01b60374693850d011e0004aa68f510dd6347206ec5d7252a20247978f230a2a40dc2868675011e0004aa68f510bde560415583bd01ba06741838de681bb164415d8d8e81b7023c03582331911021604285d700d6036a042c67500d6021473882c50a2a175c047853b10123cbc06e8f231a5d037628a85d70a76201c3ac80010a2a3f649b3408580d60212045c45d29a5021604780851912000426f8601052e14542eb853b101e213417190ca810b14542eb853b10121e840478c892afa330a035c0ff0001009603584c720a500060128085011606ac2e8808b010a009400080dd2a02306206ec08b004a0004042849d0cf601c49508809100e043c3fe8c7302d615d406e416b8f420094000851302ee06c47eb87c505a64ad2087c515043e4a52045c10f010a023c60385d1010a023c56b8ad3004a000433d808b078a573462592a110123b2c01280010cf63d2c380816a8117023c0428025000219ec634808b02f5087e404880f1d961e844268224821f0214087821f17ee00949a28000844b0094000867b2606085a0f2c4c30e4905ae37f816a821f130c087416b8f423b2c2898025000219ec15893d10f8a17bc009847b08f20a8c8b382a70fb6060c16b9480821f39ac042816b1816144c6358605004a000433d92a10ba2203c403884d0ffa043c2524163857a091a042c1630a26092c0f28085004a00048378c8c810b0794289808f010a092c6714085804a00040f283030dc602120f2c02500020c0c2988229044a079412c805703ca144c112802500020c0c4f180bb0eb2201c01285bd000109660128d390a26092e01280010cf608d4950422583ca0094000867b043e144c26d9353109617bcae380250002023c33d86f91a39087e26292690aba0094000867b081907960f28225004a0004047824b060614c410f825883cb08940128001011e092c181853103ca09661148e1a8497133c9ab802500020c0ca0e422589b64d4c0b5816324d2157442585ef004a000433d8531044a5734817817d0d1200942778000848f063c7954217842e4f4210fc515004a000404783030442087c0b3848f1b4e38349288482843f0094000867b06764a84404880f1d961e844268515011e0094000867b250a085e16d8f4b22ce4fd43808217043d089619d8025000219ecae3808f004a00046fa82b12b0105ee01280010cf648544048f2f1d96098a0b1c02502f6000205cc07f12050216012808f19b60094000808502f6337c6438517203e40cc3ad4085804a02149ab8cde810b0094000867b05620fbc0428025000212cc63586050cf6058c4664085817208840128001135a2a3c4048ecb25561aec4058751100e01c42968225010a00348884225811e19ec136821f05aa510a10fc8010c1905ee181817a817302e40128001060614c41148cde8173009405c800083cb00940008679011e0ab46f6416b898a212c635861d04fd058e42686e4821f0b4c1e740b9876e3302012c5d104b25404012810f048e0b140f285d102d612d412c851708ea092c340822502c606f43e2876520461d6c41188150f0a02e451885cb282e3b8402a82d30e1630b4a518c3d0cd20124141828b0c1e087c1f0416382c604541ca422583ca058c0b584b3022a00145608faa82d709649df82590a2e07940b185d10a6e20243f38e6313d2201c0128247021e28bc112416382d64d1412c410f84b2145c0f28163021e023c13085d1242a201c5fe8c07085209aa087c10f060605ec0b1426ba77e09620b1c1e502c509660f2853104b20c0c02c81c70452307a12cc1e5048e0094298844f04c2092c216808f072a306a125c26102d6009412381e5038e11d46278513211226e461841e58976108c0f2424197b220ea11ad30d10110896621824b18450786295836282d7009412381e5000211d4298844f02d6043c844848f0a26078425a8c2d18ae159410741e1858a068c844848f015e13cc2768463044a078418a8681244d07860f083d11cca3092112d2b1003608944379086844b144c8448463044a19d4a49410f82d6079408742278d023fb20f0cc3d249e30b20b5c025048e) (ReplayFast.packedGroup 6 0x21e043832c829f0b1405240878d0e0a2429384e5010e4e4c976806900ce053c27994e2865b1a1c272829727e60cb487143b983060c2a09ec76f060e1c0c0c8834b027a19321b2d0b106ca1b3493343b7869e028a1d9cfa3056e1d1440e43ad833a02921d3c1830366543ca2943a38f8a1d6c7ae439f80320ba21cdc5f523020afc06843998ce600121c9c48f01490e460d8813a871b1a4c3818e28845714b41154127813e049a09dc523027500a6291802884bf19dc12f437386e611aa06fc5a101bd09d60c9827486fb0d3c052437b99aa0d3c65443718f5255f21b1c52306c50db64f089dd079a276a1b4c26928a10d8e1718e592af902162f7808481ef0d5c05d4001800203da1b0c0011ef10d5e000853286ab00044f74353800228da1a6c00126810d0600093ca867f0004919433d80022dda19dc00115b50ce60008adc814b0004052432980022c3a191c00119c90c7e0008dda862f00045ac431580023022189c00119710c2e0008caa861300045fa430180022cea17fc00109790bce0008e0285df000470542eb80022f32174c00118e10b960008e1885bf00046e942d7800234da16ac0011ae50ae60008be6854700045f4429f800235ea14ec001185d0a3e0008c9c850700045ae42818002355213fc0011ac909ae0008e1c84c7000463c42618002371212ec0011b5109660008d46849700046824247800236c2122c0011b2108fe0008c3e847700046d642358002366a119c0011c3d08960008d768447000463a421f800237ca10cc00119c1085e0008e06841700045f84209800231320f9c00118c5071e0008dee837f00046f041b7800231620d5c0011b7505de0008d5c82c70004662413f800237da097c001175d04b60008bb2823f000466e41158002333a07ec001162503d60008cf481db000469f40dd8002344a06dc0011a3d035e0008b38818f000469d409180023072047c001191501ae0008d2880c7000400c8dc4801706f4a7f40058606031a000c06b000214c400580630032047c04880db000a1844289808f1da2202411a94310445023e03580d71a1d001606d8001011e018c08f85310032002c0b194330009036e048800100c6047c005806b025a036c88d86111a4a50e469540db812214c4031806b0002023c148811f0016036c02c8f5f1c0212cc3df40db80d63494a378d2681234d1428b8063023e02442988001003251940db853a8123018c08f80dc811f018c08f85310002006400580db01da04540478091133a3b4440488071d96526407e40918a62000400c8115011e01ac07a8ed1057620243d0823b0122088c2768d351e6e3d8208ac06b0002001488d86111a1e34242248d1481db036c031811f0a62000400c800b0a265194076811508ea26740df8d27223639746954115825a01ac0008d250c22380423b81151c0a478451e838c822b01ac00086111c0211dc097843500d600043088e0108ee2ef42988019022a0104259844b26da13b46b090bf284e06746cb412f8ede0c2477b412d8a62000400c80050c22342a07ed3f929823482048c08f00d600041118e1b1a6a175404840f580d6000468d86111bd903b603580010a6219144ce8d1681b7018c08f823f0a62000400c806b000a446c06e824501b6375206ec0010a62006403580d71b81036e18e8dbc80c7002c03194d700020b0c1fb406380c6000404d800b0082122406d8177000a175406e82c521124e0c0be80ed1a3a33cc2fa854281db000484485d5052e12d40d5800101360ae467540dd8016018c00080410912026c28980db02ee001423a80dd01da34bc0ab875719e503b623a906b26bd0376a2b829e81b700040208489013601ac09f40a9858a533a031c00100160104244830306860a5c0318177000a175404784e72a16051c0ad80950256015403490d92ade05f433990bf015213b427982c529c6071470a40638002010424482970cea05dc002956f00aa3a42005c0010a62036c4ce800b0032047c047806318fe320c6448ed12236132c4048c8d28063202031c5310002002c00c808f00c6132c1be800504ba08a4671406381b6002c29880010032047c03180ed1da204b406e880881db0004002911b1975018e0318ed104ba202465e80dd9d961bb2031c531000200646588837195d002e000853101b6267403c80dd00c6002ca3180fc8117022c199400b8002011414b81bd001608cc076911b0626536c09594ff193d03b600084e7011e01141818343052e2c2c6718681291e119417582ef222e0d4c90c400b837a000402285d5052e08cc27380f522360c4ca6d8cd9193e04ac01e818b28ce07cc86c85ef0f12002c00482b71d961da43d082a701da0f4c32640f5811e071466a406381ba000429880db133a01e40318c8127d603f2031c06301ba1754000829701b6144c23a80f5025a17d4097911b29b6186464f412f811e06f42ea8ce30d020ad43e28765104620ec2e5864d0e161bf4a4440f584660372031c0dd0baa000429880db133a01e40318c81190a17d407a80fd81fa04ba031c0dd0002036c0e380632236071466c4063838a018a096c0010412446c66340dd8002036c23a8177000a446c10c8cba81b701ac000851301b632d406e811f19963b44047880f100e336c426911b09a6337c7e7812d190d037603580db196a1754000809b190e))) (q (ReplayFast.packedGroup 6 0x2920a1c28f02de0c4a049c00b012614ac26188d322360c54104833b053a0274026850d24d2212c0c6802d0aba15b488380b7102a38d4abb83408127002c049831504120a7411185bb014a17ec719823e826f060c12c40938452002c0538092810f3f1c18a407592423a7c497404fa51a0062021c0b30a3a3d22005c00b010e010c978804f251a07c4107404f810e010c0f885db016601d40f8800b010e010c978804f026e149c33f84e10bb614fc279906f059504de043804300164bc40f881a1009e05ac23a928d17fe300c29085f50e0609c2027c00b034207c404380430a4e4bc494685db0cfe138475d853f09e213cc09b8039009e0534059807503ba050c0c984b7258e1f94a7b848a826f14845598143026d0686005808700864bc40f881a119964a341de41a184ea021c00581a103e2010c2ed928d25e20a5a100c75b0f221f9c10042cb8072333465e84b7258e17d49c44297816601d491d831d0c9e0b2c6668cbd096e399213ac087001607c4021814d03a2008c2f1928d25e24c6491d864f08ea438465141f1810e177c02141938a420dea0a1d22704ea53c47a0893c8087010c11440838c9e06fa021c00b010e05340218083023d010e0058087029a010c041c19f0105010e23a80870016050c021831500ae438418540438616148402190990432405c030875b1f6d050e07e800b010e050c18a8475032614840a687c50eb607c47a74143832605343cf81430e824e2a043c2d909b20a5c0438ccb053232d216cc297010e0b7c14c82f2852f52ec043811f001602cc844823905070f3c0524279814a0c1c15e81be83d30ec415b89fe839308fc1b082b7032f3b7c422864c820b1c0c074c3b10d35034e1a78244810f021c07480d30392002c08280b303322a1c06c804900ae11d4a5d83950aae14843b281968393028c02b847521c1065e25b9118825313c4863410589b208a2074c0d329760c4a069d175010f072426c81c9010e034c5fe82991801034e23a80d306721484074843903d103a6069800b067203a465982bd014214840a8804308ea0b642ec904b223648ac93782130ad604a2074c0d902a2010c2f1819b195e04142ae80e881a7034c0de82990016054427184751946174c2909413074e17642ba827881a7002c06984750a420a643b2944d0edd034e06c81510086178c0cd81050aba148423a82990eca065c65e40878392021c5fe8521156e0c0c06984750f8a1d6c9c2923b2189021e18180d3010e002a0e4c1c9045107a615882d92066412c3ad896a8393072410481bd0a420c0c06984750f8a1d6c8bd8395044507263ab800a82b706f4290875b104645eca0881e9043100be104832d0149002e0ad800b05aa13840178057193255a43278d6082b700bc005815b0d060722107c3bd1995072608f80570392193c17941c98a420ae41518681270a177423782e5150240c423b8717038e085415a957b20960974169819524fa089a0adc02f001652ec0b782de801752ec005828f02b600bc02b864f04fd056e017847501160a04290815b04b2072423a83b5069e0e4c0bb41c9862e0a0c25b93850449056e18b83950392040c11280a502ee03ee25b824e811714847ff90e6801701a4005802f01a608a42908475237612dc1ca852108ea0864045815b0475022e08181c9041e087a005c02f00d2034c04584b3096e002c82283950aea5674130400b8aae04c4005408b8a4211d48dd4069860608a2033c21901fa4e12017c02f00ce01a4637808b01f6317a045cc05052e0ba2034c06909b2022c033802f24760c763278c00811701a4033808b052f142c293953c81170f545fc406980ce0c541148067005e088c28e829d00d2022c104420f82ae0292045c4750aca022c11f815b830e40fa045c4750206083c0db40698446510414e406780d2022c0ad8067251a0efc65a415b80ce135c14c8cca811701a40ad80678452047c15182b909ce0104340829700ce535404581e680d300bc03484d702b60c7464a829907b10c76946815b063a32dc030928d078d0c760ad831d053233320adc6870a4e138c71c84f306060d0c14b950b02b6051ca2594e287b34a346484339a51a32c2034c06904510c760c6916885a317d40bd4231836654e2034c2d1063a0104033c303089e1a0414b84e729aa08c4abc806900ce3baa18ec28f02c617d480387eb1cce3ccca0b831285a30c0c227802f05a21b7416184ed09e60a243408b5b07ee489c04542d1851e0864a208f33062500be18e911b07be00bc1ee831c805f0b4418e911b17fe2fe42fa802f16aa3002017c4c90d0e00bc99d8bfc863b0b4488d82e9036e0ce40f9810706390ce619d833927090b4616883db22360f641efc3dd18090f66264840101662fe41ec85db00e90f66264852b07b22ff21eec4c908010f6e168822887b345b4a1f43d588ea47e440a94170bbe2ff21e9c29f014a055c09f43c38dee0f0c21343d184460c0c00c83d08797438411a41c9832a0c0c1e58681058a118c22b8333015e13b427884f30392489c71143d19d1e06da086c10d00310df6958837c879f0974290834e879b142476243c9803207ca03ac67f255e13cc03a43c78c9e32c203ac5270c2601d498c43bf85be135c62443bda0de30121ddc13f014a0604123432d836e060411f408b8582022a060c0c104b9) (q (ReplayFast.packedGroup 6 0x10e401380290016148c17180850be2028c83b87810ebe02fc00682308147452412e4085810610e405190770f0a020c0138029001617c408c82de8107020c05281c501760b7c01382810106029400584db26a6212c04281aa8177020c05280270502002c291836e810700a432187ab010600a43218027017603cc8ba829c81e7452400540bb80521eac18182d502de077a013c029004e422405240838016148c104805705c602ec0ee875a804f002c29183c50106063c01380f303560a841e082de81e7020c0be8ef90051020e014800b0a4607143818083076d035623a90350399020e0cc80d9078a0adc3ab820900ae0d8c0d582c31efa04a4507406380c6003429180d500c500a60d98029016608e407b80a5036603cc014801903ca075c04140f781ee03ca0d9c00b01e606cc291930d0eb506ce16e901f22de42e411f8019087103ce014800b01660d5c07982390016148c1e4955b00ae0bcc8b980ba81e7002c05983570a4608d41a780f3014a09841e4805706c60f2c0df847506920bca031c5230746045c004878529d500a603180a501ee09fc01487031076205440182f300be39c43398276805300a400540f78016090434940638366018c07b82bb001619dc16e852317b220ec3d78e47063217bc13482528367018c07b81e50016133416e8523003e02cc104829d01e606340d9823e83cb002c26682210cee148c00c8f8b05d207941e840f781ee00640f38083836e015c04141e780c603dc00c834903ce41bc17441e788ea0aa400541b3833a247a07bc0f70532018a0acc2b113f503de07b81ab01460446163819d271d03de031800b05ba148c90d828101e706cc00680d580224392031c06301aa067407940d5837e002c29180b3136e0bcc06a82610792015c811876301ed03560df89b705e6002c29180b306ae408c3b18bda80c709fc0058523003e02cc06a81f300c60634079819d06ae0bec10a82b51176412a079c23504fe002c05983572435035602b83630017007c29080f3027e002c1238323042a0ad406a81110c861eac162826304d611d42fa91752096461418f82d30ce647fa088c01f01e604fc0058247064602940f887030222071418f4111871205341358a530aba0e6a079c0d5003e002c12383231df24dfc0818199033a09ac18f829f014a0c140b784b303ce098a06ac01f05de0a64079831e8017007c005829f019e061c76487810ebe14840ac84ea8017007c088831f0306002c19180d5250e521405241118016007c19193dd05de03ce83781108017007c19180f30016007c07981c30a420c8c024813f03ee0df400f8323033e053417781110576464c7f4826f040107de00f80f3063e07dc14c82ee83ef007c3ab917504c503ce00f813f053e061c0678ec90efe1fa4079938104d503ce00f829f019e061c09f8ec91c6a20543bf876b064603cc350826281e700ec82e855d220e03cc18f834b04aa0292005d189001507c600f829f027e02941e9870303f2532400541df85d2190c17941b383661f1425f41dda02e0b7a0e6c2bf1e5106860c380cf0346118c1068211036204ac8974193814a09e438181910696193441f876b0f261a320b5c39f1e660ba20adc40503f902f617180bd21050516314805e826f066c7f890551c1e077c1c286628017002c135411988ea045a089c0b305f5044600c8262821b3e8c77a869282170c4c146832281c70c8c02d8218816f026c131805b0445029e18f805b0aad019e40e88190222019a050c18d026d024ea15825c81170c8c5d4826a80cf0b6c33b8edd1dd21d0c72383191c9e17bc474406180a2012408f4055855a071a021c7510ed644f2010c6770d265094a48401f8016007c01085db079900860108228805b0ad413840218016029c03980430d02136c00f810d005a0084720830b062a08647ed84771ffd0086053804309b6015402692b11ce249a442580a5055615a42f785f90e060184010846f15010186457827080ab0a3c1858e33043100b6016806100ce002c26d800b003e006493485690ada4d4c005884b0a1a022c29588d301262c7c19a80550c9d024e05095848117041c10f8217044609bc0e64067803e018400c811520de0c52030c02d0016007c1c480a700cd00b6114800b09b6007c0058389005a0ad48de8162805b1a1400f846f0016556c1c4828f005a0c5401a80fd014e018428e84770f8a1d6c7a781b127e22a048de86fd0e2e1c4c0b18271204e17bc065862f297a540c30781450b42008483c402d871203f40538ff71f72541200fc00b2a7e002c00f9189003e02cc1898521037a00b40ec808b062a439c4418ffe81170c4c01683b90616038c03c85d3037a148400584851dda16bc6ff815b102a07dc3be94531e7a0e5c94486bd0012044c964402d865203f4189800b0ade014406c802d062a439cace875b0aea3cbc06f9287014a44240cd93af1dfa042c0b1812b06b600dc83986af096617e424c402d8016046405292871e5e056a00fc00b0126050c045801f050200b412b80a2805b0274286804d005a130c934856d0a56234c5cb80b72aee212a00fc00b0116130c934855d02d6007c3ad8f2f0ba605bca2982588117010c04582810aae064c71980a28327002c2fd8281014a0644381847700163c7c2ae93ee811705bc0458477044905ae00585fb038a) (ReplayFast.packedGroup 6 0x147c16d803d00ca11d48a4904b0426166414740e9807a267402780d1017e035613581c7007a1844172851b08ee026c3a982f281a300f4066c09b045102fea41803c817b041c77b40bb85620452050c5d30625013e4be804720ba3b6c26e849509da13cc26e803d013617bc027951f022a058c1bc8322812b0634147404f92da011c0329049012a18a4913403d801600f400c80dd011e028405d804f26a6152c16b80f504524524076404f801600f406d804f0016139c04780b5007a01ac15d83788177002c01e801901ba02942e9800b0e0600f4035801901ba110c15e80a1011e010427380bb02a215cc05e855d02120d1c8fa40bd801600f400c80dd017a01aa05dc00b007a006406e808f00d602ec05ec10d009d02ee2ae905d0109028600580a101da00f411440a18016028416b803d00d60a4406d84e7011e02d415d82951c8d028600584e7011e00f40a2884a809f08a4076403d8016023c005803d01b6013c05280bb0142093c26e82d68143002c01e80db009e028405240bb801600f406d804f014a12cc050c0a101ea02d4005870301d21a6c12583af016f05848bf40b5801617bc2fa884b05ad0286005803d01b6013c04cc0a500161c0c0ab82d704fa212a027c00b007a036c02790891d42190c07a82d705a2092a01ec00b00820a249bf8ef905860b5c0be803d096655948d78099071e17bc124812b21120d1c75580f4807b002c77c817d26fe0b5c161804f014242240ce80f5010a092c4f4803d02f61fac2f794728143002c77c817d0586013c0f180a50e06028407a8199049606ec15b83b10bde065a050c00b014a1c0c77c817d26fe0b5c16189e9007a15943f687eb1dba1db415b84fd0c99013e0058f3301b900be123805b0475006e005809100360ba402c804f053a0c5401790070fda1f943f587431c6a399c050941704110286005803d0aca02440b3823f030e3ec450f80a50b9e0682017c00b0122006c1748059009e0a7418a85ef0bea06dc025857904c600bc95880a50a3e0dba017c02f04c5013e18a800b0122006c1748059013e012402785ef0bea06dc9ee85791df202dc0cc822a809f002c04882e900b2422405282b70e06013c3268209294a2102027c00b01220ba402c831500924f749588167036e0294082823e805f4524104401b80360c540058091009a39c4817802f014a068c163819d0412049c1a082230f0a11dc878402f801640bc0be80910e0600bc94385b5041215740b392670bde0722017c81d102a3b748c88223001602440a581f3020e4f0a00dc01b062a2ea49bf8207009e00ba00dc56f03e6041c18a850d24ce44ec2f7871904450026302825e8007002c12580030016092c050805904ba441c40a88191c6a1dac00480350035000e0509107102a38d4773833d046a207c3c688190ed61d442e9805904ba041c0018009868247ec8c8823a800703340048003026244f40fd8e3f010203c4259830d04de09b419b82928167002c07a90ad0495028e181844f0142078c04d85f1010e028c14e8039220e458440a84b3096e526411281e1053d028e05190ad047d028e01e877b22c2028c25984b7048e4a9411d408785d20b543bd825c810b002c07a856505ad018e294850b0a89015e2fa80d12301013e2b7820708b5009e13f86dd02ed007e23a952e803704c4077400d8a1e0d3a005d4bb0036002c00f81c3001a02f410c400d8016006c00f852300c60c4c00680270ec6408c08f85dd06cd009e7ed8086801b002c00d801f0386057c291828f06aa41dc6988781001a388200fc0270016006c00f8313037a0c2c29180b3062a050c8739175038a03643ad811f014a46343e2819b0432220c77e913b026a4e52013c00b0036007c18981bd0a46009c08b87632191009e00d8475023e11dc10c815b051e137400691352592569409585750aba55ac1b593c6803f006c00f802702c6013c02b80838bba1a2c237926280af013c00f8112809f002c171801b009e04540418f33062a015c966800a8107002c00d85230ec6408c8de811e809f006c005830305ba013c18a888f04b500a623780ea804f002c10a82b505c6148c825800d05c6148c05a401b8052009c181844f0016020c05d801b010a0294162908903464ac42318033017e05dc09691110aca1f942459007096617bca3385dd047a4e8a05fc08300160dc408b4085803602ec005852306de021438180d502ed021601481ff004d006e05d80830052009c005801b175242240e386a90149006e05d8083004e00a400580bf014a0b140d195cd256202bc0e382d5003613c408b80850f0a13a412e40bf8176020c013800b017e0e2435481c6817f02ec041800b0a461aa406940bb8052009c9bf848f020602941e7800b0a46009c24780a5069e009c014848f014a040c9ee800b0a460dbc12c40838052009c005852308ea001c041848f02060a0a041c4750016148c0148027000e02cc0e38083058a068c95880af003613c4042825d067e04ea042c39102e9020e00585230052009c0038475038e02940418e7b09e20f3c1c891a88107002c2918029004e001c23a81c7014a1c0c16a834b0322020c0ca83ce8107231ca6688bc800f57341c4937f175202941a680d3000e0d3c12c4007814a1c0c008800706964ce436a40278106009c00580850502018c12c40858106)))) (q (q (ReplayFast.packedGroup 6 0x4ac416281a5016213b42788e65096612dc04881372976019c0528047009e0b140d2804925620ad406b80e9030603a406b81d9036a279a033d4bb00ca03ac02bc045011e1c0c0e6883f0f260afc02b855d107617d401b82150fba08dc83080e880cb1434a5d90eb01ba136c04c94bb09b649a42ae850d009a43ac023804f25621eac05980d6808f19dc02294bb055a023a008d287102a2064008876b29bd0116a5d803c804b061c29c4019a97601aa002c1e3000a029400d803d0032019404f8025015626740d2819d006213742b4935326ee424c7af82850bce051c070808c804b01140b1801b0032078c05680310ade025c2e9809509ba011c194803d0136045407e832300ce157403283990576441c968881d1dba3ba472385ef1f9213b420f8977004a464410c40ad812e0c8c28f804502c6006c01e809b1f160452033c30b0772025c191801b003215748839115102a00460089110808b078c00d803d0136045404b832300321574032899d017600c42b7828f012a441c33b82db008a20740338ee902560bd418c40a3a1460e7204bc0d100350016002801a810f385c1054005812e0012020d353006100161e281e3007a001402080650136021c12180308083058c0bb818d007a026c0df812f025a00642ae81e30082021c01884dd20920e3409f4097807a078c00c856f0145001600d83c5012e00f404d822103c6021c9b18004815700f4ab680a3933a00c204bc1e3031e00f4032801904420f142e980a3051e06bc1a58087000a011c26e9093012e046a051d36d0079000e01880030146452406e40218042013a051c0030062009c8a485d3014605dc36e8058814711d428f84eb104a1d4c13f805b29660892013c03101e6000e001803101460a7c14780dd00b20c0c4ce829d25ae3fbc1128017004e12dc055824f0759028e01880a3015a02dc01e809120be006a05bc99d00b2006c0988fdf036253fa056c23320be036c4ce801a814700c403080db0146006c30883228147036c038852d02624f84a7f4061806201844ce801b25fe4512030c0c7072a08a2001c0310006018405680a301b902b605b829f133a016414e830326ae089425b828f1fde009c00b824f029e02b205bc06101471594856406181d20964123899d0036018482f823a80c34d5c07440038062018412c85650616096407480a30005018601880610036021e4ce803c80c302dc3bd803100c211d404380dc816f00c403084750aca0214043c225099e495c2e9851f0aea4c2a030c4b71d12037402d805880ab44fc8684031823e0b7c030855d000a071c01880bf058e52149c7819d010d00c602a8005038e047c025826b00c21574075809f05be029406082f31df2016c07a82e501f201c48ea803105a6084c2e983b280ab015400281c7057203ac08f82c7080608a202ac005038e0b7c15c80eb014a0adc08f81330179001605b811f05e6088408380050cfa09ac06a805505d102de05b80d905aa422408f40d9816e047c16f80eb0136036417440b780c2157416f80eb014a0304179809b05d2063c05b834b02620bda05bc2df014a0b5408f82b3042a02dc15394a50f4902de1d780b706a5030616f85d3014a0c0c030855d021a03b2030c2df00c20b5406080f700320bcc174813102e2029207bc0c1014a0adc07582df023e03d406080a500c20b5407b82c3038e060412e81d503a60a8c15c8703289e07e417285ef099e1b4207bc2df023e03d40d880eb00c20b5406080a503160064174813105460ae407b825d03aa074c2e98101027204140e3827b250e3bdc40f86730f1a07d41994105814a08841a5810513b253341ae83a106d90416a2c88cf07560ea454283330e520f5a080c0a505aa3be44e581c725c227f207bc2df01ea06c403082d5018202940c5815f076206a432c40c185be0064174806105aa047c06082f301b30634162809304ba067477c891d056a071a060c2df00320ba403082d50262047c07583030562030412e819d031a036407b89cb0b12164c502925714060b9424f8229141209ac16d89fb22a209947cb815c81ef0c0c16381c7020e0ab407640d985be018416a818d0ba6047c060825d033a24a2060c01905d2024e2e98ee7036a06e2030c2df023e01841798093014a036415880c081b3069400c82e904d209bc0e382c706b20402060c2df00c2030412e81b505e6060c083822904d6147c7fc956305b60bca049c2f30182024c07640c1823e294c095801905d20bcc0838171014a4ebc02a80ec80c30b7c030811f05460ae4075908901ea0294a2785d305ca03042968071033203640e985cd1f6903d60758fdf10da0b9402d826a81e3564c12640ef8dfa2c3432f40ed845209aa005c00b060103ae00582d681d3002c12540dd801603d206dc00b01d9035e00580dc819b002c06d40c78016035a048c00b018d023e005809080d7002c047404f801601aa00cc03d019a03a4027801901d6047ca04832281d700f404d8114803300f404d80e9022a03a402780eb014a03bc07880e9009e00f404d8019023e0c4c0b193af01e7452414740f181de013c07480eb014a00f404d80190626058c18583b9008a00f404d801901d20c4c027811f0a3e4524811828f0f0a0d640a891a721ed03be074832281d70c8c075851f04ce0c2a075c03d0136006418982af023e) (q (ReplayFast.packedGroup 6 0x6c10c851900ba11dc1a78faf014a0bf40b14039843214640aa800108ee026c00d811f007212dc3b280e70002026c00d811f096e11dc1da87c502c61fcc20a828b1fe9008e000802704321464001830b0136006c23b83130046047c01c84b7076a4644a10942702c61f94052828f06b2123416081c08047009c18982190a32000c18584770046509c1474023800200f4001802700460bc429780fd0606113c02881530282013c00094ad108d013e1888000807b000c1858313036a009c10c851908ee5054000809b0036000c18584db0626166c2ae856f0ef60a3a014c37521f1009e00092d7021614b4038901906e621b42ee8001021603f4181844f039e4662011c0e30001002e481891103da243a001c00b0052008c001831280470004181800b089e1a2c014801f007a14bc178804f00064e140508219004606c40ea8e230002146423b82f10d160c0c005844f289e504c29e80a50aea1c2c232945d0cd21ccc30783fb1e12102c75880de80470004001800b0d1600a400f8303089e4e1410c851908ee14bc178804f106203240378e7500ae4a1c05288050f52008c1458e2302c6211c2818a508047000406480170046002c00f8303089e0caca0782ab004e058a02bc00b003e0c0c22793852b060862013c21514a20a9c27883af220605cc0cd8026809f00041ba838103a625ca01ec0010052000c005810a80530004181800b089e072c0148121010610dc072402b8002074ca1640038d16000a00fc001010e016c25083088007000c26d8e710f56018ca6283272891000e00083030016113c030804f00060bc47ef840f03aa00aa001c00102ce002c001808700b60c22001c001009e0184001800b0606113c73a9031003e0bb4711838b015200f431c914f0bd6407201ec5930b1a294c03d401f800201840b383030016113c8ea83311c46075402b8f58800700040b3800b0606113c01e806300c2013c73a87370e721ba40329263086e007c87691d527da13b4001406580020bc438b822680c700040b3800b0606113c26d814b009a14343d59103014a018c297817e80c70004053803f06fd013e0008167001603141b984ed0a5a013a030c00102ce002c03681d3001a3fbc436805789da013e8bf80028017000434785d900c6002a022c9270172246a00cc1ef1249002e00083450a52003400583730d1e176401e8019233100f634a869d25be2df46fd401980021764294868f0a8a13cc2788345001a002c1b98fef05e2489c011838b1cea09cc19780ff003100ae73a822680330cc4197827b059d0036000806d03a6030a005c0010a520bb40ea8f58800352ec00c800b0002003423381a3009e1a14ae682c51df20cbc19980eb019a0b4c1b4400d801a037411c800b001a03740d280d701d2060c0ec81b51231003600680eb01ae000401e80610089003606b800b007a17ec48280e901260372005c00d009e002c075937f003100360668019009e002c075802b014a015c06b819501d200340334057807a00dc052800b01d64a1c40e88190f2e1dac26d80b524d239042ae812501b9002e00082290016035c242802b02fa0294381846f0032067c03590310199002e00080a5009e11d4063800b270a02440329286809f08a4000402b800208a402b80d70ba6013c075803d0002031c00580a500ae035c9c28091096e00640c78703144e480406680dd051600aa027c001014a013c02b80d7018e01cca278090809f029402b80d7031e013c15e891d205e0b3202bc001014a01a40668229003240bc075805702ae0372034c069009e3be400c406980d20002035c0eb010a0522000c019000252ec06d401ba976006a01ec03d011d015e9ee9089019a015c0524067813a14349bf83892b9a2ea406680e90786029406e836510f1019628c913080a71424acf404b8c02014c83f40478a5a14bc276850f1cf6059c02380a50346123c05782c500b20b94179826b0832071a023c34f04b20dbc12e403f8ba6029a012c3b101e1008613f8177055a0a7a00fd0ed0e3610ec7ac40038006029a000d4bb004a011c06680210002029438193dd01ae063c9a9801f01d500ae05282c31efa13c401f80a520d2267c88281e901d10006a5d8047019a00841618025018e002c1ac81a505164c44a5c92a70bfe054c0a0821b043a4d941c5856b08a21abc00086ef082d008632894bb004a011c066804f0042053402582c703a252e4015825105f618a453f404b804a52ec010804f014a1a4c41d804b031203a4aad949901d5012ea5d80a5004a00840cf804f0d2620ec32882fb06ae22ec8884021a976009402380cd01ae521401080a4804b52ec02380cd01ba0094027804b01d611d40428065014a044407480670346546c06b4067a976037402380cd004a013c025808500ca029408880e9030e0b1c027865105f60d5c0ac406583220e32025d4bb008e4d4c0664025a976011c06693532976037402380cd004a040c06b914901d5011682f8090804b52ec02380cd00960094958935301ae02140594025a97603740748187019e011c06682c3008a023c01a80a50e0639c40758085004a05b436a4047a976019c06e806501d617d4023804f008a023c01b8157270202943f682c51dba1e5c3a1947b0406394c33982690705019ea5d806501d6011c0278045011e031c0248067014a) (ReplayFast.packedGroup 6 0x2400180051206006e098801a802f0024a5d8005001e110c00081e3002a01ac48d802904de0e9403a400b801210fc00581eb002d0026a5d801f00de1774007843f00f6000c191851f004201bc0018323001e11dc10c800900c5008698682db147e2124077401fa976000c189401986ee0e1c013401580d60eac01440138022241a003c95f120e07bc4ab4003a9760164001803100b601ec12e8013091e001c05240138062016c12e8025001e071c137801505ca015c02982d30362004a00ac0210062016c12e802508ee017428c8fae800752ec001935300da1434026902f1ce200bc0ce801500e2155a00ac1ab007a11dc00c803b2696003a001d4bb00de52ec02c81e300621434002800f002a04c400f86770096000a00ac03329760014008805903c600c401c8015006e1434026800f0da600d43a78791040600f62f7907e806b01640f180310a1a01340028081011201742598233092e01a430e805e802b0014007813f002a19dc16d803506321ec43d987a10ea23eb42db4039800a003c137813f002a00e4286804d000a003c0c684db092e49a42f7855d1c8e010c41f4039800a005401a813f0a1a013400784b3092e49a42f7855d031a391c41d883f1cd21dac1af85b6806752ec02c81e3008100461588010805b19dc16d82b1063500a603c815c804f01e401440138002004a001c001000500960b580308043000416a401f80020a7a00dc001051d00660008280802b00040bb4011a976003e02c801b0032000401e800f007201dc01a84db004a57349a9884b24d2009c2f7855d0105003e00d800f003201ba007c01b0032004400780210032136c000803d000a012c013801f0aba00543bd8032802b00640128019000200f40028131109606742f78072801f006c00c84db008e000401e818d000a04c401a803f001e22d402489cd009a14349a9884b24d2440c01385ef0bfa17e42ae80830e0a27444e982150e021b6c43287f705fe017428d8faf0066028c06580148023006426d8047000200f40028035007e003c0088049009a14349a9884b24d2440c01385ef0bfa17e42ae858701060214016847700ba146c7d780330146032c813404980320092008c0190022008628680248023006426d8047000200f40028131006a012c013801f0aba161c042802d08ee146c02a8033002202940ce8024803f00649348024803752ec02440018002021c10c8001010e00845d4805905c90006030808f00f6007c011808700021314028806900ce185c0ad8de90036188430e80651296269c86d807f1225018603094f300b2018c302856f0092097c1354087810e00940458020810f02448c480912a96022c043800502c601bc36983228123022c047c0590061022e0aa808b00b20122045c14d02aa11dc02c811f033e146403791f3011652c405240878626008602c91890061000604380008007000c010408d85f20002042c5f70001020e001819280f7000c083407780060f22039c003027901c6093800080df000c114406d80060c9202fc00300bd01ae08e800080d331ac000406795aa0002032d01900010166000800300b1018e4d4800080c34d5c000405b82ce000202bd1d50001014e4368000809f14bc000404980060bca023c00305dd00fe00182ea807b000c13f403980060982019c003046900be00182c8805b000c10b402980060a6a013c003037d00960018114804714b4000401f80e2000200cc0530001005e49480191205003e1a2844e800752ec00140078312001a001c68b0005001e15b802480070c0c2278023003e000c36e82c3091e13b4000837327ca11bca24909b050e4202001c0010046007c181844f0006003c95880a5002e09143818121048e147c150825d09b6001c42585ef0059005e011801f001e4ac40528017205e39c40be82ab0e060ec476f8845103e193421285b4802f0004011801f001e4ac4052809b0036005c0138001014a1c0c0bc8047149e20ec40a81cd100605da013c1c705aa0afc17040178046007c09182ab001e4ac405280010e06062473d84ed0762293c3e8881507da0d4421f85cf16ad003e000801f0606113c0018017009a0124007846303460b141978333015e13b406181b104d20b4c013824528a20972013c26905a6004c0968177038e08f42e791b68027394ca2887a512660b52007c001002e3fbc0078813014a0124026809b003605e401380130002000c04d801b048a08ec07d825c80270ec400994a0804f05dc16a80fb0449004e3c187810e860a9c00984ea801f00048ea82d310da06c40528049009a00cc0018179001e091412c825d00ee394a007c3b1054a1e8c3d287930f0205940b48185001e05dc16a8e6f0bea06b200fc001003e000c29683730606113c03881da803f000400f8303089e009c9bf83e50062204c053803f2386205479194d70149009e00080030052204c0538027006239c416280a50776016c0174027800200e401380a70006026c00d847523861f9473184b7046600bca8d80a52112089201cc001027e016c10f40298002007c181844f0006026c00d852f05e23f7c7f780c5005201b41c582e727ca10f419882c50cd2188405286050c4a212c018802f0a3212dc93b87f30fce398c069402f8aae08ec0c0821e804f0004001802e80470004001830b004e008c01c828f0136))) (q (q (ReplayFast.packedGroup 4 0xc3c0d3400ba976000400481e3087e002c2ce8735034e160421b802a80230024a5d80050002078c91a85870b1e00344658029070a009a006c0212976000400481e30c6a003400881a702be00ba008c0092976003c221892f045a3a7c490400da97600240078443014a10fc21b873507f60ff448e830d1235001ea5d8009001e110c05281e3011e000c002800100be19cc00b81a702be0034003801500520e9401284db006218d401783f90022006a017d4bb0012003c22180a5000a00bc137830d0036102c019810f1d3e270a019c00929760014007826f0882110c2228033139226244c986bb14664c72019c00929760014007826f0882110c99b8e9f10ba25ec190898a805f52ec004800f088602944a68949127e00bc74f840b045e24ea018d4bb00be002400781e3011e000c00285ef0c020234409803104de0c8c44382bb267900c6a5d8162805f0024a5d800f0882110c4a6893f129e2504102922c804b52ec037401b801252ec002800f0886259c4a9949b1275001e00b94bb0012003c22180a500be10fc00d840b0e520044003401b802e52ec0048003000a004e00d800903c652ec0078443014a000c00081a702be11042228915122e1acc367885d0f964c7448683f90025005e0018021002e007a010d4bb00020254004401fa976) (ReplayFast.packedGroup 2 0x40228013001a10240054013800e00240f194bb011e000c276804f009601ec26d8493002200140008021008a017c3948012800352ec004800f088602940f1808f0006001c027807b09b613b402584930022125c00e85690ada017c03e84fb09f2008c01080050002188c00c85ed1e121abc0058723003e)) (q (ReplayFast.packedGroup 1 0x4c343d84001a976001c027805f000218a40184001a97600240f1808f001e110c0528003000e13b4027804b09b601ec27c80230042001424985690022) (ReplayFast.packedGroup 0 0x52ec000806f001e000c191802d0a3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41658 : (runProg 6 (evenMask 217) (s41658,get4 s41658 0) p41658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [24, 58] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h6 h8 h21 h38 h46 h47 h52 h54 h72 h85 h108 h116 h128
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s41658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z807,Z5091,Z807,Z807⟩,⟨Z1538,(R Z6719 u6 6),Z1538,Z1538⟩,⟨(R u116 Z2583 116),Z7643,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R Z162 u8 8),(R (R Z3982 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1021,Z5431,Z1021,Z1021⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6887 u6 6),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u116 Z2892 116)⟩,⟨⟨Z501,Z4716,Z501,Z501⟩,⟨(R Z1200 u85 85),(R Z6058 u6 6),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1899 101),Z7058,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u54 (R u46 Z3175 46) 54)⟩,⟨⟨Z674,(R (R Z4829 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1388 91),Z6302,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2222 u111 111),Z7296,(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3750,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,Z5206,Z883,Z883⟩,⟨(R u27 Z1564 27),Z6748,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u116 Z2677 116)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4023 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5615,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1774,(R Z6917 u6 6),Z1774,Z1774⟩,(R u121 Z2938 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z4755 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1229,Z6108,Z1229,Z1229⟩,⟨(R u47 (R u37 Z1973 37) 47),Z7093,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u128 Z3294 128)⟩,⟨⟨Z709,(R (R Z4861 u8 8) u72 72),Z709,Z709⟩,⟨(R u91 Z1421 91),Z6358,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2320 101),Z7344,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3814,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z921,Z5327,Z921,Z921⟩,⟨Z1614,Z6777,Z1614,Z1614⟩,(R u54 Z2764 54)⟩,⟨⟨(R Z347 u72 72),Z4156,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1132,Z5972,Z1132,Z1132⟩,⟨Z1845,(R Z6949 u6 6),Z1845,Z1845⟩,(R u57 Z2956 57)⟩,⟨⟨(R u108 Z595 108),(R (R Z4787 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6172,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2059 u72 72),Z7173,(R Z2059 u72 72),(R Z2059 u72 72)⟩,Z3323⟩,⟨⟨Z735,(R (R Z4890 u8 8) u72 72),Z735,Z735⟩,⟨Z1496,Z6458,Z1496,Z1496⟩,⟨(R u47 Z2392 47),Z7424,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z977 91),Z5364,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u128 Z1645 128),Z6820,(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2831⟩,⟨⟨Z455,Z4356,Z455,Z455⟩,⟨(R u21 Z1162 21),(R Z6029 u6 6),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z7001 u6 6),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,Z3105⟩,⟨⟨Z624,(R (R Z4807 u8 8) u72 72),Z624,Z624⟩,⟨Z1356,Z6233,Z1356,Z1356⟩,⟨(R u46 Z2124 46),Z7228,(R u46 Z2124 46),(R u46 Z2124 46)⟩,Z3388⟩,⟨⟨(R Z776 u111 111),Z4964,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1514,Z6526,Z1514,Z1514⟩,⟨(R u57 Z2490 57),Z7504,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z825 u72 72),Z5097,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1545,(R Z6723 u6 6),Z1545,Z1545⟩,⟨Z2613,Z7658,Z2613,Z2613⟩⟩,⟨⟨(R Z166 u8 8),(R (R Z3988 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1027,Z5439,Z1027,Z1027⟩,⟨(R Z1733 u38 38),(R Z6892 u6 6),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨Z509,(R (R Z4737 u8 8) u72 72),Z509,Z509⟩,⟨Z1208,(R Z6066 u6 6),Z1208,Z1208⟩,⟨(R u101 Z1932 101),Z7068,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R (R Z3209 u110 110) u118 118)⟩,⟨⟨(R u46 Z681 46),(R (R (R Z4835 u8 8) u72 72) u124 124),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1392 91),Z6310,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2256 108),Z7305,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z894,Z5234,Z894,Z894⟩,⟨(R u27 Z1571 27),Z6753,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u116 Z2686 116)⟩,⟨⟨(R Z294 u72 72),(R (R Z4035 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z5694,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨Z1812,(R Z6923 u6 6),Z1812,Z1812⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z558 91),(R (R Z4761 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1248 u72 72),Z6122,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z1988 101),Z7110,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u128 Z3304 128)⟩,⟨⟨(R Z720 u110 110),(R (R (R Z4865 u8 8) u72 72) u124 124),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u91 Z1426 91),Z6366,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u46 Z2342 46),Z7354,(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3820,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z930,Z5338,Z930,Z930⟩,⟨(R Z1629 u64 64),Z6783,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u54 (R (R Z2776 u38 38) u53 53) 54)⟩,⟨⟨Z352,Z4196,Z352,Z352⟩,⟨(R (R Z1143 u85 85) u118 118),Z5984,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u108 Z1849 108),(R Z6971 u6 6),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z602,(R (R Z4793 u8 8) u72 72),Z602,Z602⟩,⟨Z1321,Z6186,Z1321,Z1321⟩,⟨(R Z2063 u72 72),Z7186,(R Z2063 u72 72),(R Z2063 u72 72)⟩,Z3339⟩,⟨⟨Z751,(R (R (R Z4901 u8 8) u72 72) u124 124),Z751,Z751⟩,⟨Z1502,Z6462,Z1502,Z1502⟩,⟨(R u47 (R Z2404 u45 45) 47),Z7434,(R u47 (R Z2404 u45 45) 47),(R u47 (R Z2404 u45 45) 47)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,Z5372,Z989,Z989⟩,⟨Z1649,Z6830,Z1649,Z1649⟩,Z2854⟩,⟨⟨Z471,Z4384,Z471,Z471⟩,⟨Z1180,(R Z6038 u6 6),Z1180,Z1180⟩,⟨(R u37 Z1878 37),Z7038,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R (R Z4811 u8 8) u72 72),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u27 Z1365 27),Z6238,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2145 108),Z7238,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3413⟩,⟨⟨Z787,Z5066,Z787,Z787⟩,⟨Z1518,Z6540,Z1518,Z1518⟩,⟨(R u121 Z2529 121),Z7514,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z829 u72 72),Z5115,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1549,Z6733,Z1549,Z1549⟩,⟨(R u116 Z2623 116),Z7695,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z3996 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u116 Z1031 116),Z5462,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1758,(R Z6902 u6 6),Z1758,Z1758⟩,(R u57 Z2923 57)⟩,⟨⟨(R u27 Z518 27),(R (R Z4744 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1216,(R Z6071 u6 6),Z1216,Z1216⟩,⟨(R u37 Z1959 37),Z7073,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u46 Z690 46),(R (R Z4843 u8 8) u72 72),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u27 Z1397 27),Z6315,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2264 108),Z7312,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z904,Z5301,Z904,Z904⟩,⟨(R u91 Z1586 91),Z6762,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R u116 Z2695 116) u124 124)⟩,⟨⟨Z298,(R (R Z4044 u8 8) u72 72),Z298,Z298⟩,⟨(R u54 (R u21 Z1099 21) 54),(R Z5953 u6 6),(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1817,(R Z6934 u6 6),Z1817,Z1817⟩,Z2946⟩,⟨⟨Z576,(R (R Z4766 u8 8) u72 72),Z576,Z576⟩,⟨(R Z1252 u72 72),Z6130,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2011,Z7120,Z2011,Z2011⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z724,(R (R Z4872 u8 8) u72 72),Z724,Z724⟩,⟨(R u21 Z1455 21),Z6371,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u46 (R (R Z2351 u38 38) u45 45) 46),Z7375,(R u46 (R (R Z2351 u38 38) u45 45) 46),(R u46 (R (R Z2351 u38 38) u45 45) 46)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z934,(R Z5349 u124 124),Z934,Z934⟩,⟨Z1634,Z6794,Z1634,Z1634⟩,Z2806⟩,⟨⟨(R u1 Z417 1),Z4267,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1147 u118 118),Z5992,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u108 Z1853 108),(R Z6980 u6 6),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u108 Z606 108),(R (R Z4799 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1331,Z6194,Z1331,Z1331⟩,⟨(R u121 Z2093 121),Z7192,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3353⟩,⟨⟨Z758,(R Z4918 u124 124),Z758,Z758⟩,⟨Z1506,Z6488,Z1506,Z1506⟩,⟨(R u47 (R u46 Z2437 46) 47),Z7444,(R u47 (R u46 Z2437 46) 47),(R u47 (R u46 Z2437 46) 47)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1003,(R Z5415 u124 124),Z1003,Z1003⟩,⟨Z1653,Z6840,Z1653,Z1653⟩,Z2858⟩,⟨⟨Z482,(R Z4460 u124 124),Z482,Z482⟩,⟨Z1184,(R Z6045 u6 6),Z1184,Z1184⟩,⟨(R u101 Z1891 101),Z7043,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z656,(R (R Z4815 u8 8) u72 72),Z656,Z656⟩,⟨(R u91 Z1379 91),Z6254,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2159 108),Z7248,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3425⟩,⟨⟨(R Z798 u8 8),Z5076,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1528,Z6572,Z1528,Z1528⟩,⟨(R u54 Z2547 54),Z7529,(R u54 Z2547 54),(R u54 Z2547 54)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3745,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z5127,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1554 27),Z6738,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2639,Z7733,Z2639,Z2639⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z4012 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u116 Z1035 116),Z5592,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1762,(R Z6907 u6 6),Z1762,Z1762⟩,(R u121 Z2933 121)⟩,⟨⟨(R u91 Z541 91),(R (R Z4751 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1224 u8 8),(R Z6095 u6 6),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u47 (R u37 Z1969 37) 47),Z7084,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,Z3252⟩,⟨⟨Z702,(R (R Z4853 u8 8) u72 72),Z702,Z702⟩,⟨(R u27 Z1401 27),Z6319,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R u108 Z2272 108) u124 124),Z7334,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3787,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z909,Z5320,Z909,Z909⟩,⟨(R u91 Z1596 91),Z6768,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R u116 Z2699 116) u124 124)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4131,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1106,Z5958,Z1106,Z1106⟩,⟨Z1825,(R Z6938 u6 6),Z1825,Z1825⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z589 u44 44),(R (R Z4771 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6138,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2034 u8 8) u38 38),Z7135,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R u47 Z731 47),(R (R Z4884 u8 8) u72 72),(R u47 Z731 47),(R u47 Z731 47)⟩,⟨Z1476,Z6452,Z1476,Z1476⟩,⟨(R u47 Z2388 47),Z7402,(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3841,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z954 27),(R Z5360 u124 124),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u128 Z1641 128),Z6798,(R u128 Z1641 128),(R u128 Z1641 128)⟩,Z2824⟩,⟨⟨(R u65 Z437 65),Z4320,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 Z1151 21),Z5996,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1857,(R Z6990 u6 6),Z1857,Z1857⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u108 Z610 108),(R (R Z4803 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1350,Z6202,Z1350,Z1350⟩,⟨(R u121 Z2106 121),Z7204,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3382⟩,⟨⟨(R Z772 u111 111),Z4953,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1510,Z6501,Z1510,Z1510⟩,⟨(R u128 (R u108 Z2478 108) 128),Z7459,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3604⟩⟩,⟨⟨⟨Z141,(R (R Z3975 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1014 u52 52),Z5421,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6861,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2869⟩,⟨⟨Z492,Z4659,Z492,Z492⟩,⟨(R Z1196 u85 85),(R Z6053 u6 6),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1895 101),Z7053,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z669,(R (R (R Z4823 u8 8) u72 72) u124 124),Z669,Z669⟩,⟨(R u91 Z1383 91),Z6264,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u47 Z2188 47),Z7263,(R u47 Z2188 47),(R u47 Z2188 47)⟩,Z3439⟩,⟨⟨(R Z802 u8 8),Z5086,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1534,(R Z6714 u6 6),Z1534,Z1534⟩,⟨(R u116 Z2570 116),Z7633,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z810,Z5092,Z810,Z810⟩,⟨Z1540,(R Z6720 u6 6),Z1540,Z1540⟩,⟨(R Z2592 u118 118),Z7644,(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨(R Z163 u8 8),(R (R Z3983 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u116 Z1022 116),Z5432,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6889 u6 6),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u128 Z2893 128)⟩,⟨⟨Z506,(R (R Z4733 u8 8) u72 72),Z506,Z506⟩,⟨Z1201,(R Z6061 u6 6),Z1201,Z1201⟩,⟨(R u101 Z1901 101),Z7059,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u54 (R u46 Z3178 46) 54)⟩,⟨⟨(R u46 Z675 46),(R (R Z4831 u8 8) u72 72),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u91 Z1389 91),Z6304,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2250 108),Z7297,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z885,Z5216,Z885,Z885⟩,⟨(R u27 Z1565 27),Z6749,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u116 Z2680 116)⟩,⟨⟨Z290,(R (R Z4024 u8 8) u72 72),Z290,Z290⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),Z5639,(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨Z1787,(R Z6920 u6 6),Z1787,Z1787⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4756 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1231,Z6110,Z1231,Z1231⟩,⟨(R u37 Z1974 37),Z7107,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u128 Z3298 128)⟩,⟨⟨Z711,(R (R Z4862 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1422 91),Z6360,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2322 101),Z7345,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z922,Z5328,Z922,Z922⟩,⟨Z1620,Z6779,Z1620,Z1620⟩,(R u54 Z2766 54)⟩,⟨⟨(R Z348 u72 72),Z4168,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1133,Z5974,Z1133,Z1133⟩,⟨(R u108 Z1846 108),(R Z6950 u6 6),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z596,(R (R Z4788 u8 8) u72 72),Z596,Z596⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6174,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2060 u72 72),Z7178,(R Z2060 u72 72),(R Z2060 u72 72)⟩,Z3326⟩,⟨⟨(R u47 Z739 47),(R (R (R Z4891 u8 8) u72 72) u124 124),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R Z1498 u85 85),Z6459,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u47 Z2401 47),Z7425,(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3861,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z979 91),Z5366,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1646,Z6821,Z1646,Z1646⟩,Z2841⟩,⟨⟨Z459,(R Z4360 u124 124),Z459,Z459⟩,⟨(R u21 Z1164 21),(R Z6030 u6 6),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z1862 108),(R Z7007 u6 6),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R Z4808 u8 8) u72 72),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1357,Z6234,Z1357,Z1357⟩,⟨(R u46 Z2134 46),Z7229,(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z3390⟩,⟨⟨Z777,Z4989,Z777,Z777⟩,⟨Z1515,Z6534,Z1515,Z1515⟩,⟨(R Z2511 u53 53),Z7510,(R Z2511 u53 53),(R Z2511 u53 53)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3691,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z826,Z5098,Z826,Z826⟩,⟨Z1546,(R Z6729 u6 6),Z1546,Z1546⟩,⟨(R Z2616 u52 52),Z7665,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R Z167 u8 8),(R (R Z3991 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u116 Z1028 116),Z5441,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1734 u38 38),(R Z6893 u6 6),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨Z510,(R (R Z4738 u8 8) u72 72),Z510,Z510⟩,⟨Z1210,(R Z6068 u6 6),Z1210,Z1210⟩,⟨(R u101 Z1935 101),Z7070,(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z3211⟩,⟨⟨Z683,(R (R Z4836 u8 8) u72 72),Z683,Z683⟩,⟨(R u91 Z1393 91),Z6312,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2258 108),Z7309,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z5241,Z896,Z896⟩,⟨(R u91 Z1580 91),Z6754,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u116 Z2689 116)⟩,⟨⟨(R Z295 u72 72),(R (R Z4036 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1095,(R Z5847 u124 124),Z1095,Z1095⟩,⟨Z1813,(R Z6924 u6 6),Z1813,Z1813⟩,(R u121 Z2943 121)⟩,⟨⟨Z565,(R (R Z4762 u8 8) u72 72),Z565,Z565⟩,⟨Z1249,Z6124,Z1249,Z1249⟩,⟨(R u101 Z1996 101),Z7116,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u128 Z3305 128)⟩,⟨⟨(R Z721 u110 110),(R (R Z4866 u8 8) u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1428 91),Z6368,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u46 Z2345 46),Z7360,(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z931,Z5340,Z931,Z931⟩,⟨(R Z1630 u64 64),Z6784,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u54 (R (R Z2777 u38 38) u53 53) 54)⟩,⟨⟨Z406,Z4256,Z406,Z406⟩,⟨(R (R Z1144 u85 85) u118 118),Z5986,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u116 Z1850 116),(R Z6972 u6 6),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u121 Z2981 121)⟩,⟨⟨Z603,(R (R Z4795 u8 8) u72 72),Z603,Z603⟩,⟨Z1324,Z6188,Z1324,Z1324⟩,⟨Z2064,Z7188,Z2064,Z2064⟩,Z3341⟩,⟨⟨Z752,Z4906,Z752,Z752⟩,⟨Z1503,Z6463,Z1503,Z1503⟩,⟨(R u47 (R Z2406 u45 45) 47),Z7435,(R u47 (R Z2406 u45 45) 47),(R u47 (R Z2406 u45 45) 47)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,Z5378,Z992,Z992⟩,⟨(R u128 Z1650 128),Z6831,(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2855⟩,⟨⟨Z475,Z4406,Z475,Z475⟩,⟨Z1181,(R Z6040 u6 6),Z1181,Z1181⟩,⟨(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45) u53 53),Z7039,(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45) u53 53),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45) u53 53)⟩,(R u121 Z3136 121)⟩,⟨⟨Z645,(R (R Z4812 u8 8) u72 72),Z645,Z645⟩,⟨(R u27 Z1371 27),Z6246,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2147 108),Z7239,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3415⟩,⟨⟨Z789,(R Z5070 u124 124),Z789,Z789⟩,⟨Z1519,Z6562,Z1519,Z1519⟩,⟨(R u121 Z2532 121),Z7520,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z830,Z5116,Z830,Z830⟩,⟨Z1550,Z6734,Z1550,Z1550⟩,⟨(R u116 Z2626 116),Z7697,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4000 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1032,Z5469,Z1032,Z1032⟩,⟨Z1759,(R Z6903 u6 6),Z1759,Z1759⟩,(R u57 Z2929 57)⟩,⟨⟨(R u27 Z522 27),(R (R Z4747 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1219,(R Z6072 u6 6),Z1219,Z1219⟩,⟨(R u47 (R u37 Z1960 37) 47),Z7074,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u128 Z3239 128)⟩,⟨⟨Z698,(R (R (R Z4846 u8 8) u72 72) u124 124),Z698,Z698⟩,⟨(R u27 Z1398 27),Z6316,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2267 108),Z7318,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3491⟩⟩,⟨⟨⟨Z35,Z3780,Z35,Z35⟩,⟨Z905,Z5313,Z905,Z905⟩,⟨(R u91 Z1590 91),Z6764,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u116 Z2696 116)⟩,⟨⟨Z300,(R (R Z4048 u8 8) u72 72),Z300,Z300⟩,⟨(R u21 Z1100 21),(R Z5954 u6 6),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1818,(R Z6935 u6 6),Z1818,Z1818⟩,(R u57 Z2947 57)⟩,⟨⟨Z582,(R (R Z4768 u8 8) u72 72),Z582,Z582⟩,⟨(R Z1253 u72 72),Z6132,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2028,Z7126,Z2028,Z2028⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z726,(R (R Z4874 u8 8) u72 72),Z726,Z726⟩,⟨(R u21 Z1461 21),Z6372,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u46 (R (R Z2353 u38 38) u45 45) 46),Z7399,(R u46 (R (R Z2353 u38 38) u45 45) 46),(R u46 (R (R Z2353 u38 38) u45 45) 46)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z935,Z5350,Z935,Z935⟩,⟨Z1635,Z6795,Z1635,Z1635⟩,Z2811⟩,⟨⟨(R u1 Z424 1),Z4271,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1148,Z5993,Z1148,Z1148⟩,⟨(R u116 Z1854 116),(R Z6982 u6 6),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u108 Z607 108),(R (R Z4800 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1344,Z6198,Z1344,Z1344⟩,⟨(R u121 Z2096 121),Z7193,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3355⟩,⟨⟨Z761,Z4919,Z761,Z761⟩,⟨Z1507,Z6494,Z1507,Z1507⟩,⟨(R u47 (R u46 Z2439 46) 47),Z7445,(R u47 (R u46 Z2439 46) 47),(R u47 (R u46 Z2439 46) 47)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1006,Z5417,Z1006,Z1006⟩,⟨Z1659,Z6846,Z1659,Z1659⟩,Z2859⟩,⟨⟨Z484,Z4512,Z484,Z484⟩,⟨Z1193,(R Z6046 u6 6),Z1193,Z1193⟩,⟨(R u101 Z1892 101),Z7044,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z665,(R (R Z4816 u8 8) u72 72),Z665,Z665⟩,⟨(R u91 Z1380 91),Z6258,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2168 u110 110),Z7249,(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3432⟩,⟨⟨(R Z799 u8 8),Z5077,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1529,Z6622,Z1529,Z1529⟩,⟨(R u54 Z2558 54),Z7531,(R u54 Z2558 54),(R u54 Z2558 54)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z859 65),Z5150,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1558 27),Z6739,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2646,Z7739,Z2646,Z2646⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4016 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1036,Z5594,Z1036,Z1036⟩,⟨Z1763,(R Z6908 u6 6),Z1763,Z1763⟩,(R u121 Z2934 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4752 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1225 u8 8),(R Z6096 u6 6),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z1970 37),Z7085,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z3263 u111 111)⟩,⟨⟨Z703,(R (R Z4855 u8 8) u72 72),Z703,Z703⟩,⟨(R u27 Z1402 27),Z6342,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R u108 Z2273 108) u124 124),Z7335,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z910,(R Z5324 u124 124),Z910,Z910⟩,⟨(R u91 Z1597 91),Z6769,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2738 101)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4135,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u54 Z1108 54),Z5962,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1831,(R Z6944 u6 6),Z1831,Z1831⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z590 u44 44),(R (R Z4784 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6140,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2035 u8 8) u38 38),Z7137,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3317⟩,⟨⟨Z732,(R (R Z4885 u8 8) u72 72),Z732,Z732⟩,⟨Z1483,Z6454,Z1483,Z1483⟩,⟨(R u47 Z2389 47),Z7403,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z967 91),Z5361,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1642 128),Z6804,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R Z2827 u53 53)⟩,⟨⟨(R u65 Z441 65),Z4324,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u21 Z1152 21),Z5998,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6992 u6 6),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u108 Z611 108),(R (R Z4804 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1352,Z6203,Z1352,Z1352⟩,⟨Z2112,Z7205,Z2112,Z2112⟩,Z3384⟩,⟨⟨(R Z773 u111 111),Z4954,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1511,Z6502,Z1511,Z1511⟩,⟨(R u108 Z2479 108),Z7466,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3613⟩⟩,⟨⟨⟨Z149,(R (R Z3976 u8 8) u72 72),Z149,Z149⟩,⟨Z1016,Z5422,Z1016,Z1016⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6884 u6 6),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u54 Z2875 54)⟩,⟨⟨Z497,Z4680,Z497,Z497⟩,⟨(R Z1197 u85 85),(R Z6054 u6 6),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1896 101),Z7054,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z3155⟩,⟨⟨Z670,(R (R Z4826 u8 8) u72 72),Z670,Z670⟩,⟨(R u91 Z1384 91),Z6286,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2198 108),Z7270,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3441⟩,⟨⟨(R Z803 u8 8),Z5088,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1535,(R Z6715 u6 6),Z1535,Z1535⟩,⟨(R u116 Z2571 116),Z7634,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z815,Z5094,Z815,Z815⟩,⟨Z1543,(R Z6721 u6 6),Z1543,Z1543⟩,⟨Z2594,Z7650,Z2594,Z2594⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z3984 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u116 Z1025 116),Z5436,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1712,(R Z6890 u6 6),Z1712,Z1712⟩,(R u128 Z2894 128)⟩,⟨⟨Z507,(R (R Z4735 u8 8) u72 72),Z507,Z507⟩,⟨Z1202,(R Z6062 u6 6),Z1202,Z1202⟩,⟨(R u101 Z1903 101),Z7060,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u128 Z3188 128)⟩,⟨⟨Z677,(R (R Z4832 u8 8) u72 72),Z677,Z677⟩,⟨(R u91 Z1390 91),Z6306,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2251 108),Z7298,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3754,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z887,Z5230,Z887,Z887⟩,⟨(R u27 Z1566 27),Z6750,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u116 Z2683 116)⟩,⟨⟨Z292,(R (R Z4028 u8 8) u72 72),Z292,Z292⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z5648,(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨Z1788,(R Z6921 u6 6),Z1788,Z1788⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z555 91),(R (R Z4757 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1232,Z6112,Z1232,Z1232⟩,⟨(R u101 Z1985 101),Z7108,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u128 Z3299 128)⟩,⟨⟨Z714,(R (R Z4863 u8 8) u72 72),Z714,Z714⟩,⟨(R u91 Z1423 91),Z6362,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2325 u110 110) u111 111),Z7351,(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3817,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z924,Z5329,Z924,Z924⟩,⟨Z1623,Z6781,Z1623,Z1623⟩,(R u54 Z2768 54)⟩,⟨⟨(R Z349 u72 72),(R Z4180 u124 124),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1135,Z5976,Z1135,Z1135⟩,⟨(R u116 Z1847 116),(R Z6951 u6 6),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u108 Z598 108),(R (R Z4789 u8 8) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6176,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2061 u72 72),Z7179,(R Z2061 u72 72),(R Z2061 u72 72)⟩,Z3327⟩,⟨⟨(R u47 Z742 47),(R (R (R Z4898 u8 8) u72 72) u124 124),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1500,Z6460,Z1500,Z1500⟩,⟨(R u47 Z2402 47),Z7426,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3862,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z980 91),(R Z5370 u124 124),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u128 Z1647 128),Z6827,(R u128 Z1647 128),(R u128 Z1647 128)⟩,Z2850⟩,⟨⟨Z463,Z4363,Z463,Z463⟩,⟨Z1167,(R Z6031 u6 6),Z1167,Z1167⟩,⟨(R u116 Z1863 116),(R Z7014 u6 6),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R Z4809 u8 8) u72 72),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1358,Z6235,Z1358,Z1358⟩,⟨(R u46 Z2135 46),Z7230,(R u46 Z2135 46),(R u46 Z2135 46)⟩,Z3403⟩,⟨⟨Z783,Z5038,Z783,Z783⟩,⟨Z1516,Z6536,Z1516,Z1516⟩,⟨(R u121 Z2516 121),Z7512,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3692,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z827 u72 72),(R Z5099 u124 124),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1547,Z6731,Z1547,Z1547⟩,⟨(R Z2618 u52 52),Z7688,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z175,(R (R Z3992 u8 8) u72 72),Z175,Z175⟩,⟨Z1029,Z5443,Z1029,Z1029⟩,⟨(R Z1735 u38 38),(R Z6899 u6 6),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u116 Z2904 116)⟩,⟨⟨Z511,(R (R Z4739 u8 8) u72 72),Z511,Z511⟩,⟨Z1212,(R Z6069 u6 6),Z1212,Z1212⟩,⟨(R u101 Z1938 101),Z7071,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u47 Z3225 47)⟩,⟨⟨(R u46 Z684 46),(R (R Z4838 u8 8) u72 72),(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1394,Z6313,Z1394,Z1394⟩,⟨(R u108 Z2260 108),Z7310,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z5252,Z898,Z898⟩,⟨(R u91 Z1584 91),Z6755,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u116 Z2692 116)⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4040 u8 8) u72 72) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u21 Z1096 21),Z5895,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1814,(R Z6930 u6 6),Z1814,Z1814⟩,(R u121 Z2944 121)⟩,⟨⟨Z566,(R (R Z4764 u8 8) u72 72),Z566,Z566⟩,⟨(R Z1250 u72 72),Z6126,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z1997 101),Z7118,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u128 Z3306 128)⟩,⟨⟨(R Z722 u110 110),(R (R Z4867 u8 8) u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1446 u124 124),Z6369,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u46 Z2348 46),Z7362,(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z932,Z5341,Z932,Z932⟩,⟨(R Z1631 u64 64),Z6785,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u54 (R (R Z2778 u38 38) u53 53) 54)⟩,⟨⟨(R u1 Z408 1),Z4259,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5988,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1851,(R Z6973 u6 6),Z1851,Z1851⟩,(R u121 Z2982 121)⟩,⟨⟨(R u108 Z604 108),(R (R (R Z4796 u8 8) u72 72) u124 124),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1329,Z6190,Z1329,Z1329⟩,⟨(R u57 Z2067 57),Z7190,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3351⟩,⟨⟨Z753,Z4911,Z753,Z753⟩,⟨Z1504,Z6464,Z1504,Z1504⟩,⟨(R u47 (R Z2408 u45 45) 47),Z7436,(R u47 (R Z2408 u45 45) 47),(R u47 (R Z2408 u45 45) 47)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z995,(R Z5400 u124 124),Z995,Z995⟩,⟨(R u128 Z1651 128),Z6837,(R u128 Z1651 128),(R u128 Z1651 128)⟩,Z2856⟩,⟨⟨Z480,Z4448,Z480,Z480⟩,⟨Z1182,(R Z6042 u6 6),Z1182,Z1182⟩,⟨(R u101 Z1889 101),Z7041,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z647,(R (R Z4813 u8 8) u72 72),Z647,Z647⟩,⟨(R u27 Z1377 27),Z6248,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2157 108),Z7240,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3417⟩,⟨⟨Z793,Z5073,Z793,Z793⟩,⟨Z1524,Z6564,Z1524,Z1524⟩,⟨Z2537,Z7522,Z2537,Z2537⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3742,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R u1 Z836 1) 21),Z5120,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1551,Z6736,Z1551,Z1551⟩,⟨(R u116 Z2627 116),Z7703,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4004 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u116 Z1033 116),(R Z5503 u124 124),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1760,(R Z6905 u6 6),Z1760,Z1760⟩,(R u121 Z2930 121)⟩,⟨⟨(R u27 Z528 27),(R (R (R Z4748 u8 8) u72 72) u124 124),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1222 u8 8),(R Z6093 u6 6),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1961 37),Z7080,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u128 Z3241 128)⟩,⟨⟨Z699,(R (R Z4847 u8 8) u72 72),Z699,Z699⟩,⟨(R u27 Z1399 27),Z6317,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R u108 Z2270 108) u124 124),Z7332,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3784,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z906,Z5314,Z906,Z906⟩,⟨(R u91 Z1591 91),Z6765,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R u116 Z2697 116) u124 124)⟩,⟨⟨Z317,Z4051,Z317,Z317⟩,⟨(R u54 (R u21 Z1102 21) 54),(R Z5955 u6 6),(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z1819,(R Z6936 u6 6),Z1819,Z1819⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z587 u44 44),(R (R Z4769 u8 8) u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1254,Z6134,Z1254,Z1254⟩,⟨(R Z2032 u38 38),Z7128,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R u47 Z728 47),(R (R Z4876 u8 8) u72 72),(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u21 Z1467 21),Z6394,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),Z7400,(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,Z3550⟩⟩,⟨⟨⟨Z88,Z3835,Z88,Z88⟩,⟨(R u27 Z941 27),Z5352,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1636 128),Z6796,(R u128 Z1636 128),(R u128 Z1636 128)⟩,Z2813⟩,⟨⟨Z429,Z4299,Z429,Z429⟩,⟨(R u21 Z1149 21),Z5994,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u108 Z1855 108),(R Z6983 u6 6),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z608,(R (R Z4801 u8 8) u72 72),Z608,Z608⟩,⟨Z1345,Z6200,Z1345,Z1345⟩,⟨(R u121 Z2100 121),Z7194,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3357⟩,⟨⟨Z764,Z4937,Z764,Z764⟩,⟨Z1508,Z6498,Z1508,Z1508⟩,⟨(R u47 Z2444 47),Z7451,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1011 u52 52),Z5418,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6848,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u54 Z2862 54)⟩,⟨⟨Z485,Z4568,Z485,Z485⟩,⟨Z1194,(R Z6047 u6 6),Z1194,Z1194⟩,⟨(R u101 Z1893 101),Z7045,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z666,(R (R Z4819 u8 8) u72 72),Z666,Z666⟩,⟨(R u91 Z1381 91),Z6262,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2170,Z7255,Z2170,Z2170⟩,Z3433⟩,⟨⟨Z800,Z5081,Z800,Z800⟩,⟨Z1531,Z6624,Z1531,Z1531⟩,⟨(R u54 Z2560 54),Z7537,(R u54 Z2560 54),(R u54 Z2560 54)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3747,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z866 65),Z5163,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1559 27),Z6740,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2674 116),Z7746,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4020 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1044 21),Z5596,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1765,(R Z6909 u6 6),Z1765,Z1765⟩,(R u121 Z2935 121)⟩,⟨⟨(R u91 Z546 91),(R (R Z4753 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1227 u8 8),Z6102,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u37 Z1971 37),Z7086,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u128 Z3292 128)⟩,⟨⟨Z705,(R (R Z4857 u8 8) u72 72),Z705,Z705⟩,⟨(R u27 Z1403 27),Z6354,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u108 Z2274 108) u124 124),Z7341,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3811,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z914,Z5325,Z914,Z914⟩,⟨(R u91 Z1598 91),Z6770,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 Z2740 101)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4139,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u54 Z1110 54),Z5966,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6947 u6 6),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z591 u44 44),(R (R Z4785 u8 8) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6162,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2037 u8 8) u38 38),Z7143,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,Z3319⟩,⟨⟨(R u47 Z733 47),(R (R (R Z4886 u8 8) u72 72) u124 124),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R Z1494 u85 85),Z6456,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u47 Z2390 47),Z7409,(R u47 Z2390 47),(R u47 Z2390 47)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z971 91),Z5362,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1643,Z6818,Z1643,Z1643⟩,(R Z2829 u53 53)⟩,⟨⟨(R u65 Z443 65),Z4348,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1158,Z6000,Z1158,Z1158⟩,⟨(R u108 Z1859 108),(R Z6993 u6 6),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z612,(R (R Z4805 u8 8) u72 72),Z612,Z612⟩,⟨Z1354,Z6204,Z1354,Z1354⟩,⟨Z2117,Z7207,Z2117,Z2117⟩,Z3385⟩,⟨⟨(R Z774 u111 111),Z4955,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1512,Z6503,Z1512,Z1512⟩,⟨(R u128 (R u108 Z2480 108) 128),Z7502,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,Z3614⟩⟩,⟨⟨⟨Z151,(R (R Z3979 u8 8) u72 72),Z151,Z151⟩,⟨Z1018,Z5425,Z1018,Z1018⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6885 u6 6),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u128 (R u116 Z2890 116) 128)⟩,⟨⟨Z498,(R Z4684 u124 124),Z498,Z498⟩,⟨(R Z1198 u85 85),(R Z6055 u6 6),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1897 101),Z7056,(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z3158⟩,⟨⟨Z671,(R (R Z4827 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1385 91),Z6288,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2200 108),Z7293,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3443⟩,⟨⟨Z804,Z5089,Z804,Z804⟩,⟨Z1536,(R Z6716 u6 6),Z1536,Z1536⟩,⟨(R u116 Z2581 116),Z7635,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z824 u72 72),Z5096,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1544,(R Z6722 u6 6),Z1544,Z1544⟩,⟨Z2606,Z7652,Z2606,Z2606⟩⟩,⟨⟨Z165,(R (R Z3987 u8 8) u72 72),Z165,Z165⟩,⟨Z1026,Z5437,Z1026,Z1026⟩,⟨Z1726,(R Z6891 u6 6),Z1726,Z1726⟩,Z2895⟩,⟨⟨Z508,(R (R Z4736 u8 8) u72 72),Z508,Z508⟩,⟨Z1206,(R Z6064 u6 6),Z1206,Z1206⟩,⟨(R u101 Z1904 101),Z7066,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u46 Z678 46),(R (R Z4834 u8 8) u72 72),(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u91 Z1391 91),Z6308,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2253 108),Z7299,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z888,Z5231,Z888,Z888⟩,⟨(R u27 Z1570 27),Z6752,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u116 Z2685 116)⟩,⟨⟨Z293,(R (R Z4032 u8 8) u72 72),Z293,Z293⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),Z5661,(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨Z1791,(R Z6922 u6 6),Z1791,Z1791⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z557 91),(R (R Z4758 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1238,Z6114,Z1238,Z1238⟩,⟨(R u101 Z1987 101),Z7109,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u128 Z3300 128)⟩,⟨⟨(R Z719 u110 110),(R (R Z4864 u8 8) u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u91 Z1425 91),Z6364,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 Z2341 46),Z7353,(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,Z5333,Z927,Z927⟩,⟨(R Z1628 u64 64),Z6782,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u54 Z2771 54)⟩,⟨⟨(R Z350 u72 72),Z4183,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1138,Z5982,Z1138,Z1138⟩,⟨Z1848,(R Z6957 u6 6),Z1848,Z1848⟩,(R u121 Z2979 121)⟩,⟨⟨(R u108 Z600 108),(R (R Z4792 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1307,Z6178,Z1307,Z1307⟩,⟨(R Z2062 u72 72),Z7180,(R Z2062 u72 72),(R Z2062 u72 72)⟩,Z3337⟩,⟨⟨(R u47 Z744 47),(R (R Z4899 u8 8) u72 72),(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1501,Z6461,Z1501,Z1501⟩,⟨(R u47 (R Z2403 u45 45) 47),Z7432,(R u47 (R Z2403 u45 45) 47),(R u47 (R Z2403 u45 45) 47)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3863,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z985,Z5371,Z985,Z985⟩,⟨(R u128 Z1648 128),Z6829,(R u128 Z1648 128),(R u128 Z1648 128)⟩,Z2853⟩,⟨⟨Z469,Z4364,Z469,Z469⟩,⟨Z1173,(R Z6034 u6 6),Z1173,Z1173⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7037,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R (R (R Z4810 u8 8) u72 72) u124 124),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u27 Z1363 27),Z6236,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2141 u44 44),Z7236,(R Z2141 u44 44),(R Z2141 u44 44)⟩,Z3412⟩,⟨⟨Z784,Z5058,Z784,Z784⟩,⟨Z1517,Z6538,Z1517,Z1517⟩,⟨(R u121 Z2523 121),Z7513,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3694,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z828 u72 72),Z5100,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1548,Z6732,Z1548,Z1548⟩,⟨(R u116 Z2621 116),Z7689,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z181,(R (R Z3995 u8 8) u72 72),Z181,Z181⟩,⟨(R u116 Z1030 116),Z5452,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1737 u38 38),(R Z6901 u6 6),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u128 Z2905 128)⟩,⟨⟨(R u27 Z515 27),(R (R Z4740 u8 8) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1214,(R Z6070 u6 6),Z1214,Z1214⟩,⟨Z1958,Z7072,Z1958,Z1958⟩,(R u47 Z3231 47)⟩,⟨⟨(R u46 Z687 46),(R (R Z4842 u8 8) u72 72),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u27 Z1395 27),Z6314,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2262 108),Z7311,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z901,Z5279,Z901,Z901⟩,⟨(R u91 Z1585 91),Z6756,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R u116 Z2694 116) u124 124)⟩,⟨⟨(R Z297 u72 72),(R (R Z4043 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u21 Z1097 21),Z5907,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1815,(R Z6932 u6 6),Z1815,Z1815⟩,(R u121 Z2945 121)⟩,⟨⟨Z570,(R (R (R Z4765 u8 8) u72 72) u124 124),Z570,Z570⟩,⟨(R Z1251 u72 72),Z6128,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z2000 101),Z7119,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u128 Z3310 128)⟩,⟨⟨(R Z723 u110 110),(R (R Z4869 u8 8) u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1447,Z6370,Z1447,Z1447⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),Z7368,(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z933,Z5345,Z933,Z933⟩,⟨(R Z1632 u64 64),Z6791,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u54 (R Z2779 u38 38) 54)⟩,⟨⟨(R u1 Z411 1),Z4263,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5990,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6974 u6 6),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z605,(R (R Z4797 u8 8) u72 72),Z605,Z605⟩,⟨Z1330,Z6192,Z1330,Z1330⟩,⟨(R u57 Z2074 57),Z7191,(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3352⟩,⟨⟨Z755,Z4917,Z755,Z755⟩,⟨Z1505,Z6486,Z1505,Z1505⟩,⟨Z2435,Z7442,Z2435,Z2435⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1001,Z5401,Z1001,Z1001⟩,⟨(R u128 Z1652 128),Z6839,(R u128 Z1652 128),(R u128 Z1652 128)⟩,Z2857⟩,⟨⟨Z481,Z4456,Z481,Z481⟩,⟨Z1183,(R Z6044 u6 6),Z1183,Z1183⟩,⟨(R u101 Z1890 101),Z7042,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z648,(R (R Z4814 u8 8) u72 72),Z648,Z648⟩,⟨(R u91 Z1378 91),Z6250,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2158 108),Z7246,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3420⟩,⟨⟨Z796,Z5075,Z796,Z796⟩,⟨Z1526,Z6570,Z1526,Z1526⟩,⟨Z2541,Z7523,Z2541,Z2541⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3743,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z5125,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1552,Z6737,Z1552,Z1552⟩,⟨(R u116 Z2630 116),Z7710,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z191,(R (R Z4008 u8 8) u72 72),Z191,Z191⟩,⟨(R u116 Z1034 116),Z5587,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1761,(R Z6906 u6 6),Z1761,Z1761⟩,(R u121 Z2931 121)⟩,⟨⟨Z534,(R (R Z4749 u8 8) u72 72),Z534,Z534⟩,⟨Z1223,(R Z6094 u6 6),Z1223,Z1223⟩,⟨(R u37 Z1962 37),Z7083,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u128 Z3246 128)⟩,⟨⟨Z700,(R (R Z4852 u8 8) u72 72),Z700,Z700⟩,⟨(R u27 Z1400 27),Z6318,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2271 108),Z7333,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3786,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z908,Z5316,Z908,Z908⟩,⟨(R u91 Z1592 91),Z6767,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R u116 Z2698 116) u124 124)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4052,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u54 (R u21 Z1104 21) 54),(R Z5956 u6 6),(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1822,(R Z6937 u6 6),Z1822,Z1822⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z588 u44 44),(R (R Z4770 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6136,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7129,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z729,(R (R Z4883 u8 8) u72 72),Z729,Z729⟩,⟨Z1470,Z6450,Z1470,Z1470⟩,⟨(R u46 (R Z2355 u38 38) 46),Z7401,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3837,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z945 27),Z5356,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1640,Z6797,Z1640,Z1640⟩,Z2815⟩,⟨⟨(R u65 Z434 65),(R Z4303 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1150 21),Z5995,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u116 Z1856 116),(R Z6984 u6 6),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u108 Z609 108),(R (R Z4802 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1347,Z6201,Z1347,Z1347⟩,⟨(R u121 Z2102 121),Z7200,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3359⟩,⟨⟨Z771,Z4946,Z771,Z771⟩,⟨Z1509,Z6500,Z1509,Z1509⟩,⟨(R u46 Z2450 46),Z7453,(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3603⟩⟩,⟨⟨⟨Z139,Z3883,Z139,Z139⟩,⟨(R Z1013 u52 52),Z5419,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6854,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u54 Z2863 54)⟩,⟨⟨Z489,Z4576,Z489,Z489⟩,⟨(R Z1195 u85 85),(R Z6048 u6 6),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1894 101),Z7051,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z668,(R (R Z4822 u8 8) u72 72),Z668,Z668⟩,⟨(R u91 Z1382 91),Z6263,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u47 Z2181 47),Z7257,(R u47 Z2181 47),(R u47 Z2181 47)⟩,Z3437⟩,⟨⟨(R Z801 u8 8),(R Z5085 u124 124),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1532,(R Z6713 u6 6),Z1532,Z1532⟩,⟨(R Z2565 u52 52),Z7544,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3749,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z878 u85 85),(R Z5187 u124 124),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1560 27),Z6746,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2676 116),Z7774,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4022 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1053 21),Z5606,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1773,(R Z6915 u6 6),Z1773,Z1773⟩,(R u121 Z2936 121)⟩,⟨⟨(R u91 Z548 91),(R (R Z4754 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1228,Z6106,Z1228,Z1228⟩,⟨(R u47 (R u37 Z1972 37) 47),Z7087,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R u128 Z3293 128)⟩,⟨⟨Z708,(R (R Z4859 u8 8) u72 72),Z708,Z708⟩,⟨(R u27 Z1404 27),Z6356,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R u108 Z2275 108) u124 124),Z7343,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z920,Z5326,Z920,Z920⟩,⟨Z1606,Z6771,Z1606,Z1606⟩,(R (R Z2748 u85 85) u118 118)⟩,⟨⟨(R Z326 u5 5),Z4140,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u54 Z1113 54),Z5970,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6948 u6 6),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u57 Z2953 57)⟩,⟨⟨Z592,(R (R Z4786 u8 8) u72 72),Z592,Z592⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6170,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2058,Z7150,Z2058,Z2058⟩,Z3321⟩,⟨⟨(R u47 Z734 47),(R (R Z4887 u8 8) u72 72),(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R Z1495 u85 85),Z6457,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u47 Z2391 47),Z7423,(R u47 Z2391 47),(R u47 Z2391 47)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3859,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z973 91),Z5363,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1644,Z6819,Z1644,Z1644⟩,(R Z2830 u53 53)⟩,⟨⟨(R u65 Z450 65),Z4355,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1160 21),Z6022,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u116 Z1860 116),(R Z6999 u6 6),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z618,(R (R Z4806 u8 8) u72 72),Z618,Z618⟩,⟨Z1355,Z6226,Z1355,Z1355⟩,⟨(R u46 Z2122 46),Z7227,(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z3386⟩,⟨⟨(R Z775 u111 111),Z4960,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1513,Z6504,Z1513,Z1513⟩,⟨(R u128 Z2481 128),Z7503,(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3616⟩⟩,⟨⟨⟨Z161,(R (R Z3980 u8 8) u72 72),Z161,Z161⟩,⟨(R u116 Z1019 116),Z5427,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6886 u6 6),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u116 Z2891 116)⟩,⟨⟨Z500,Z4688,Z500,Z500⟩,⟨Z1199,(R Z6056 u6 6),Z1199,Z1199⟩,⟨(R u101 Z1898 101),Z7057,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u54 (R u46 Z3166 46) 54)⟩,⟨⟨Z672,(R (R Z4828 u8 8) u72 72),Z672,Z672⟩,⟨(R u91 Z1387 91),Z6294,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2205 108),Z7295,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3445⟩,⟨⟨Z806,Z5090,Z806,Z806⟩,⟨Z1537,(R Z6717 u6 6),Z1537,Z1537⟩,⟨(R u116 Z2582 116),Z7641,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41658 ok41658)
