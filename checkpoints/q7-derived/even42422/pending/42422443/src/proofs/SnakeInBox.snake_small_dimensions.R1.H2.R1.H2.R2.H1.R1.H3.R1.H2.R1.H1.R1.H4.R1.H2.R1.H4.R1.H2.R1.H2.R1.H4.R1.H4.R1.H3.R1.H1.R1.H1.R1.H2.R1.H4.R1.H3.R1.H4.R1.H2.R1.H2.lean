import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s37216 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 57349) (lf 57349)) (node (lf 11745419399) (lf 125355869110316) (lf 11745419399) (lf 11745419399)) (node (lf 179226167279622) (lf 1117019164310962240) (lf 179226167279622) (lf 179226167279622)) (node (lf 139104127639725) (lf 8191201120230085984264) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 900812294652502150) (lf 3342703) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 62126769446957) (lf 16913318012) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107603027) (lf 806241099449761800) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 8117261028144852451348) (lf 2056419) (lf 2056419))) (node (node (lf 14429642887) (lf 810740301231980584) (lf 14429642887) (lf 14429642887)) (node (lf 8120639541) (lf 1080990365010231326) (lf 8120639541) (lf 8120639541)) (node (lf 8255135771) (lf 1112485875318915098) (lf 8255135771) (lf 8255135771)) (node (lf 141304224768189) (lf 9445579739234849751088) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 52228882915343) (lf 1080987065200279648) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905971869) (lf 1080990365949755436) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101321425) (lf 1062957276212330564) (lf 15101321425) (lf 15101321425)) (lf 9482770506747171700960))) (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 3154485283) (lf 15436513332) (lf 3154485283) (lf 3154485283)) (node (lf 114912455598217) (lf 9150611991234194735176) (lf 114912455598217) (lf 114912455598217)) (node (lf 24562761774) (lf 9445732839631948070920) (lf 24562761774) (lf 24562761774))) (node (node (lf 113811198697607) (lf 3359103) (lf 113811198697607) (lf 113811198697607)) (node (lf 1080969475564880040) (lf 7895918118056491204636) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 121510330785989) (lf 1112518859460280328) (lf 121510330785989) (lf 121510330785989)) (node (lf 7852564533) (lf 9445579723841686962196) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393353) (lf 1135002772938129454) (lf 12416393353) (lf 12416393353)) (node (lf 16711622809) (lf 9150449844055423057960) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057693) (lf 1112518860668239898) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513899808129212) (lf 7674728343549600366652) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191210140077751713934) (lf 131951596797976) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 9298023799943902789678) (lf 8523341855) (lf 8523341855)) (node (lf 15504023779) (lf 1062970470351863900) (lf 15504023779) (lf 15504023779)) (lf 3178761))) (node (node (node (lf 1220741) (lf 3342673) (lf 1220741) (lf 1220741)) (node (lf 7315267629) (lf 136352327729216) (lf 7315267629) (lf 7315267629)) (node (lf 1925339) (lf 9372026976508780085344) (lf 1925339) (lf 1925339)) (node (lf 7584194641) (lf 9445426598155821203470) (lf 7584194641) (lf 7584194641))) (node (node (lf 1220629) (lf 15033524320) (lf 1220629) (lf 1220629)) (node (lf 11363716797751741530132) (lf 9371720694350722990108) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12618104422856248672278) (lf 1112503466699915278) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2089207) (lf 6936768489915630878746) (lf 2089207) (lf 2089207))) (node (node (lf 120409073901723) (lf 1116994971498381370) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738222026797) (lf 1080990365681319976) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298154428528259072156) (lf 999897535378866224) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023841377) (lf 8191291225207982391364) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 123158188490904) (lf 92369580261406) (lf 123158188490904) (lf 123158188490904)) (node (lf 11806492703664705568816) (lf 8265006135112823734324) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16510673122) (lf 7674485120582419595272) (lf 16510673122) (lf 16510673122)) (lf 3227925))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 105015240155279) (lf 136353804124246) (lf 105015240155279) (lf 105015240155279)) (node (lf 184724396580936) (lf 135799215906830) (lf 184724396580936) (lf 184724396580936)) (node (lf 140753663295664) (lf 8191237152325639897102) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 6641530511650192507012) (lf 774704907143184412) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515687) (lf 1035951070067294236) (lf 1515687) (lf 1515687)) (node (lf 16711950537) (lf 1112496870032703508) (lf 16711950537) (lf 16711950537)) (node (lf 16980598971) (lf 8707745992987516633114) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241624093) (lf 1080973871060746312) (lf 6241624093) (lf 6241624093)) (node (lf 68723570810925) (lf 1035930180419797036) (lf 68723570810925) (lf 68723570810925)) (node (lf 8265145767599913156766) (lf 999902479355985980) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926620958785) (lf 9445732885811436437596) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15369412781) (lf 117659019165736) (lf 15369412781) (lf 15369412781)) (node (lf 1614019) (lf 8855337977568157040698) (lf 1614019) (lf 1614019)) (node (lf 1621357445216010280) (lf 7231817306008113594376) (lf 1621357445216010280) (lf 1621357445216010280)) (lf 3195179)))) (node (node (node (node (lf 286727) (lf 3277117) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 139649520484396) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 9372026958916594040896) (lf 1646665) (lf 1646665)) (node (lf 139104396091565) (lf 8117450172732132589576) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3020136453) (lf 3252619) (lf 3020136453) (lf 3020136453)) (node (lf 11216124835161333661736) (lf 139654083887216) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14698586323) (lf 1112492471180820488) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 6936768486617095995412) (lf 1859763) (lf 1859763))) (node (node (lf 10330428896601853558792) (lf 1008898684836642856) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825541145) (lf 7379472340983537303592) (lf 3825541145) (lf 3825541145)) (node (lf 14832853147) (lf 882803943590625306) (lf 14832853147) (lf 14832853147)) (node (lf 141304224719069) (lf 8707746005082144538672) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10671579287) (lf 1117018065000661092) (lf 10671579287) (lf 10671579287)) (node (lf 9298023808194401697948) (lf 9372026947921477763116) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101321425) (lf 990906273405468723) (lf 15101321425) (lf 15101321425)) (lf 9482761497348356702400))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 163831125229612) (lf 109963645616186) (lf 163831125229612) (lf 163831125229612)) (node (lf 2703450) (lf 9150666034429723279432) (lf 2703450) (lf 2703450)) (node (lf 1974385) (lf 7231790287708884205582) (lf 1974385) (lf 1974385))) (node (node (lf 927837191354310794) (lf 10201686040) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 483379) (lf 7379454319987958022172) (lf 483379) (lf 483379)) (node (lf 16443482325) (lf 806225706689396750) (lf 16443482325) (lf 16443482325)) (node (lf 16712114389) (lf 8707745989688981749780) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269787) (lf 963869285632622644) (lf 1269787) (lf 1269787)) (node (lf 67624193450011) (lf 1035937876732870696) (lf 67624193450011) (lf 67624193450011)) (node (lf 12839492374438441861148) (lf 846775148047990832) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658083935) (lf 9445615774628938547260) (lf 8658083935) (lf 8658083935))) (node (node (lf 12953313433) (lf 98966515908636) (lf 12953313433) (lf 12953313433)) (node (lf 17114341567) (lf 8855446057362144362542) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 1153057309057876060) (lf 1876069) (lf 1876069)) (lf 3178765))) (node (node (node (lf 1006706695) (lf 3424599) (lf 1006706695) (lf 1006706695)) (node (lf 130304812916909) (lf 123158724870216) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027432133) (lf 1080990369707851876) (lf 14027432133) (lf 14027432133)) (node (lf 62129722499121) (lf 8117360104038119899150) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46731190542357) (lf 16107266160) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058197) (lf 7379508363183486566428) (lf 12685058197) (lf 12685058197)) (node (lf 16711868629) (lf 999897533097164814) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710259515448) (lf 8191147086930162090010) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8043618171440365453450) (lf 954868683447631936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 9372026945722454507560) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690034719) (lf 1153019922709741616) (lf 53332690034719) (lf 53332690034719)) (node (lf 70927023808577) (lf 8707854102468317904964) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 11611218083) (lf 117658348077086) (lf 11611218083) (lf 11611218083)) (node (lf 141300197744817) (lf 8265042163909842763828) (lf 141300197744817) (lf 141300197744817)) (node (lf 135255434215590) (lf 9445372551661757775880) (lf 135255434215590) (lf 135255434215590)) (lf 3490073))) (node (node (node (lf 9740205152082650513412) (lf 3309929) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 104465417232526) (lf 15436873824) (lf 104465417232526) (lf 104465417232526)) (node (lf 123709085573321) (lf 135802302988339) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007699) (lf 8191291195521168441358) (lf 1007699) (lf 1007699))) (node (node (lf 7822230220957683957892) (lf 1026927927893983260) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466535) (lf 8855464061865049227292) (lf 1466535) (lf 1466535)) (node (lf 1117015867253227720) (lf 990873288056397844) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16846250171) (lf 8707800036183045177370) (lf 16846250171) (lf 16846250171))) (node (node (lf 14832345243) (lf 1008922874092453972) (lf 14832345243) (lf 14832345243)) (node (lf 95509714816837451367415836) (lf 1035933478954729516) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9371950412022486253726) (lf 1112518862949941308) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304359002353)) (node (node (lf 1026915284316078212) (lf 131952670539816) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 55531042054213) (lf 9150611983537613340730) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941613) (lf 8707556831907562078216) (lf 1941613) (lf 1941613)) (lf 3178801)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 15436464174) (lf 11879653543) (lf 11879653543)) (node (lf 663625) (lf 1035944475950219336) (lf 663625) (lf 663625)) (node (lf 139104127393965) (lf 8117504215927661133832) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 147337511141380) (lf 3506553) (lf 147337511141380) (lf 147337511141380)) (node (lf 132504104607919) (lf 8855139800492854706200) (lf 132504104607919) (lf 132504104607919)) (node (lf 8043744303020015894674) (lf 936847137911209992) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389599349) (lf 8191147083631627206676) (lf 8389599349) (lf 8389599349))) (node (node (lf 84122774184073) (lf 1008900883859898412) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622761) (lf 9150368779262130241576) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 1112503467505221658) (lf 14698569883) (lf 14698569883)) (node (lf 141304224522429) (lf 8707800048277673082928) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10671546511) (lf 139653412905086) (lf 10671546511) (lf 10671546511)) (node (lf 1564735) (lf 8412526041208705155118) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 999913472794427443) (lf 1843421) (lf 1843421)) (lf 3252619))) (node (node (node (lf 1409359877) (lf 3195211) (lf 1409359877) (lf 1409359877)) (node (lf 4094042157) (lf 15436562490) (lf 4094042157) (lf 4094042157)) (node (lf 1925325) (lf 1080990368768327766) (lf 1925325) (lf 1925325)) (node (lf 7584194609) (lf 8707529813608332689422) (lf 7584194609) (lf 7584194609))) (node (node (lf 82814444134824463330082835) (lf 11543863340) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1532083) (lf 9150341751067296202780) (lf 1532083) (lf 1532083)) (node (lf 16443416725) (lf 792711603165724686) (lf 16443416725) (lf 16443416725)) (node (lf 16980549813) (lf 8707800032884510294036) (lf 16980549813) (lf 16980549813))) (node (node (lf 50031738740763) (lf 1116991672963498036) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001394393243) (lf 1035945573314379816) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218709) (lf 1112496871911751728) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153061709118619870) (lf 9445669817824467091516) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 15100780697) (lf 116558702215196) (lf 15100780697) (lf 15100780697)) (node (lf 12819226783) (lf 1080990366083973166) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681093) (lf 1153057309192093790) (lf 130307497681093) (lf 130307497681093)) (lf 3293453))) (node (node (node (lf 122887) (lf 3293533) (lf 122887) (lf 122887)) (node (lf 4228259887) (lf 138551887888456) (lf 4228259887) (lf 4228259887)) (node (lf 15906480325) (lf 1117024664419238000) (lf 15906480325) (lf 15906480325)) (node (lf 70926083956785) (lf 7231970431693979353102) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 83418980732527781374738436) (lf 810731505138958360) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516153) (lf 8855301932278463594524) (lf 516153) (lf 516153)) (node (lf 16711868617) (lf 1153019920428040206) (lf 16711868617) (lf 16711868617)) (node (lf 1153058410315284664) (lf 7674692296060883664922) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537051025429) (lf 126456723234880) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860061) (lf 9371729710346070769708) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364451415) (lf 1112496872717058108) (lf 69825364451415) (lf 69825364451415)) (node (lf 70926889590897) (lf 9445795923012080205892) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 15369412771) (lf 136350046027806) (lf 15369412771) (lf 15369412771)) (node (lf 12953559217) (lf 9298167918430513791028) (lf 12953559217) (lf 12953559217)) (node (lf 8121000009) (lf 7231790284410349322248) (lf 8121000009) (lf 8121000009)) (lf 3244315))) (node (node (node (lf 92919001325703) (lf 3309933) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941189365801) (lf 139653010145376) (lf 26941189365801) (lf 26941189365801)) (node (lf 132506252353737) (lf 806222407751811080) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056437) (lf 8707854072781503954958) (lf 2056437) (lf 2056437))) (node (node (lf 5838675991) (lf 1144000076588236828) (lf 5838675991) (lf 5838675991)) (node (lf 2023615) (lf 9150666010240467468316) (lf 2023615) (lf 2023615)) (node (lf 1117015867118911640) (lf 1062930883168067604) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70926889492573) (lf 9445723842328297963546) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12684861589) (lf 1135023663659057236) (lf 12684861589) (lf 12684861589)) (node (lf 139100906021037) (lf 9371810775139363586092) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010329681) (lf 1153057306910392380) (lf 70925010329681) (lf 70925010329681)) (lf 141304358772929)) (node (node (lf 1368103) (lf 95669054717996) (lf 1368103) (lf 1368103)) (node (lf 1459221260487139332) (lf 1035937878343483456) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1639371844329701420) (lf 7674638242969750470664) (lf 1639371844329701420) (lf 1639371844329701420)) (lf 3375413)))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 11879653513) (lf 102266661453876) (lf 11879653513) (lf 11879653513)) (node (lf 44535120437257) (lf 9298167929425630068808) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298240007368015970476) (lf 8191345235418162102280) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 148437156880390) (lf 3391869) (lf 148437156880390) (lf 148437156880390)) (node (lf 864788446912544936) (lf 8265042148516679974936) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12544308438262509879316) (lf 1112510063367127048) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566565) (lf 7674692292762348781588) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393365) (lf 963865987097739310) (lf 12416393365) (lf 12416393365)) (node (lf 12953526425) (lf 7822257249148155150376) (lf 12953526425) (lf 12953526425)) (node (lf 51133398294557) (lf 999883785980239898) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104127525053) (lf 9445723854422925869104) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 87421577519247) (lf 1135043454868357240) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523358271) (lf 8265006131814288850990) (lf 8523358271) (lf 8523358271)) (node (lf 17248821457) (lf 1112518864292118608) (lf 17248821457) (lf 17248821457)) (lf 3416479))) (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (node (lf 7315365933) (lf 139650460008506) (lf 7315365933) (lf 7315365933)) (node (lf 1925327) (lf 1135033564967960672) (lf 1925327) (lf 1925327)) (node (lf 8657969233) (lf 7231817309306648477710) (lf 8657969233) (lf 8657969233))) (node (node (lf 10403111059) (lf 12483387450) (lf 10403111059) (lf 10403111059)) (node (lf 64325255864341) (lf 7084324429206577840156) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 1112492471583473678) (lf 134704470204565) (lf 134704470204565)) (node (lf 991351) (lf 9445723839029763080212) (lf 991351) (lf 991351))) (node (node (lf 10404369013426366930962) (lf 954865384912748602) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1126003273486450842) (lf 9371954888128416448552) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298167940976811344076) (lf 990888681219186736) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1148555360443547838) (lf 8707863105269526151228) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 123155906789528) (lf 131951865233436) (lf 123155906789528) (lf 123155906789528)) (node (lf 70922862567473) (lf 7084387492795500675124) (lf 70922862567473) (lf 70922862567473)) (node (lf 16443613413) (lf 5682236760618164142088) (lf 16443613413) (lf 16443613413)) (lf 3244303))) (node (node (node (lf 11208302727) (lf 3277151) (lf 11208302727) (lf 11208302727)) (node (lf 3288719375) (lf 131955623329876) (lf 3288719375) (lf 3288719375)) (node (lf 14966972559) (lf 9372063014101892137072) (lf 14966972559) (lf 14966972559)) (node (lf 141303419117745) (lf 8707709957593427836942) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 99516339658901) (lf 126454038880280) (lf 99516339658901) (lf 99516339658901)) (node (lf 516119) (lf 8855392004271011168284) (lf 516119) (lf 516119)) (node (lf 15101239449) (lf 846758097833058324) (lf 15101239449) (lf 15101239449)) (node (lf 8523833403) (lf 9445579727140221845530) (lf 8523833403) (lf 8523833403))) (node (node (lf 51131384569883) (lf 1144019867797536832) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221912093) (lf 1035926881884864556) (lf 35738221912093) (lf 35738221912093)) (node (lf 12913288357932669026334) (lf 990895284127760444) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 70926889525313) (lf 8707863116264642429008) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 12148088965) (lf 95668786282536) (lf 12148088965) (lf 12148088965)) (node (lf 141300197695665) (lf 1035933479894253626) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121098281) (lf 8707529810309797806088) (lf 8121098281) (lf 8121098281)) (lf 3490077))) (node (node (node (lf 756688309476966532) (lf 3244399) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 62125695688745) (lf 138553766936676) (lf 62125695688745) (lf 62125695688745)) (node (lf 1080987069898670284) (lf 666607519627640840) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2056439) (lf 9445795893325266255886) (lf 2056439) (lf 2056439))) (node (node (lf 10671546515) (lf 954849991749959710) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 9372062967922403770396) (lf 1515577) (lf 1515577)) (node (lf 6241869851) (lf 1153002877057654804) (lf 6241869851) (lf 6241869851)) (node (lf 114852675792889672658419804) (lf 7674692308155511570480) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990895282651873428) (lf 1135024763170685014) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139101174472885) (lf 8855446056262632734764) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101321437) (lf 1112510067393658948) (lf 15101321437) (lf 15101321437)) (lf 141304224686305)) (node (node (lf 11342766215) (lf 109962706092076) (lf 11342766215) (lf 11342766215)) (node (lf 8412634141899923931268) (lf 9298167925027583557696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507057873125) (lf 9445525674049088651272) (lf 132507057873125) (lf 132507057873125)) (lf 3522869))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 131952938975276) (lf 15503581351) (lf 15503581351)) (node (lf 21878079494) (lf 1135033562820476992) (lf 21878079494) (lf 21878079494)) (node (lf 139104396091621) (lf 8707709954294892953608) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 900812294652502148) (lf 3359091) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 62126769446953) (lf 17047535742) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704933395) (lf 1112485874110955528) (lf 5704933395) (lf 5704933395)) (node (lf 2056403) (lf 8191048004439824875540) (lf 2056403) (lf 2056403))) (node (node (lf 1253401) (lf 837761898996252712) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 6641602578033813061672) (lf 4362543145) (lf 4362543145)) (node (lf 14967087323) (lf 846761396367941658) (lf 14967087323) (lf 14967087323)) (node (lf 139105067180253) (lf 7674728336952530599984) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 52228882882575) (lf 1117015862219309152) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100905906333) (lf 1117019162968784940) (lf 139100905906333) (lf 139100905906333)) (node (lf 17248821471) (lf 1062957272185798724) (lf 17248821471) (lf 17248821471)) (lf 9482770506747171569856))) (node (node (node (lf 1335435) (lf 3342661) (lf 1335435) (lf 1335435)) (node (lf 3959808045) (lf 131953475846196) (lf 3959808045) (lf 3959808045)) (node (lf 13490495625) (lf 1080990367828803656) (lf 13490495625) (lf 13490495625)) (node (lf 201219084517422) (lf 9445795890026731372552) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 783713206178758790) (lf 3383707) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1080969475564863656) (lf 8264852999531353325596) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 121510330785941) (lf 1153019920025387016) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852433461) (lf 7674728321559367811092) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253513) (lf 1144009972192886830) (lf 1253513) (lf 1253513)) (node (lf 1531963) (lf 9371810772940340330536) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 1153006175592538138) (lf 68725718556701) (lf 68725718556701)) (node (lf 9335178535360133824700) (lf 8117450201319434911804) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10671595673) (lf 86871887822876) (lf 10671595673) (lf 10671595673)) (node (lf 12953575611) (lf 1035937877135523886) (lf 12953575611) (lf 12953575611)) (node (lf 15772459235) (lf 1112518865097424988) (lf 15772459235) (lf 15772459235)) (lf 3211529))) (node (node (node (lf 13221666949) (lf 3391829) (lf 13221666949) (lf 13221666949)) (node (lf 7315365933) (lf 138551351017536) (lf 7315365933) (lf 7315365933)) (node (lf 1794187) (lf 9298276029010826690656) (lf 1794187) (lf 1794187)) (node (lf 7584194609) (lf 6936768483318561112078) (lf 7584194609) (lf 7584194609))) (node (node (lf 15944596496403) (lf 15301959780) (lf 15944596496403) (lf 15944596496403)) (node (lf 12685090997) (lf 8855220867485170778140) (lf 12685090997) (lf 12685090997)) (node (lf 14967038163) (lf 990869989521514510) (lf 14967038163) (lf 14967038163)) (node (lf 2023655) (lf 7231916395095520575514) (lf 2023655) (lf 2023655))) (node (node (lf 6862900449933387776138) (lf 1135009370007896122) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026781) (lf 1117019162700349480) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976408625308) (lf 1112511165563125808) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70927023841345) (lf 8707800059272789360708) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1335331) (lf 94568603549726) (lf 1335331) (lf 1335331)) (node (lf 106115691421873) (lf 1035933479491600436) (lf 106115691421873) (lf 106115691421873)) (node (lf 135255434215590) (lf 8117206978352254140424) (lf 135255434215590) (lf 135255434215590)) (lf 3277077))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 40134926082057) (lf 40134926082057)) (node (lf 855780697969049742) (lf 138552827412566) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 184725470322760) (lf 98415821119502) (lf 184725470322760) (lf 184725470322760)) (node (lf 1153054011597390000) (lf 8707745986390446866446) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7822122132367603810436) (lf 878296495806578716) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515671) (lf 8855446047466539712540) (lf 1515671) (lf 1515671)) (node (lf 15101141145) (lf 936830091722645524) (lf 15101141145) (lf 15101141145)) (node (lf 17114816747) (lf 9445615755937240875034) (lf 17114816747) (lf 17114816747))) (node (node (lf 10478164998020038606868) (lf 1135017066589290568) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 68723570810909) (lf 8855274919476792344620) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161194654) (lf 1112511166368432188) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926084087873) (lf 9445795936206219739228) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 15369412741) (lf 123156577386536) (lf 15369412741) (lf 15369412741)) (node (lf 1728707) (lf 8412670162993851039802) (lf 1728707) (lf 1728707)) (node (lf 15906726115) (lf 7674539163777948139528) (lf 15906726115) (lf 15906726115)) (lf 3244331)))) (node (node (node (node (lf 286739) (lf 3309885) (lf 286739) (lf 286739)) (node (lf 2751782921) (lf 105564793733166) (lf 2751782921) (lf 2751782921)) (node (lf 5436416069) (lf 9298276011418640646208) (lf 5436416069) (lf 5436416069)) (node (lf 139104127590605) (lf 8191237149027105013768) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 17985404932) (lf 3408249) (lf 17985404932) (lf 17985404932)) (node (lf 132503030849709) (lf 138555109113976) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 882803942382665736) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 7231916391796985692180) (lf 1728691) (lf 1728691))) (node (node (lf 1261038683667218440) (lf 1134999474403246120) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8120639529) (lf 1035922483569852456) (lf 8120639529) (lf 8120639529)) (node (lf 14967070931) (lf 1112496870435356698) (lf 14967070931) (lf 14967070931)) (node (lf 141304224719037) (lf 9445615768031868780592) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10671579279) (lf 1135032459752079460) (lf 10671579279) (lf 10671579279)) (node (lf 9298023808194401632412) (lf 9298276000423524368428) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 17248821471) (lf 990906279244038224) (lf 17248821471) (lf 17248821471)) (lf 3162371))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 163831125213218) (lf 117660227125306) (lf 163831125213218) (lf 163831125213218)) (node (lf 1695949) (lf 9298239987019668127816) (lf 1695949) (lf 1695949)) (node (lf 925805) (lf 7674512145478718750734) (lf 925805) (lf 925805))) (node (node (lf 7600842271574514024582) (lf 10470121500) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 417827) (lf 8412471988117571960860) (lf 417827) (lf 417827)) (node (lf 14832803989) (lf 693632411363393550) (lf 14832803989) (lf 14832803989)) (node (lf 16712114357) (lf 9445615752638705991700) (lf 16712114357) (lf 16712114357))) (node (node (lf 32437673631771) (lf 1008905281906409524) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124558541550665754) (lf 8855337967672552390696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492372788973043740) (lf 846773494955343920) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 115457138711704186634616894) (lf 8117504244514963456060) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15100797081) (lf 102265050841116) (lf 15100797081) (lf 15100797081)) (node (lf 12819325103) (lf 1035953270298542126) (lf 12819325103) (lf 12819325103)) (node (lf 6778806341) (lf 1062971569863491678) (lf 6778806341) (lf 6778806341)) (lf 3195149))) (node (node (node (lf 73735) (lf 3178845) (lf 73735) (lf 73735)) (node (lf 15906349229) (lf 15436677192) (lf 15906349229) (lf 15906349229)) (node (lf 14832771277) (lf 1117019166726881380) (lf 14832771277) (lf 14832771277)) (node (lf 8657969233) (lf 8191147080333092323342) (lf 8657969233) (lf 8657969233))) (node (node (lf 46730922074117) (lf 16644137080) (lf 46730922074117) (lf 46730922074117)) (node (lf 134702859460757) (lf 8855247889082935050268) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150809) (lf 1062947927880466446) (lf 14430150809) (lf 14430150809)) (node (lf 17249018101) (lf 8707655920994969059354) (lf 17249018101) (lf 17249018101))) (node (node (lf 8043618172539877081226) (lf 963875882702389312) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860085) (lf 7084333445201925619756) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 1153018270221000752) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023743073) (lf 9445723865418042146884) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 12148088995) (lf 123155906297886) (lf 12148088995) (lf 12148088995)) (node (lf 17248559295) (lf 1035937877538177076) (lf 17248559295) (lf 17248559295)) (node (lf 8121098341) (lf 5682263782215928414216) (lf 8121098341) (lf 8121098341)) (lf 3522841))) (node (node (node (lf 79791760605869319544422404) (lf 3178861) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 855780697969049742) (lf 131956428636256) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 132506252353743) (lf 135803645329459) (lf 132506252353743) (lf 132506252353743)) (node (lf 1007667) (lf 8707800029585975410702) (lf 1007667) (lf 1007667))) (node (node (lf 7822230220957885309060) (lf 1080949681804935196) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466519) (lf 9150611967044938924060) (lf 1466519) (lf 1466519)) (node (lf 1008923978503880856) (lf 990890334245060628) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16846119099) (lf 9445669799132769419290) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386186389) (lf 126458065412180) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557187765) (lf 8855301941074556616748) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843297) (lf 1153024867290284083) (lf 1843297) (lf 1843297)) (lf 141304359002305)) (node (node (lf 1026919682362589316) (lf 136350717116456) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 1459212463588810756) (lf 1080990366889279546) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 62129722662957) (lf 9445426594857286320136) (lf 62129722662957) (lf 62129722662957)) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 11342766217) (lf 131953073193006) (lf 11342766217) (lf 11342766217)) (node (lf 5436416009) (lf 1035951073020084296) (lf 5436416009) (lf 5436416009)) (node (lf 9298240007368016167116) (lf 8191291192222633558024) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 132503030833321) (lf 8855211858086892765208) (lf 132503030833321) (lf 132503030833321)) (node (lf 1744981) (lf 1112503466297262088) (lf 1744981) (lf 1744981)) (node (lf 8121131109) (lf 8707655917696434176020) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893321) (lf 1116987274916986924) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 9371729708147047514152) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 990876586591281178) (lf 16846119067) (lf 16846119067)) (node (lf 139104664527069) (lf 9445669811227397324848) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12819095695) (lf 1117024658312331376) (lf 12819095695) (lf 12819095695)) (node (lf 4362592315) (lf 1035926882019082286) (lf 4362592315) (lf 4362592315)) (node (lf 141302345474257) (lf 999913478498795600) (lf 141302345474257) (lf 141302345474257)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 3260747) (lf 4630585349) (lf 4630585349)) (node (lf 401453) (lf 131953878499386) (lf 401453) (lf 401453)) (node (lf 1679499) (lf 9298185957018279116896) (lf 1679499) (lf 1679499)) (node (lf 1056881) (lf 9445399576558056931342) (lf 1056881) (lf 1056881))) (node (node (lf 10134659219) (lf 11678081070) (lf 10134659219) (lf 10134659219)) (node (lf 1466531) (lf 6420241642551826022428) (lf 1466531) (lf 1466531)) (node (lf 134705007206597) (lf 806241099852414990) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547861) (lf 9445669795834234535956) (lf 16443547861) (lf 16443547861))) (node (node (lf 10404224882845128286226) (lf 1135006071473012788) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 855787295844221082) (lf 1035951070872600616) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103322218701) (lf 936845484885434416) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153061709118619838) (lf 8191345264005464424508) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 15101075613) (lf 117658213859356) (lf 15101075613) (lf 15101075613)) (node (lf 17114325167) (lf 1117019163103002670) (lf 17114325167) (lf 17114325167)) (node (lf 15906676963) (lf 1153051258992459884) (lf 15906676963) (lf 15906676963)) (lf 3326221))) (node (node (node (lf 188423) (lf 3342685) (lf 188423) (lf 188423)) (node (lf 3288719375) (lf 139651399532616) (lf 3288719375) (lf 3288719375)) (node (lf 15906611405) (lf 1135039062928752752) (lf 15906611405) (lf 15906611405)) (node (lf 141303419347153) (lf 7674692289463813898254) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 83418980840616371454885892) (lf 864774700667502616) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 466967) (lf 1035937875927564316) (lf 466967) (lf 466967)) (node (lf 14430052505) (lf 792714901700608020) (lf 14430052505) (lf 14430052505)) (node (lf 8523849851) (lf 8117414153830718210074) (lf 8523849851) (lf 8523849851))) (node (node (lf 51129237069845) (lf 1080969473014235200) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738221977645) (lf 6862999537914772619308) (lf 35738221977645) (lf 35738221977645)) (node (lf 52232909938719) (lf 936852088599216188) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889590881) (lf 8191345275000580702288) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 12148121769) (lf 138549069316126) (lf 12148121769) (lf 12148121769)) (node (lf 141300197728433) (lf 1080990366486626356) (lf 141300197728433) (lf 141300197728433)) (node (lf 8120999977) (lf 7674512142180183867400) (lf 8120999977) (lf 8120999977)) (lf 3277083))) (node (node (node (lf 110512261111943) (lf 3342701) (lf 110512261111943) (lf 110512261111943)) (node (lf 35737416622125) (lf 15436906596) (lf 35737416622125) (lf 35737416622125)) (node (lf 8855446076609906966728) (lf 1112467182413004808) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2007267) (lf 9445723835731228196878) (lf 2007267) (lf 2007267))) (node (node (lf 5838725143) (lf 756691608145297438) (lf 5838725143) (lf 5838725143)) (node (lf 1368215) (lf 9298239962830412316700) (lf 1368215) (lf 1368215)) (node (lf 1794139) (lf 1062947928283119636) (lf 1794139) (lf 1794139)) (node (lf 70926889492541) (lf 9445732849527552720922) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14832345237) (lf 1144030862913814612) (lf 14832345237) (lf 14832345237)) (node (lf 139100906021021) (lf 8265042159511796252716) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010313297) (lf 936856486645727300) (lf 70925010313297) (lf 70925010313297)) (lf 141304224751857)) (node (node (lf 3154452519) (lf 98967589650476) (lf 3154452519) (lf 3154452519)) (node (lf 125908377215173) (lf 8855337980866691924032) (lf 125908377215173) (lf 125908377215173)) (node (lf 1639378441600868396) (lf 8117360100739585015816) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3391797)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 12416524425) (lf 105565196386356) (lf 12416524425) (lf 12416524425)) (node (lf 4899512329) (lf 9371954905720602493000) (lf 4899512329) (lf 4899512329)) (node (lf 9298226494919463764140) (lf 8707854069482969071624) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 148437157003279) (lf 3416479) (lf 148437157003279) (lf 148437157003279)) (node (lf 8855301943827497320616) (lf 1080990364607578136) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832804051) (lf 999897532694511624) (lf 14832804051) (lf 14832804051)) (node (lf 8389566549) (lf 8117414150532183326740) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253525) (lf 1008901983371526190) (lf 1253525) (lf 1253525)) (node (lf 16711688377) (lf 7379562412976084877352) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605853) (lf 999897533902471194) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131228) (lf 8707863098672456384560) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 105014032031887) (lf 1144050654123114616) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341791) (lf 8412580084404233699374) (lf 4228341791) (lf 4228341791)) (node (lf 1843409) (lf 1153035862406725683) (lf 1843409) (lf 1843409)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 3211601) (lf 10000343173) (lf 10000343173)) (node (lf 892973) (lf 109964048269376) (lf 892973) (lf 892973)) (node (lf 1695883) (lf 1144040764222718048) (lf 1695883) (lf 1695883)) (node (lf 8657969201) (lf 7674539167076483022862) (lf 8657969201) (lf 8657969201))) (node (node (lf 14161207443) (lf 12886040640) (lf 14161207443) (lf 14161207443)) (node (lf 11363464596172608782356) (lf 8264916049926136627228) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 9003002017000365523092) (lf 882803942785318926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040503) (lf 8707863083279293595668) (lf 1040503) (lf 1040503))) (node (node (lf 10404369013426501148690) (lf 954870335869190202) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1126004372998078618) (lf 1035953269895888936) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8265136760400524181660) (lf 990890336124108848) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2105473) (lf 9445732868219250393148) (lf 2105473) (lf 2105473))) (node (node (lf 1008911880251736216) (lf 136349911810076) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 11806208975238779568176) (lf 1035930180956667956) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 6493893499862860808200) (lf 15906676933) (lf 15906676933)) (lf 3293455))) (node (node (node (lf 10134610055) (lf 3318163) (lf 10134610055) (lf 10134610055)) (node (lf 3154436111) (lf 138552693194836) (lf 3154436111) (lf 3154436111)) (node (lf 122059751022734) (lf 9372081028500401651824) (lf 122059751022734) (lf 122059751022734)) (node (lf 140753663525072) (lf 9445579720543152078862) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 99516071190661) (lf 1080947482781679640) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123072213014) (lf 8265105201110486532124) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711852233) (lf 846775146168942612) (lf 16711852233) (lf 16711852233)) (node (lf 17114833147) (lf 7674728324857902694426) (lf 17114833147) (lf 17114833147))) (node (node (lf 4093878293) (lf 963880280748900424) (lf 4093878293) (lf 4093878293)) (node (lf 68723839311917) (lf 8855247897879028072492) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025097375) (lf 1112510066856788028) (lf 123710025097375) (lf 123710025097375)) (node (lf 70926889394241) (lf 9445732879214366670928) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 15369412777) (lf 102265856147496) (lf 15369412777) (lf 15369412777)) (node (lf 17248559289) (lf 8855301948771138011194) (lf 17248559289) (lf 17248559289)) (node (lf 7583899689) (lf 9445399573259522048008) (lf 7583899689) (lf 7583899689)) (lf 3408159))) (node (node (node (lf 900803497552822404) (lf 3260783) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 62126769446959) (lf 139653278580836) (lf 62126769446959) (lf 62126769446959)) (node (lf 1080987069898670280) (lf 1112470480947937288) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2023651) (lf 6936669407425293664276) (lf 2023651) (lf 2023651))) (node (node (lf 14429642899) (lf 1116979578335592478) (lf 14429642899) (lf 14429642899)) (node (lf 4362543157) (lf 9372080982320913285148) (lf 4362543157) (lf 4362543157)) (node (lf 8255168603) (lf 1153019920830693396) (lf 8255168603) (lf 8255168603)) (node (lf 114852675792889672658419772) (lf 8117414165925346115632) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1302559) (lf 1144031962425442390) (lf 1302559) (lf 1302559)) (node (lf 139101174472877) (lf 9298167914032467279916) (lf 139101174472877) (lf 139101174472877)) (node (lf 123710025212113) (lf 999906881429028932) (lf 123710025212113) (lf 123710025212113)) (lf 141304224686273)) (node (node (lf 15503532199) (lf 116559775957036) (lf 15503532199) (lf 15503532199)) (node (lf 8412670170696942895236) (lf 9371954901322555981888) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104396091627) (lf 7231970428395444469768) (lf 139104396091627) (lf 139104396091627)) (lf 3359031))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 286725) (lf 286725)) (node (lf 15503515783) (lf 136350985551916) (lf 15503515783) (lf 15503515783)) (node (lf 179226167279622) (lf 9150666030031676768320) (lf 179226167279622) (lf 179226167279622)) (node (lf 132507057823949) (lf 9445579717244617195528) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1171595) (lf 3424627) (lf 1171595) (lf 1171595)) (node (lf 11216124826914795126824) (lf 136355548954736) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6107619411) (lf 846751500763291656) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 8707556838504631844884) (lf 2056371) (lf 2056371))) (node (node (lf 1261021641035644936) (lf 864783496760524840) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362543129) (lf 6862963506918730334248) (lf 4362543129) (lf 4362543129)) (node (lf 14832853203) (lf 846775146571595802) (lf 14832853203) (lf 14832853203)) (node (lf 139105067180221) (lf 8117450194722365145136) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10551960982613777399830) (lf 1135030260728823904) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7084401006900703232156) (lf 9150666019036560490540) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1843423) (lf 1112518863486812228) (lf 1843423) (lf 1843423)) (lf 9482770506746634698944))) (node (node (node (lf 1597579) (lf 3162439) (lf 1597579) (lf 1597579)) (node (lf 3959791651) (lf 138550545711156) (lf 3959791651) (lf 3959791651)) (node (lf 14027399305) (lf 1117019164847833160) (lf 14027399305) (lf 14027399305)) (node (lf 201219084517422) (lf 6493920524759159963662) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 927828394254614662) (lf 3441023) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1466419) (lf 8855148809891132719132) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 1153057303420731400) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980582645) (lf 8117450179329202356244) (lf 16980582645) (lf 16980582645))) (node (node (lf 1515673) (lf 864790093830291508) (lf 1515673) (lf 1515673)) (node (lf 4094124059) (lf 8265042157312772997160) (lf 4094124059) (lf 4094124059)) (node (lf 12839492374438441861204) (lf 1153057304628690970) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872510601273245884) (lf 8191237177614407335996) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12953313437) (lf 92369446043676) (lf 12953313437) (lf 12953313437)) (node (lf 12953575599) (lf 8412724199592309817390) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 1153042459476590643) (lf 15504007331) (lf 15504007331)) (lf 3227913))) (node (node (node (lf 1613957) (lf 3490133) (lf 1613957) (lf 1613957)) (node (lf 12685025453) (lf 139650862661696) (lf 12685025453) (lf 12685025453)) (node (lf 1925259) (lf 9372063005305799114848) (lf 1925259) (lf 1925259)) (node (lf 70926084186193) (lf 7231916388498450808846) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 46731190509587) (lf 1884299) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916265447573) (lf 6862999529118679597084) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553951382) (lf 990890333842407438) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023639) (lf 7674638252865355120666) (lf 2023639) (lf 2023639))) (node (node (lf 8043492070650799079562) (lf 1144016569262653498) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723839311931) (lf 1144040760464621608) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 1062947930162167856) (lf 1826911) (lf 1826911)) (node (lf 70927023808625) (lf 9445669822222513602628) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 1368227) (lf 102265185058846) (lf 1368227) (lf 1368227)) (node (lf 12953575613) (lf 8855301945472603127860) (lf 12953575613) (lf 12953575613)) (node (lf 135255434215590) (lf 8190993954647226564616) (lf 135255434215590) (lf 135255434215590)) (lf 3375385))) (node (node (node (lf 9740061028098481635332) (lf 3539297) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 104465417232550) (lf 139652339056726) (lf 104465417232550) (lf 104465417232550)) (node (lf 184725470445649) (lf 135800021213210) (lf 184725470445649) (lf 184725470445649)) (node (lf 1007733) (lf 9445615749340171108366) (lf 1007733) (lf 1007733))) (node (node (lf 7822230220957885309074) (lf 900805696709787676) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2023609) (lf 9371954881531346681884) (lf 2023609) (lf 2023609)) (node (lf 16711950489) (lf 936847138716516372) (lf 16711950489) (lf 16711950489)) (node (lf 17114816731) (lf 8117504225823265783834) (lf 17114816731) (lf 17114816731))) (node (node (lf 10537361557) (lf 1144024265844047944) (lf 10537361557) (lf 10537361557)) (node (lf 68723570745373) (lf 9297996777246626889772) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371954918371161129118) (lf 1062952878165819452) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 116061638510497148122693696) (lf 9445795937305731367006) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 810742502202294404) (lf 125355600674856) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 1859779) (lf 1035944475010695226) (lf 1859779) (lf 1859779)) (node (lf 16846266603) (lf 8117261021547782684680) (lf 16846266603) (lf 16846266603)) (lf 3309867)))) (node (node (node (node (lf 1161947396767268868) (lf 3350935) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 3288670217) (lf 109962840309806) (lf 3288670217) (lf 3288670217)) (node (lf 598085) (lf 9372062987713613070400) (lf 598085) (lf 598085)) (node (lf 139104127590573) (lf 8707745983091911983112) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 17985536004) (lf 3424633) (lf 17985536004) (lf 17985536004)) (node (lf 106114751783081) (lf 139654620758136) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134419) (lf 1112496869227397128) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 7674638249566820237332) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1261038683667202056) (lf 1144006673658003496) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 8120639513) (lf 8264925063722461151272) (lf 8120639513) (lf 8120639513)) (node (lf 16846151899) (lf 936833390257528858) (lf 16846151899) (lf 16846151899)) (node (lf 141304224653533) (lf 8117504237917893689392) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12819095707) (lf 1144039659006836836) (lf 12819095707) (lf 12819095707)) (node (lf 9298010295745849426076) (lf 9372062976718496792620) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15101305041) (lf 990906275217506384) (lf 15101305041) (lf 15101305041)) (lf 3195139))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 163831125229602) (lf 123157785346106) (lf 163831125229602) (lf 163831125229602)) (node (lf 1679555) (lf 9372026963314640552008) (lf 1679555) (lf 1679555)) (node (lf 8657969261) (lf 8117234003248553295886) (lf 8657969261) (lf 8657969261))) (node (node (lf 1204243) (lf 10604339230) (lf 1204243) (lf 1204243)) (node (lf 417811) (lf 1035920283741257756) (lf 417811) (lf 417811)) (node (lf 16443416773) (lf 806229005224329230) (lf 16443416773) (lf 16443416773)) (node (lf 16980549861) (lf 8117504222524730900500) (lf 16980549861) (lf 16980549861))) (node (node (lf 50029859676187) (lf 1026919680415924276) (lf 50029859676187) (lf 50029859676187)) (node (lf 105016045559963) (lf 9150485872852442087464) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492374438441811996) (lf 1112492473865175088) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304358985951) (lf 8191291220809935880252) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 15101075615) (lf 105563585773596) (lf 15101075615) (lf 15101075615)) (node (lf 12819325087) (lf 9298185929530488422446) (lf 12819325087) (lf 12819325087)) (node (lf 7315693637) (lf 1112518865231642718) (lf 7315693637) (lf 7315693637)) (lf 3244301))) (node (node (node (lf 1543626759) (lf 3195229) (lf 1543626759) (lf 1543626759)) (node (lf 129754989985965) (lf 131954818023496) (lf 129754989985965) (lf 129754989985965)) (node (lf 15906513101) (lf 9150666049822886068324) (lf 15906513101) (lf 15906513101)) (node (lf 8657969201) (lf 8707655914397899292686) (lf 8657969201) (lf 8657969201))) (node (node (lf 46732801155093) (lf 16912572540) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443154581) (lf 7084387479601361141788) (lf 16443154581) (lf 16443154581)) (node (lf 15101255881) (lf 1112518859862933518) (lf 15101255881) (lf 15101255881)) (node (lf 16712114361) (lf 9445525683944693301274) (lf 16712114361) (lf 16712114361))) (node (node (lf 1286173) (lf 1008911878976176192) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 1035923583349932076) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690001951) (lf 1153057306105086000) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023743041) (lf 8707863109667572662340) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 15369314467) (lf 125354929586206) (lf 15369314467) (lf 15369314467)) (node (lf 106115557171377) (lf 8855337974269622157364) (lf 106115557171377) (lf 106115557171377)) (node (lf 7584129097) (lf 6493920521460625080328) (lf 7584129097) (lf 7584129097)) (lf 3162395))) (node (node (node (lf 9740205152083657170950) (lf 3195245) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 104465350049934) (lf 136354475212896) (lf 104465350049934) (lf 104465350049934)) (node (lf 123709085556937) (lf 140754065293363) (lf 123709085556937) (lf 123709085556937)) (node (lf 111830139851395718072385586) (lf 9445669792535699652622) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677910035) (lf 1116978478823964700) (lf 1677910035) (lf 1677910035)) (node (lf 1564839) (lf 1080990364876013596) (lf 1564839) (lf 1564839)) (node (lf 1117015867253227672) (lf 1112510064172433428) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9372081034554964132026) (lf 8191345245313766752282) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121506572230805) (lf 1080980468130512980) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472891) (lf 9150449846254446313516) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690051153) (lf 1153024870713393212) (lf 53332690051153) (lf 53332690051153)) (lf 141304358969585)) (node (node (lf 1026919682631024772) (lf 138549740404776) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 1459221259681832964) (lf 1135033562417823802) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 68726792429613) (lf 6936768480020026228744) (lf 68726792429613) (lf 68726792429613)) (lf 3244337)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 97318121824393) (lf 136351119769646) (lf 97318121824393) (lf 97318121824393)) (node (lf 598025) (lf 8855446071655795523656) (lf 598025) (lf 598025)) (node (lf 9298240007368016167084) (lf 8707800026287440527368) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1215997190170861574) (lf 3219847) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 132504104607917) (lf 8855220865286147522584) (lf 132504104607917) (lf 132504104607917)) (node (lf 51132995510293) (lf 990866690986631176) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131093) (lf 9445525680646158417940) (lf 8121131093) (lf 8121131093))) (node (node (lf 1253527) (lf 1135001673426501676) (lf 1253527) (lf 1253527)) (node (lf 16711622837) (lf 7379508369780556333096) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 990890334647713818) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527037) (lf 8191345257408394657840) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14966579343) (lf 1135039056821846128) (lf 14966579343) (lf 14966579343)) (node (lf 4362592303) (lf 9297969756748374245422) (lf 4362592303) (lf 4362592303)) (node (lf 15101305041) (lf 1112511167710609488) (lf 15101305041) (lf 15101305041)) (lf 3326211))) (node (node (node (lf 172037) (lf 3293515) (lf 172037) (lf 172037)) (node (lf 7315267629) (lf 136351925076026) (lf 7315267629) (lf 7315267629)) (node (lf 1695939) (lf 1080990369439416416) (lf 1695939) (lf 1695939)) (node (lf 925777) (lf 6493947546356924235790) (lf 925777) (lf 925777))) (node (node (lf 10403094675) (lf 12080734260) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 6641602571436743295004) (lf 1466515) (lf 1466515)) (node (lf 121510330671253) (lf 846754799298174990) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547829) (lf 8191345242015231868948) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404368998033204142098) (lf 1144013270727770164) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004373065261234) (lf 8855446054063609479208) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218653) (lf 936847140595564592) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445881521099733975230) (lf 8707854098070271393852) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15101075609) (lf 123155772080156) (lf 15101075609) (lf 15101075609)) (node (lf 17114325151) (lf 1135033561612517422) (lf 17114325151) (lf 17114325151)) (node (lf 15369789637) (lf 1153057310131617900) (lf 15369789637) (lf 15369789637)) (lf 3162383))) (node (node (node (lf 9597689991) (lf 3162463) (lf 9597689991) (lf 9597689991)) (node (lf 401455) (lf 123159530176596) (lf 401455) (lf 401455)) (node (lf 14966989007) (lf 1144046262183510128) (lf 14966989007) (lf 14966989007)) (node (lf 141303419347121) (lf 8117414147233648443406) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 83418980840616371656237060) (lf 963853892469833752) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 516147) (lf 8855337961075482624028) (lf 516147) (lf 516147)) (node (lf 15101239497) (lf 806241100255068180) (lf 15101239497) (lf 15101239497)) (node (lf 8389615675) (lf 8191201130125690634266) (lf 8389615675) (lf 8389615675))) (node (node (lf 4093878299) (lf 1116998270033264704) (lf 4093878299) (lf 4093878299)) (node (lf 35738221977629) (lf 7084360466799689891884) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364451359) (lf 1112503469786923068) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889590849) (lf 8707854109065387671632) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 11611218053) (lf 139648580960286) (lf 11611218053) (lf 11611218053)) (node (lf 17248559293) (lf 9150666023434607001652) (lf 17248559293) (lf 17248559293)) (node (lf 6778593321) (lf 8117233999950018412552) (lf 6778593321) (lf 6778593321)) (lf 3293467))) (node (node (node (lf 92919001325701) (lf 3162479) (lf 92919001325701) (lf 92919001325701)) (node (lf 62125695688749) (lf 131956697071716) (lf 62125695688749) (lf 62125695688749)) (node (lf 1008921229322191048) (lf 666607515064238088) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007251) (lf 8707863079980758712334) (lf 2007251) (lf 2007251))) (node (node (lf 10268893331) (lf 810734803673841694) (lf 10268893331) (lf 10268893331)) (node (lf 2023591) (lf 9372026939125384740892) (lf 2023591) (lf 2023591)) (node (lf 6376104027) (lf 1062930883906732052) (lf 6376104027) (lf 6376104027)) (node (lf 70926889361469) (lf 9445795899922336022554) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14832607389) (lf 1008923973604081750) (lf 14832607389) (lf 14832607389)) (node (lf 106115557138605) (lf 1035937877001306156) (lf 106115557138605) (lf 106115557138605)) (node (lf 1585337444088922204) (lf 1112503470323793988) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 141304224751841)) (node (node (lf 11342766243) (lf 102266124582956) (lf 11342766243) (lf 11342766243)) (node (lf 8412670172896167502018) (lf 8855446067257749012544) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1639378441399468076) (lf 8191147077034557440008) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3424565)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 101716705222793) (lf 109963242962996) (lf 101716705222793) (lf 101716705222793)) (node (lf 5436416009) (lf 1035953272043372616) (lf 5436416009) (lf 5436416009)) (node (lf 9298240007367613317292) (lf 9445723832432693313544) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1215997190170861574) (lf 3441021) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1080961229026328744) (lf 9298239960631389061144) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14295916741) (lf 1112511162878771208) (lf 14295916741) (lf 14295916741)) (node (lf 8389566517) (lf 8191201126827155750932) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715094446217) (lf 126455515275310) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416524441) (lf 8265006128515753967656) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057749) (lf 1112511164086730778) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131196) (lf 9445732861622180626480) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 122606218076303) (lf 1144052853146370172) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341883) (lf 1035933479088947246) (lf 8523341883) (lf 8523341883)) (node (lf 2105569) (lf 1153035865829670992) (lf 2105569) (lf 2105569)) (lf 3547567))) (node (node (node (lf 1122437) (lf 3244369) (lf 1122437) (lf 1122437)) (node (lf 4094042157) (lf 123158187999296) (lf 4094042157) (lf 4094042157)) (node (lf 1794243) (lf 9150666047623862812768) (lf 1794243) (lf 1794243)) (node (lf 7583965233) (lf 8117261024846317568014) (lf 7583965233) (lf 7583965233))) (node (node (lf 14161240211) (lf 13422911560) (lf 14161240211) (lf 14161240211)) (node (lf 11363716799950966136882) (lf 8855211860285916020764) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1761367) (lf 936826793187762190) (lf 1761367) (lf 1761367)) (node (lf 974935) (lf 9445732846229017837588) (lf 974935) (lf 974935))) (node (node (lf 102815008792731) (lf 963872584167505978) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548349) (lf 8855464068462118993960) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344028) (lf 1112510066051481648) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023841401) (lf 9445795918614033694780) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 123158188507292) (lf 138548935098396) (lf 123158188507292) (lf 123158188507292)) (node (lf 96718788228421268288241712) (lf 8855274923874838855732) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547845) (lf 6936615357632695353352) (lf 16443547845) (lf 16443547845)) (lf 3326223))) (node (node (node (lf 11208351879) (lf 3342687) (lf 11208351879) (lf 11208351879)) (node (lf 385039) (lf 123159664394326) (lf 385039) (lf 385039)) (node (lf 1712209) (lf 9372081032898448162936) (lf 1712209) (lf 1712209)) (node (lf 140753663525040) (lf 7674728318260832927758) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 117110136316053) (lf 1134990678310223896) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515699) (lf 8855401011470265925660) (lf 1515699) (lf 1515699)) (node (lf 14295834777) (lf 1112492471986126868) (lf 14295834777) (lf 14295834777)) (node (lf 16980599019) (lf 8117450182627737239578) (lf 16980599019) (lf 16980599019))) (node (node (lf 6241361941) (lf 1008916277022687304) (lf 6241361941) (lf 6241361941)) (node (lf 68723839311901) (lf 9297969755648862617644) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699579551) (lf 999902477677985843) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926621089889) (lf 9445795929609149972560) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 15369314437) (lf 105564391079976) (lf 15369314437) (lf 15369314437)) (node (lf 17248559281) (lf 9298023806540972556346) (lf 17248559281) (lf 17248559281)) (node (lf 8120770601) (lf 6493947543058389352456) (lf 8120770601) (lf 8120770601)) (lf 3440927))) (node (node (node (lf 900812293645844612) (lf 3285391) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737416605737) (lf 16108011632) (lf 35737416605737) (lf 35737416605737)) (node (lf 1080987069898653896) (lf 806229004821676040) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2023635) (lf 7231817312605183361044) (lf 2023635) (lf 2023635))) (node (node (lf 10671546503) (lf 1134993976845107230) (lf 10671546503) (lf 10671546503)) (node (lf 3825639465) (lf 7822176178857304195102) (lf 3825639465) (lf 3825639465)) (node (lf 6376087579) (lf 792718200235491354) (lf 6376087579) (lf 6376087579)) (node (lf 114852675792889672658288700) (lf 8191201142220318539824) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 17044242358287) (lf 1026943869671735392) (lf 17044242358287) (lf 17044242358287)) (node (lf 139101174472861) (lf 9371954890327439704108) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345490653) (lf 1112511166905303108) (lf 141302345490653) (lf 141302345490653)) (lf 141303956250849)) (node (node (lf 11745419427) (lf 117659287601196) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172895966150788) (lf 9298185939426093072448) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127639781) (lf 7674692286165279014920) (lf 139104127639781) (lf 139104127639781)) (lf 3424567))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 138550008840236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 21878194182) (lf 9298239982621621616704) (lf 21878194182) (lf 21878194182)) (node (lf 132507057823917) (lf 7674728314962298044424) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1269899) (lf 3506547) (lf 1269899) (lf 1269899)) (node (lf 11216124835161333678124) (lf 138554572243056) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430150867) (lf 846775145363636232) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 9445426601454356086804) (lf 1859795) (lf 1859795))) (node (node (lf 1261038683667218452) (lf 954855489308098600) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8120705081) (lf 7084324435803647606824) (lf 8120705081) (lf 8120705081)) (node (lf 16846135515) (lf 1112492472388780058) (lf 16846135515) (lf 16846135515)) (node (lf 139105067049149) (lf 8191237171017337569328) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10551960982613777367054) (lf 1144037459983581280) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9298023808194401697964) (lf 9298239971626505338924) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 141302345490641) (lf 1153029268759904324) (lf 141302345490641) (lf 141302345490641)) (lf 9482770504547611443392))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 163830319906850) (lf 105565599039546) (lf 163830319906850) (lf 163830319906850)) (node (lf 114362699776136) (lf 1144040762612105288) (lf 114362699776136) (lf 114362699776136)) (node (lf 24562876462) (lf 6936642382528994508814) (lf 24562876462) (lf 24562876462))) (node (node (lf 927837190347636870) (lf 3211649) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 434227) (lf 9371657643955939688476) (lf 434227) (lf 434227)) (node (lf 14832804037) (lf 666610813599121422) (lf 14832804037) (lf 14832804037)) (node (lf 16712114405) (lf 8191237155624174780436) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416393353) (lf 900818890849321012) (lf 12416393353) (lf 12416393353)) (node (lf 4228341787) (lf 8412616109902717845544) (lf 4228341787) (lf 4228341787)) (node (lf 12839366271999406669852) (lf 846773490995847216) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2089087) (lf 8707746011679214305340) (lf 2089087) (lf 2089087))) (node (node (lf 15100797085) (lf 94568469331996) (lf 15100797085) (lf 15100797085)) (node (lf 12953575583) (lf 1035951071275253806) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 1153042462899437660) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326217))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 15906250925) (lf 117661166649416) (lf 15906250925) (lf 15906250925)) (node (lf 8634058124478226382986) (lf 9372081019704308629600) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 70926084186161) (lf 7674638246268285353998) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 29139004497941) (lf 1884355) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622741) (lf 7084360458003596869660) (lf 12416622741) (lf 12416622741)) (node (lf 14430150857) (lf 999877188910473230) (lf 14430150857) (lf 14430150857)) (node (lf 2039929) (lf 8117360110635189665818) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539944263818) (lf 900825487919087680) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 33539064504365) (lf 9150666016837537234984) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701915) (lf 1153018270220443696) (lf 69825498701915) (lf 69825498701915)) (node (lf 70927023808609) (lf 8191345268403510935620) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1859747) (lf 109961766567966) (lf 1859747) (lf 1859747)) (node (lf 12953575601) (lf 9298023803242437673012) (lf 12953575601) (lf 12953575601)) (node (lf 16510673062) (lf 8707502788712033533960) (lf 16510673062) (lf 16510673062)) (lf 3408153))) (node (node (node (lf 9740205143286557491204) (lf 3228009) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 96768768655502) (lf 125359358771296) (lf 96768768655502) (lf 96768768655502)) (node (lf 1513271053890756680) (lf 135801497608240) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 958515) (lf 8117504219226196017166) (lf 958515) (lf 958515))) (node (node (lf 7822230218758660702340) (lf 900827138327379996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564851) (lf 1035953269090582556) (lf 1564851) (lf 1564851)) (node (lf 16711753881) (lf 1112503467102568468) (lf 16711753881) (lf 16711753881)) (node (lf 17114816699) (lf 8191291202118238208026) (lf 17114816699) (lf 17114816699))) (node (node (lf 12684861595) (lf 963886877818667092) (lf 12684861595) (lf 12684861595)) (node (lf 95507501207548606221221916) (lf 8265006130714777223212) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918370892693662) (lf 1062952874139287612) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304359002361)) (node (node (lf 1026919682631073954) (lf 15436415016) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 1613893) (lf 9150539925943575281722) (lf 1613893) (lf 1613893)) (node (lf 137454793089250) (lf 8191047997842755108872) (lf 137454793089250) (lf 137454793089250)) (lf 3326251)))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 3825541129) (lf 123156980039726) (lf 3825541129) (lf 3825541129)) (node (lf 4899512329) (lf 9372081002112122585152) (lf 4899512329) (lf 4899512329)) (node (lf 130307497500845) (lf 9445615746041636225032) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 17985536028) (lf 3449251) (lf 17985536028) (lf 17985536028)) (node (lf 132503030849705) (lf 7379400274593406222360) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698569875) (lf 936823494652878856) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 8117360107336654782484) (lf 2007157) (lf 2007157))) (node (node (lf 10268893333) (lf 864785695783780396) (lf 10268893333) (lf 10268893333)) (node (lf 12953526453) (lf 1035923583081496616) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 936847139119169562) (lf 14967070875) (lf 14967070875)) (node (lf 141304224653501) (lf 8191291214212866113584) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14966579355) (lf 138553901277308) (lf 14966579355) (lf 14966579355)) (node (lf 9298023808193998979228) (lf 9372080991117006307372) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17248821469) (lf 1112510068198965328) (lf 17248821469) (lf 17248821469)) (lf 3227907))) (node (node (node (lf 73733) (lf 3162443) (lf 73733) (lf 73733)) (node (lf 1417261) (lf 125356808634426) (lf 1417261) (lf 1417261)) (node (lf 1794253) (lf 1080990368634110036) (lf 1794253) (lf 1794253)) (node (lf 7584194641) (lf 8191020979543525720078) (lf 7584194641) (lf 7584194641))) (node (node (lf 1812111379) (lf 11275427880) (lf 1812111379) (lf 1812111379)) (node (lf 1482931) (lf 8855193845887406506012) (lf 1482931) (lf 1482931)) (node (lf 14295802005) (lf 1112473779885522958) (lf 14295802005) (lf 14295802005)) (node (lf 16980549845) (lf 8191291198819703324692) (lf 16980549845) (lf 16980549845))) (node (node (lf 50031738724379) (lf 126455917928500) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001528627387) (lf 9371846801737359360040) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103322218715) (lf 882803945067020336) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304358756543) (lf 8707800054874742849596) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12953297049) (lf 109961632350236) (lf 12953297049) (lf 12953297049)) (node (lf 17114325179) (lf 9371972905825460846638) (lf 17114325179) (lf 17114325179)) (node (lf 7852564549) (lf 1153043562411065438) (lf 7852564549) (lf 7852564549)) (lf 3260685))) (node (node (node (lf 2617368583) (lf 3277149) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 136352864600136) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 9298276031209849946212) (lf 14832738501) (lf 14832738501)) (node (lf 7583965233) (lf 9445525677347623534606) (lf 7583965233) (lf 7583965233))) (node (node (lf 46732801187861) (lf 17046790270) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 9150422815860589019164) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711950551) (lf 1152999578522771470) (lf 16711950551) (lf 16711950551)) (node (lf 17249018041) (lf 7231970438291049119770) (lf 17249018041) (lf 17249018041))) (node (node (lf 1946378261) (lf 1026926277485690944) (lf 1946378261) (lf 1946378261)) (node (lf 68723570860077) (lf 9150368781461153497132) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701855) (lf 882808893070671932) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023611969) (lf 9445732872617296904260) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 12148121763) (lf 131951999451166) (lf 12148121763) (lf 12148121763)) (node (lf 12953559225) (lf 8855446060660679245876) (lf 12953559225) (lf 12953559225)) (node (lf 7584129065) (lf 6936642379230459625480) (lf 7584129065) (lf 7584129065)) (lf 3195163))) (node (node (node (lf 9740205152083657170948) (lf 3244397) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1450033) (lf 138553498501216) (lf 1450033) (lf 1450033)) (node (lf 132505178579145) (lf 639585917299965960) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023669) (lf 8191345238716696985614) (lf 2023669) (lf 2023669))) (node (node (lf 2080579607) (lf 1116999920441557020) (lf 2080579607) (lf 2080579607)) (node (lf 1564823) (lf 1117019161895043100) (lf 1564823) (lf 1564823)) (node (lf 1117015867253129368) (lf 999880487445356564) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2072701) (lf 8707854079378573721626) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730843) (lf 1117009265149542484) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021045) (lf 9298023798844391161900) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329693) (lf 1153024867290767420) (lf 70925010329693) (lf 70925010329693)) (lf 141304358904001)) (node (node (lf 1026919682631073924) (lf 139649252048936) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 11953940565910847266820) (lf 8265042170506912530496) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1639378441600868452) (lf 7231916385199915925512) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3309873)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 12416589993) (lf 139649654702126) (lf 12416589993) (lf 12416589993)) (node (lf 5436416069) (lf 9150593976835685220424) (lf 5436416069) (lf 5436416069)) (node (lf 8855504637150434525356) (lf 9445669789237164769288) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 148436083138566) (lf 3375485) (lf 148436083138566) (lf 148436083138566)) (node (lf 132504104607913) (lf 7379508360984463310872) (lf 132504104607913) (lf 132504104607913)) (node (lf 64327135043605) (lf 990890333439754248) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131061) (lf 7231970434992514236436) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268876937) (lf 1144008872681259052) (lf 10268876937) (lf 10268876937)) (node (lf 12953526441) (lf 1035926881616429096) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 1112510064575086618) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 8707854091473201627184) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14966841503) (lf 1144046256076603504) (lf 14966841503) (lf 14966841503)) (node (lf 4362592287) (lf 9297996778346138517550) (lf 4362592287) (lf 4362592287)) (node (lf 17248821469) (lf 1062963873282097232) (lf 17248821469) (lf 17248821469)) (lf 3350935))) (node (node (node (lf 565253) (lf 3342667) (lf 565253) (lf 565253)) (node (lf 499757) (lf 138550948364346) (lf 499757) (lf 499757)) (node (lf 1794255) (lf 1117019166458445920) (lf 1794255) (lf 1794255)) (node (lf 925745) (lf 6936669404126758780942) (lf 925745) (lf 925745))) (node (node (lf 14161191059) (lf 13087703092) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 6862963500321660567580) (lf 1482805) (lf 1482805)) (node (lf 134705007206549) (lf 846775145766289422) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443416757) (lf 8707854076080038838292) (lf 16443416757) (lf 16443416757))) (node (node (lf 10404369013426501156891) (lf 864793392365174842) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9224227824150620029082) (lf 9298167911833444024360) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 1112503468981616688) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153061708849987774) (lf 9445723861019995635772) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 105563720745112) (lf 125354795368476) (lf 105563720745112) (lf 105563720745112)) (node (lf 1581121) (lf 1144040760867274798) (lf 1581121) (lf 1581121)) (node (lf 134706081079493) (lf 5460875831733246869512) (lf 134706081079493) (lf 134706081079493)) (lf 3211535))) (node (node (node (lf 10134560903) (lf 3211615) (lf 10134560903) (lf 10134560903)) (node (lf 26941189316623) (lf 15436775508) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448463) (lf 9298276037806919712880) (lf 14027448463) (lf 14027448463)) (node (lf 132507057660081) (lf 8191201123528620867598) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99516071190675) (lf 1008889888743620632) (lf 99516071190675) (lf 99516071190675)) (node (lf 417815) (lf 9150485866255372320796) (lf 417815) (lf 417815)) (node (lf 16711950549) (lf 1112485874916261908) (lf 16711950549) (lf 16711950549)) (node (lf 8523833435) (lf 8707709964190497603610) (lf 8523833435) (lf 8523833435))) (node (node (lf 6241361947) (lf 1135012668542779456) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311925) (lf 8264952087519248678956) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364418591) (lf 990895278289027123) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889525345) (lf 9445723872015111913552) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 15369347241) (lf 94569274638376) (lf 15369347241) (lf 15369347241)) (node (lf 12953526449) (lf 9298239976024551850036) (lf 12953526449) (lf 12953526449)) (node (lf 8121098313) (lf 8191020976244990836744) (lf 8121098313) (lf 8121098313)) (lf 3326235))) (node (node (node (lf 110512261243017) (lf 3211631) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416622121) (lf 136354743648356) (lf 35737416622121) (lf 35737416622121)) (node (lf 1080978823360118984) (lf 806225706286743560) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2007219) (lf 9445732842930482954254) (lf 2007219) (lf 2007219))) (node (node (lf 10671562903) (lf 900806796221415454) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361316282518) (lf 9298275991627431346204) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6241869907) (lf 1112518860265586708) (lf 6241869907) (lf 6241869907)) (node (lf 68726792364093) (lf 7231970450385677025328) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719730837) (lf 126458199629910) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557138589) (lf 8855337969871575646252) (lf 106115557138589) (lf 106115557138589)) (node (lf 1585337444088922192) (lf 990899682174271556) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 141304224751809)) (node (node (lf 11745435815) (lf 105564659515436) (lf 11745435815) (lf 11745435815)) (node (lf 7822338331541218279556) (lf 9150593972437638709312) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13429788193594314358828) (lf 8707655911099364409352) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3506485)))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 828759099802173576) (lf 123157382692916) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027399365) (lf 8855464086054305038408) (lf 14027399365) (lf 14027399365)) (node (lf 24562876528) (lf 8707863076682223829000) (lf 24562876528) (lf 24562876528))) (node (node (lf 96217938911367) (lf 3539325) (lf 96217938911367) (lf 96217938911367)) (node (lf 1080969475564880044) (lf 6346391615862070296604) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295916693) (lf 1062947927477813256) (lf 14295916693) (lf 14295916693)) (node (lf 7852564565) (lf 8707709960891962720276) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268876937) (lf 126456924848174) (lf 10268876937) (lf 10268876937)) (node (lf 16711622825) (lf 1035933478686294056) (lf 16711622825) (lf 16711622825)) (node (lf 53332555767837) (lf 1062947928685772826) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345000124) (lf 9445795912016963928112) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 122606218043535) (lf 15436283928) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 8855301942174068244526) (lf 4228243487) (lf 4228243487)) (node (lf 17248821457) (lf 1153057308252569680) (lf 17248821457) (lf 17248821457)) (lf 3383707))) (node (node (node (lf 13221568645) (lf 3293521) (lf 13221568645) (lf 13221568645)) (node (lf 59927477755949) (lf 131954281152576) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925315) (lf 9298240000213807661152) (lf 1925315) (lf 1925315)) (node (lf 8657969261) (lf 8707556835206096961550) (lf 8657969261) (lf 8657969261))) (node (node (lf 7748434236364146507923) (lf 14228217940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 9150359765465805717532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6376054807) (lf 936847138313863182) (lf 6376054807) (lf 6376054807)) (node (lf 2040055) (lf 9445795896623801139220) (lf 2040055) (lf 2040055))) (node (node (lf 120407194820755) (lf 1008908580441292858) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738222026805) (lf 9150611973642008690728) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811278492) (lf 999895880608145456) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023841393) (lf 8117504248913009967172) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 123158188507288) (lf 139648446742556) (lf 123158188507288) (lf 123158188507288)) (node (lf 11806492703664705601592) (lf 9297996781644673400884) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1099008066820260036) (lf 7231763262812585050120) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3358995))) (node (node (node (lf 747680011046158471) (lf 3375457) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 97318524477583) (lf 131955757547606) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513271053890756680) (lf 135798813253640) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132506990543024) (lf 8117450176030667472910) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 117110136348821) (lf 1143997877564981272) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564857) (lf 9371909845535072895004) (lf 1564857) (lf 1564857)) (node (lf 16711852185) (lf 882803943187972116) (lf 16711852185) (lf 16711852185)) (node (lf 16980599003) (lf 8191237158922709663770) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569877) (lf 126457260105800) (lf 51131384569877) (lf 51131384569877)) (node (lf 33538661785629) (lf 7084387488397454164012) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918371161194702) (lf 999902483382517820) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926621089857) (lf 8707863122861712195676) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 12148121733) (lf 109962437656616) (lf 12148121733) (lf 12148121733)) (node (lf 9445602264933595545776) (lf 1035937877940830266) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1621361844068057160) (lf 6936669400828223897608) (lf 1621361844068057160) (lf 1621361844068057160)) (lf 3162411))) (node (node (node (lf 7379454317793297612932) (lf 3309935) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62125695672361) (lf 16644882552) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839167571) (lf 1112473779482869768) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 7674539170375017906196) (lf 2023603) (lf 2023603))) (node (node (lf 14429708439) (lf 1144001176099864606) (lf 14429708439) (lf 14429708439)) (node (lf 3825639449) (lf 9150539910550412492830) (lf 3825639449) (lf 3825639449)) (node (lf 6107586587) (lf 806241100657721370) (lf 6107586587) (lf 6107586587)) (node (lf 141304224768237) (lf 8707709976285125509168) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 34636696870927) (lf 126458870718560) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100905971885) (lf 1035953270164324396) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101321437) (lf 1062957271447273523) (lf 15101321437) (lf 15101321437)) (lf 141303956250817)) (node (node (lf 15503515811) (lf 123156845821996) (lf 15503515811) (lf 15503515811)) (node (lf 21878194248) (lf 1080990367291932736) (lf 21878194248) (lf 21878194248)) (node (lf 130307900350637) (lf 8117414143935113560072) (lf 130307900350637) (lf 130307900350637)) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p37216 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x250c4b883930d4603343f847fb887610cc46b87fb0e39235e21d84330f321c6c3fdc5b10c061fce23c84268f33110c219879882130be425e80250042110c26784db0922138419086cd06360b7445782fd0d7e11142198023125225140848fe711ae1d8c3a788db11be1b6c34685a70c061c6c38e879982ea14ea084c2e105be0bf43fd80f1054e1af4043847f0d46033408487c50f8e1e7c3cc88470fe6210c7b782bf09320cf419f856f066624fa4a2c6bd12922534469847f0d46033407881090f8a1f1c3cf8799108e210c7b7856f093124a617082b70d7e008c0088fb703d5246647a87c691fb0b8416f85c50e65133e18d82e105be1afc45784cf09ae23f448c89511f6e17544a7491985c224644948fb712fe1d3c4c849298baa26343a7897c92330b8416f85c712fe1d6c134898e91fb251c4ae875b0e9e258c1348964899f0be425e801900220c8403f831b115e0adc35f802101ce13ac26788a891f3204447ac89b0fe5133e0088433004a0fdc17084cf0ff5235637387348ff7171c4b544cf81e20b8c16f82fd0d7a021c04286a3019a40044a384cf0b0a068447b83970fe30bf4153820b1f160b022aec79f0ff60b6a267c0f105c60b7c35e8087010a04246db8dcb0f8a1e7c4238f6f0a8a06040d088f685f31afc4578433004a008400c8011128a1b44190831505f2135c26784e101ce0fdc4b3892911aa256c03f88fc85f31afc4a286d106360b7c17c84d10fe10be635f89450da20be4190831b05be22bc00c801100fe157426487f08abb1afc3688315064210cc01280210022039c1fb855d125625a446b88fd12b9157635f86d1064213ac18a831b05c60b7c04380850aba23e449288d10e9e03bc49a8feb11e923e60088433004a0fdc01086bf0da20c5419080e7063623e44a488d3128e23f6066900091f30044219802507ee008435f86d1062a0c8407382e305be021c042874f12ee03bc47e88f91fd625ca47ec0cd04d240044b2455d8042004407384430866021c0428fe70a7203bc4a58971019a24644ab88fd0e9e06842ae899c92331d6c28e8919128d25c64b8875b1291252e499875b1249251601186ab002224f635381ea9233018c6ea42f98d7e0b7c18d82f90992135c3f8c94b12ea1d6c3a7897904d225ea17cc7f106360b7c35f82f912ce252426789690eb61d3c4b8826912e51fc618a831b05be1afc4928929099e24ac3ad874f12661e6e134893485f3008400883150642039c18d88af00321a8c3f88977019a0be4268807f1fca31e217cc2a705f2252c3cd893c91b31fcc3cc87c7020d1fc618d82e105be22bc04288d9129624f43f881f304da246246cc8af11b2004418a86cd063610cc012802309a20fdc4a289470bb617544a9894f0b4240162df860703c9251645788d905c21afc4a285c58d021712801c75b0e9e1f24370899c928b0b7c16e80870676133c4578977019a1a8c17c82e1010a400c3e4893f0fe207cc136891a8f930a9c3a789450f37041c19f87c9057e1e6c3fb500385be0b7400883150d9a1afc011873509861a342d081ea92ef0c8418d82df0d7e234c46a84cf12bf235c7f3874f04d2237a49ec2df05ba021c49e833b0dce1b844bd874312f123660108011062a0c840738433004a006446c8977019a134403f83f712be4006031840d1ba11fc635182a705f20e4c19f82db0ff61e7c3f882bc9f13041c16d8f890f893ffe10185c69ffb1a943684ffb87521b6c7fa87349247248c48b822312893fe645f88a90042004445580e3019216140d68ff311593fde34282f69feb110c21d81a90ac13fce04380851b6e375c0c08dca9fe31b041d987369fdf25543b189829fdb1e6c3e44feb8aba06827f4c2b10d821b9c3464fe791ae23743ad88d293331d6c4cc4fe580c622f27f1c23b0be53f86451884684d31b6c399426784ce0bb41344fdf8b22046c7eec17303813f667ec80d09fb707141034fd9903e1f0e43e87c29faf14240a247258e4a19c43904b2385621b8419c433385620cca1cac39507820b6c7c4880e8b4b1b0c0ff85a50b852c865918b1d0e8e2c827eacbfb18821d7c6224fd3980a315c3a18c589fa339bc0b08e569f9f05cc25a853a9f9b1acc2df47718ee20ea439a43d9863a087a1e4c3d907920bda434c8210bc21e4e3c988689f973e9c7d58fc990de3f1e444881c9f8b0c5c10f8fc385da0f7a7e0c99b13061d3c4aa4fbf862e0c740df4fbd83f6171a7ddc085014d3ee61018fb78b42170a7dac08d1f670a147d8c7ab112a1faa7c8c4151f213ebe3218fa69f5b224c3ef47978f2e20b27d5c5ad00660fb27d4c08d0f231eb43c8881d07d93e9e2d685f09f4b14a47d1c7af1f4321f442747e58f261f927cfc11701c13e7632b84789f37115c13647e1912a1f827ccc0511f2f096404c4f9581323dd67ba87e09f27115c23b4f91809601a27c7c255044d209644988249f1b18c42f84f8b85b61fc47c4c8a30ff53e1e10c807c9f0b1f7c44987a89f07014404c4f81848e185a7bfc7a91efb224c3da4f7b82260bda7bcc8930f993dde3e78f75912a1eda7b9c87110b61ec27b8c457014d11f6218843908e911ee23d842b08f90b6616982d9077d218643188609edf11fc2604f6d8d8607ec17b4f6b839a077401545c9840617227b4cc510b9e2d0a7b3c1fb0b8507560e481d50055) (ReplayFast.packedGroup 6 0xafa421c5c509c6210c08448bf8d821b6c3984843915e1fc62ee88bc8e43226c42145c582121c8448285c5117e1fc439e88cc8fe31fc4486899d0eaa25644a2897311ba03240d988f091bb06cc4b9899d088610cc04380850a8223c42918e811c5a16140d68eb5030223fa45fc109120a17143908021002222fc486899d0eaa25644a288dc917f04242e287210e921cf44ab8021002222fc46ec1b301c522fe48584d50bba258a3f8c8dd0e7a237a2e2c8a90e42262c0d9890502121ae445f85c511ee06b445a8697115e22ac46788ad018e0e843f845c58e42262c0d980210022038445f898b120a1c840848021002206cc07184d50b8a249c03188ae917f262c3908019002222fc24981b300f23fe247bc2af06f20c3c35882ce917f22bc390898b120a042445f88f712e61d144b648f789aa23da4b0c745119d249e4b2874512c123de2ec8974917f00640088079035a06cc2c280210bba22fc26a85c5124e23dc47280e1018e3fca4c5c905021222ec4a8c749119d253e3618fb6928b13542ee8964920b1c8448289218db61b042c28730920b2514466872102121d5448286c1129e1a044a885c305da24824bac5dd12c1252604382b10dce0cea4a2c72107521b04490c5850e6d246e18783de8e43230448d81090eba1d1c3908975128a248448b837b129125d60848753119a1c843cdc3a912ed1e66067851f02563a02390c1090ec21d1c3ae891b0f321b1c49a890f12a6256430486db0e421c6c1c186af09da1e6c0dd491b8212246c4b88975130b25643b0898692eb042448d8975130a2422446c88f111925d608489350db61d844afc905129f1b042e98951129e24f62d085c305da1cca48dc7990212257c4ba893d06d6246a4c2c6c10ba625fc4be85a10b81250e49089870e7a2612490c7530e8e267248dc97912361d4c4a1897b044624824bdc0850522099a48dc085127e0f441118267123525e64bc89810ea626524bcc7510eba26124bac1090f32257c117802300220de40f2495f845e23043ae87530e8e257c4ba83a9119a25de360826892eb08bc0118011133a25dc392495f888a10cc4cb89950e4a1b6c30b895d8d5a1c7a4a5c9810e8a261a475c22312351e66221843311d614ec0b98798928b1d743a38997052a245a3ccc1090d8e23ac2768433088614e429d8799128a2574460875d1162257c12687131266252a4aec97112ba261c3cd81be92bb008c00889150d621ab40f5494586fa0e0c4a24799821223ac3cc47f181de1fc23ccc7990e8e23023ccc433088614e43cc895d118125ae7f6889092bb08bc01180110eba1d844ae86710db625ac4ac495d845e008c008895d0e2625d44a989778c0607a24bac22f004600444b5495d8e3a1ac449ec22f004600440f248eb821212ac25384a911d605d449e870712ba06ec4b889750ec2259c4ac4975821225c44c389678d82259a4b8c7470e9225324aec02300220de41bd81e491d7008c00888eb045e25744b5c93303c9257649a8537037625744a68749130e25a636086db12cf0ed4399495d8eba1d1c3b08959120a254c36d871d0c06174c4a748eb9182110c219875d0ea61d1c48a893311d6053429f895d1162257e14a88c892bb008c00889490db61c740f2894b8046004430681ea9293265c4ae891691d7252c4754933855e0c3c1674915929224ca475c9150a6e23ac470895d8c12093248ac023002224544ca824d12b7181c0f5494b929614dc48a82951329252e475829511c125263ae87470ec2256448789530db6182438e49478c061c724a2c90f0ec2244249ec443086614fc49a893706ee24a249bc9090ea6242a49ac933130a1d544a649338ea61d844ab492f92221d4c48a49298bb2174c497875312fa2604494897e925f26544c58929131d24b625580e892531684494492b8d823fea494c0230022401247ec6ad0c0616fc340871a8f370ed43cd48db9cf6055c74d48d78d621c7a469c79d1029220e08d80e2908f164429d47fb824601e23cfc58d0a751e6e043808501fe3faa2e2c30f0d6e0abc01180110b89042608488ca8b8b0de416784ab0e4a180c30481e88213042445785c5099e24ac35f879f0da20b7c18d892512961d3c3cd479f8d7e19c4352894b12661d0449a86cd87521cca2e2c4cf09c2249c49785c50baa24b22e2c6bf0d4e3edc17086d0899f1afc35583150da1042635f802300220adc084893d0da10be60668106821322bc17e82b705f21af435f802100220b7416f831b0d9a0c8426784e109b6039c08485c51292253446986a3019a03c43fd89371106256446b86db0e6a15147b788470f3e1f1408348d792921a8c4a684430866021c29c89570a3a3a0419387f091071af41ce87f08ff7021c19d86e10dce255c3a089588b8b12f401280210886124416f82dd0d7a257c07885c512d21a8c06688830d021fec49f86e11fd226143a189868ff71a8c35e87fa9107021c19d893f0ff70e4c3f847c98f3e220c33645c581e20b8416f82dd05fa1af425e80870e9e1fec2e2833b0f9223f44b947c981e21af435180cd020e1f243e287350f3e15144238f6e8ff71d3c01280210886124417e87fb0d02236c35180cd11ae3fa480148db92e21b6c4b948d78eb60bf435180cd0f921b6c4c747fb804a00842218491088a021c011833b0d1a169c3ad80610ff6)) (q (ReplayFast.packedGroup 6 0x1fbe42d87ee929b06542b048d1806e23424a5c043089e12d41fb49498322064c17b4947806a02447b985f08acf216c43843fb808a0fea2b1c567086e158a4a2c4390882158246ac6c1075e235239ac6c10e69250e01f842307f5250615780d906260b3a49fc59d038124f603387b58f6a224c3d0493582360702456c8ad126a26644c149378afe14fa498c7b3101a24ae41b84289253206c41d4927806e248e046892188c224563d9880d108124362c8853e921701a43d2c8890f49242644a886c81bf1cec06f490189de13ac3b688f98d522412195c2a902560caa464c2a90655203e40788a191462282459c8f9077922b649a8954915313f40c08134910702bc09a417d809e0232026c17d115a013444181a71155220e0be88ad009a021c76681570b223c6240dc89510351fe6412886a84b73f241f6417d810e3b340428e4f03023c740be817f1a96351c3fc857f1e32055c45581b1036622a445d83050782204c44787fd05b6096c13388b28ff3021c76680851c9e060478e817b088610ec44188c90aca1fe445c83251e0205c474a803501161ecc40688371201241e38c853e920304c4214404d910605ec0428e4f1a96351c46481a3034a22ec4548305120237e448384231e1600dc02649019192068c45481a511760c14441817b010a393c6a58d47005e013602688930f52022a026c7b5009923fe057808b11f704d4478cf790f51234640a808a919322ac441c0871d9a110c219814d029e055c74a8f19095614ea40ac3eb009f1ecc4068822809b025c04d804f009a0e523ffc82911121ee23fac815102e227a3cdc11f00f51e6644787f48213228c3ff40df804a037c084879b0f32161436688bf11051e662cd8023002206cc14b877111ee1e6245ec1571cf91e6e06f859b004a042436684d50f36232c46185d11179220e45d895111951e6e301865a82130424464477180420044441410981be04243b884d70f3624023b8c10901be234436086db0b0a1dc2468c0250212037c0d9802100221b3446888f7036a038a468c021002206cc07488f10b0a06d40d688ff12de234447d48ff835a06d42c28021002206cc074874512e6234447f490192c2232a478c8ed0e8a23c2468c08711a2166c48489010c7239fa480c1811201242631c8eae91a3032406788d0920302142c881571c59042608480df004a1b344aa874512422562084c0df1242042246cc0c711b20afa084c74d0ebe0094366899a81bf009406f81090d9a2402084c0df02120092483c0190022210e091807a82130c5c4648109040f1afc7fe41099086232a06fc0df004a008c0088207052e0dec1bc81090cb9237e2128474919f048c0dd4207919e081a46ec49b0d19081e01286cd1195037e10384cf004a081c15783110d620b3c221843301be1b6c483871e81bf24241038025055e0c4435881d3059e021c59184430876171414b83df02360bbc17883a7074a159446e80df02e6242c341871e91bb10ec22185651246243446e874711bd24364a08747127d23760438913130623ec476834d11b9242e26284ec9213009410382af06221ac40ed81d3059e111422184330c2e1c94483c4ab120705cc29d4207804a081c366c6bf063e3ff2103c8cb1206081c3664903840e240a480c9011302264c3b0895292033fbc480875d12991b3648389010eba1b0436d86cd1299240e4c089930ec2241c3cd895292031d7c3b0898091d71ab44a347f185da0b7c10f4207840e00943f888cb119f23043b088ba8fe30c5c1d4829707bd081e1038025004600442e282970fe206bc2788fc5084a1e663cc86628fe317140438b23088610cc29d88eb119e1c922e2c5c51f81081e01180110d5e081c29b871f0e4a19e436d89030fe22402483c94b0eba1d1c4cb490392060092480c0230022260c4cd874b0f32264a103c6af010e2c8c01282071202232c3608902920300944808fc1120b1afc481c31f0da12406012831711d623ce35f86d091d70c5c221843b010e260c4a0893111da266c1a4874b13260a5c1ef83a711f6159446ec54f02563b52466c11b01c1081e35782070e3e1c9436d88ce840f00943578207062e021c59188cd0db61c0c46e893f130e1d144c0829707be09341d288df91d6244246ec3170eba1d1c4cb829707be09341d28922919b1abc103871d119a233e01180110fe31fc43ae87470f32265a3f8c0230022261c3a287f0919b1b0436648438eba2302103c5c50db61c740118011040e25343af87f193021e66301860903d9081e01180110eba1d8448a8953045e042630181ec804b00944218109040e171436d879912121b042e9897f127a25f23ccc1090ec2081c42180250b8a1b6c4af45c592e22612103c5c502360094421810911ee06bc0d4820706da22ac466811b088610cc26584d30a761fc43cc42078b8a00944218109040e233649588c10e8e233a103c5c5035e009408d88f7108604242218433099614ec392820711821d744644799810e2424483890111e61e6448142078046004430181ea804b210c2e28109126a24dc4a183190d820ea40128115119a081c17b82af1251081e421810912f2250c49a83a912f61b040118019040e1ccc34085c0804b0ea436080251fea1cda012c433004a004426584d307ed233636086710e651fe61d789488f3b1e743fc42bf854e) (q (ReplayFast.packedGroup 6 0x24408183fd0f5a124c44487c101a1253679781731d3241c43d9cf210b5a4012368cf2f1aaa354c36887b3029a25340538e98930f02144c340a7810a16447ef811b09560f5c0dc894900ba097c05390a7885610dc29d494d829a35546a9814f1da221c62c890a28f6737f4025802f1e42103c3d9483784be3f6a3d9c94d0b2208ec04887b10f66216c4068871104620dc1f58493085217cc27986ef0a79428e042818b1fae06f400d80b9078e0f5c051909b84be0bda43fc85b10fd25360b48ed1047602443d9880d106e20b420084bd0b2210a427984fd1e5a11644a646d19e5e1b441ee8597213605340e081bd03163b440a790a2a137165c1ee804520fe426c0e0905d2147046c74c509b82e6417474c507f889e0f8425383fca0bb16a4802c23b128d1b466fe8415200a1b42499c7290c45207622c85030afe2532368c6d1008a113c1f08591094e14ec2a183fd0a0e4172368cdfd02e601140b48ed1089e16442538e99015e0f841fe85a91d3200bc0258f2f1aaa354c2de881d0da2085c10889490f2e06fc08a82f704c2196c14f4797929202141e3828d05ee016c05146d18da2196c15146d187ae06bc49986d103ca13b40e184bd001a10043cb8794903b08bc4a34709903a165c77c83dd1e5e1c24852907f029a422609181c0a0ff41c4790908f1e5d41c601f844f07c2129c21183f68e1337f438490708f57225484d47098f56165c253844f07c205346aa8d530a76150c28485070a0a1c24768868d029e3a6402185b507f91eae6fe87ab20e3427c79047ab9bfa00bc04587ab112a1e8c3d9880d105a0144844841520fd20768388f211df2428c40e90a5881241ba83ec11720f942461eb9092903b3c8401b8f2f0b5a0fb440e88890f5a4242851cf2f213e37f2850c04103d1427e207909d8476404284dc7ab211542663d187b700ce025c84bc103212b05ec0dc507181263cbc8029070a127015c84950919e5e422e11d808ca00b113c1f0814d0b22129c2a1853b0a12141c768871d029e1ab48028e98a0ff100403384bd0206164425384eaa0e341c47218e5320ca36f48378e5320fe4244728507fa0ca108c6de5071a0e241fc845509380b20bda83ed07d01c5422e838908b1e424246204908f806e022c3d9880d104616b41f6508d84760242845d07f2113421c2118dfca10f1024842c051005e420e04590818f6620344168402a0ff1024231883b112a1eac4b7507d803601e2838d0711df2416c8358ef6a0e3416c838507b87da3f242f85071a0e23c8483cc03720ef022c3d9880d104641d62d69073881a0fb2831c49320c541c6832906b1bf641be091906d84320202835c40b006e41a68308462a0cb00bc832506780ce1e9e40687a6a0cb41840415063897a040c27550619076412c045505f8822118a041c41308c50206040800f01054176356871ca0b70f8422784a7008a0fda82cc44b0b2611e282bc6f70a5107be025897083cf07bc00a81e6a0ab141434647d58fca1f523e7c8950f9d414e01380e6a0a30f8422483f6a0830214287819d2081413e106806ca09b1e8c825c8950f5541263d588950f46407a823c58108e541161f0804507f1407e017901e9303021c4c0484f909e21f440f50438a0614ea820c1450036029281fc15502c23bb24c3c18b130d40f63728734a0771bdc2f94fb1805e08340468fb105113fe61d982648ad300141134269810a065405485890896140c7fc84790aca15a41d98268a073015481bc03b00f10cde15883ad066d40d61588336a06712ac29c486d912a1bbc436503180663e42134c76904d140be08b81b8a05b048c0df502b823606e2814c125037d409e0b08f54a04b003c80b5023805e408604787ab112a1e8c80fc20d1f21407609c800b0455406e1928de2a03300740f45017803a079280ac40f07d5404e2d485f0a02300dc2d68fa8803f007c223500f8a4e4036426883a80df124c2a0406d80de0004036500b849e254212dcfa70b5a096a804c049131d401e01b853f0a7205342498815902a0242802c04307f9400e4358fa6a003034c44487c09ffb02bc09c47cd8f9a224c40c4849911e21227fdc1f704c93fe62bd844b0a0614e4281857b032a15842638fe4866b0ac419a49378a0624da7fac58f0a7d3fce02380669fdf02bc19281389fdb3fa40464feb87c200fc21183f89fd31ec442d88711f4d3f9e11a85f29fcb112c2ca84749f9f112c46fc59511bd3f061268abc9f6f113c7e74fb58dc20cd27c5c4471cf70f943464c7984a60a1a436c86d0be526762b78528933712d4071499992b206fa4cbcfad10d5202643e8808932b20343d9499382aa023a4c8c4a70a751fae3f582868fbf1f7c44987e8909b2254426498f841a01a24c6c5030ac9262e0438987816a3f5a4c1c0851305261612681e4930701540524981816a143c0a2497f805e02322b4c6c50d8215a24bec49311a125ee217842b12f31b14360855e92eb0ba434485c290d321a41f6497382ea0702441c14f110523fe0a788fe92e300bc034496f8476023a3e9c87d0fa525b60ca85648e1700fc03f47018e021c2c346495392a602324b2c4af01c5258e122829892bf1bdc4af4961886610ac052495f848605842f98f73011d21462b3885092b30f2c1ed82f692af0ad4159802a92ab022c4a9cf730be52546017820d1f69) (ReplayFast.packedGroup 6 0xb40178dfd00aa432a87bc7b1132a21fc87b824f0c4143de05484591e5a43d627a892aa1e7129434650f182ba00d404850ef80860ff2876c165217516f62da85bd0d1943ae24a83f0a19f044c10a46d18d323cac79786d102f6433c8758ef904820964047809b0f6e24243fe851b0be543ae8678d531aaa43ac0a6815702ba3b4474c818d031202d411d897f1bfa045c01d821500f20164859c041216543ae86790c90476024400080351d32045c10c808108124396201882b04ba42ba867c7a9219e437c76850cf831e438a368cf2f0d323cac3688ef904820964872808d011e00040a68099219e1edc874cf2d21cf13d43fe50e584b242f63d890af90fe1882368cf2f0d323cac6a98d550da242bc87290e702ba3a6411d897f1bfa045c01d90bca1cf354c6aa90c90476024401680351d32045c85ec219036e0f1c85e50e58f621ea42b3823b0be61bc4798858b21c73cb4870c4f50f19437e27c878ca1bb13e47fe50af9e5e1a64795814d036242bc864823b0122000401a8e9902ca0864768808109f2102486dc7fd21b3209c20150d78806435631090d390fe20aa857cf2f0d323cac3d88567215e17cc378859d1e61434674c81651da11f0601e87c0a197045c3e050c5864608aa368cf2f0d323cac86590c504761b42867c15702ba3b444c08e98a19b02d40a250cb9aa635540a690c5219208ec048802d006a3a6408b8219037e01e4848c3c7212143266fe90c7805e022a862c0510f621ea443f88250f1a13d4796861f080e1c9c25e8562a06f045c81b50c3889e010c25a83fc8d33087434c50c189fa21d285fc049012d42f60db909100f140be120897e912b043c08c82f6910f0f740de486d8092097404c47f58092026234ccd531aaa42bc4368e530fea062c76888951d321a644bf8dfd022e40e41098949062e3f7a3fac5910fe9154e2a9878c8feb42bc44386990da325fc0468dfd006a40bc74c46998da242bc79787b10ace145c2f985f10d32095443f87ef050e0a14311839906061d0c36983bf0fea1bf2436d0af110e21b44bf808d1bfa00b401a80371d323c8408b84b5089e03ac07183fd0036076c03c486d90da05ec36887a91efa42da436c59110d942ee05a80e290db42bc6a98d5510da1edc825808d005a00d401b8e991e4212d42278fb712ea0ff428285070b6a1a32436c6d110da3cb485d85091da2060485b50bba15e42f485f90af0da2221c3d887ef21760a1c1db88cea17f1b444448dfca17b023401a80371d323edc790486d9e5e221c857886d0da142ee12986d090db140c2bf825910da159439388fb10ee220482587bd21730234000809890db10ac7cc893710da1eda85bc253013541261298228a0831594814c6e7075e0cd2003c1811152001c04b4fb5804e03827b7c08f130f22643d4413182621e3247dc2590c45221e443821d8c563cba10ac215043a0bda451c3d72051224e02487a91efa0262443c14d02e63a6401a90af01221ea40b48ed11126221c729889513061164796889b89fa1e32443c8871df205340b98e99006a42bc04887a91efa1ec43f282530132002411348999efa3e62449c8871df242bc449489582f6065443a84fd1e59224e0a681731d3200d4048888fa09237f2444c0491f2d221e13786d0910b00dc7d44875806a23ea433c769117d130635e84c090c71af47b746c98d721b22395c6bb0e550aee15382ba857b0a9c15e42c1854e0b0242dc165130d20be1588fb4902f11648204807902e201a3e5c8170f952036447882e85b7223c16d4795901a1e523f3c80d0fcd1f5e40687d68f7b20343de47fd912a1ff2006c8950019211643188448fb3218c3ec485591362262400c89b100102c645180b09017216c405478f91121e3a41ac88910cd20a644488288f1b224c3c6478b91261e2a419c89310e920c644988548cdb221c336482f910a19b2214c83308511ff641884288f7f20d4214478d905e10a216dc7fd05b502c63df80b0801b1e3400647958f2a00323c7c78f00191e2e3c5800c9f97106c7e550ab807e0fe24a1c3e112850fee1f083fa9fff1b0c7ff4fd7810e3f5a7dcc6c31f713ef63618fbc828f021c0a34143810e050a0a4c0870291052e043814a9f57106c7d540a3810a028a055c08501551cc6360873086770ac419d433985620ce239cc6c10e711cce3608732828b021c0a2449187c612421fbc3e107ed1cde3608736817f0ad405f42cf855e0b3a2e4c6c30b91170636185c09ecf1b0c7b345c38d86170a2e3c6c30b8d169e1f285a687eb0f841fa43fd87c20ff21fcc3e107f102a604280a8814b02140524f71810a3dc2262c6c5098925d61f090aa8cff19fc4ba494b87c2252a85ac457130521f63b986cc804b1cec012487b892614ea42cc6230ab221ec43e885891f7053c05788fb012142ce17b8119058e0382858c81b0f4542be11d8f2ea15b142485450ab808a113c25985bd07f942a62c887b2a0ab141c82a49918b5207a24a6c11700761f0610c80788f67113c4c84709807a01ea368cef91aaa354c3848e53010a1b4402a87b3029a1e5c74c814f1da2062c7eb80a3002602e4130825f05ee048410e80788f6735546a9894d0f2e3a643d98d551aa621c23cbc1172072087410a89490f2e06da3d9cf2f0f66113c01f83e11da202bc01a80550432401411d80790b52)))) (q (q (ReplayFast.packedGroup 6 0x28c0db81b9074a165c1ef51c387ea451434c51c182461f028dfc7b7237b412c04651bb8bca46e62f1868ca33f114c8cf46999ca61a6477c91a7236f3c848dac037235b094c8c48f828d33469c8d68f2b07ea3c84729821d048e08641fa803d006e1a628d6d1ad07e946ce057814f115146c60f281e90b720b3a8d7c6550e1a18628d6c9911aa635548d5c1230b2207048d4c3c707ae424c3e051a788460fd28d1c01d00f14676119893112fd37f682a868d0bca111a1fad19d1bfa0fd48d151a58b520fb28d1cf2b009610544c8910321b542063fe882687eb42041fa5179a2f2407a8cfc6170c361c3433043f59bfa0fd4017804b233e3c8410e84531322100c413881b0ffa0fac27988478926211a8d0c04101c5467e8cb821ca33b46747294965808625928cecdfd233710548ccc049231d465e2289192a257137c0e043f5843a114c4c88d531aaa106c79085912152129c2a185070a0a0fd4389912aa32b009c0f451938b764112850d0a1059d226680f88990f41464621b90a8a31f0974075c4030ffe3e0a072c0eb002603928c6c97f231741344b851898f6e461e8259185846602328c1c12503814606117808ca2e7114c2dc85b322e545fe381868ca2fb062c05543f388a216c42db83f320aa15042fe8446a2f7144434651798f46412c89c51778316223a8bac04103d2009c0715173a0aa14fc29d870311b944fe1d5882e826f055c09b5139846625fa840d081084d432e0ae849511a143260c08096a103087422885bb008a0ff48988f2b219637f4025840902ba42048645131808a16ec83f50219efe3e0a796c827209602424c8d1391ca626440a691311e4200dc04887b10f5226543f28825204201544c8892b1e5a093c1138009007a44fc2014f2da04201547dd80a308b2062c79684fd1da145c6211807aa263408410e9131204200fc89c8e5300aa264477c884304aa102431b862110ee21e43f0882922df3e3c8b6c009080545ae10a8078a2c7114c3868612a27326440a68f6f1df2458c89c8f20a2d312541f551399322053401b80910f621f948108f6f1df2087412e82270386091c10c9138a2cf1edc8b2d04b011d458e10e9021226300fc22882470b76086489883fca2bf1ea40485021a042457c6fe5161808a16ec1fe515f805e26440a680910f5a1e948af901f1df1457e123821ca2bb062c054515b8f121e1c8acc6db0e71454e1d786e70e71408681091531e41455e12a91558c6e25428a9c991029a37f401780910f522094025840f0805454621584390c2d453e4a480a50152016c13082f6a247029402d82f6a1d312bc1fe50219bfa00bc4c8814d21d2408477c50e9843a11442dd804507fa354c6aa912d043a05344c8914f1ca6448c874514f9bfa00bc048914d8f523df48a5c25d1f0545263e98428a253083420d806921620faa868c225027126464c88e5321a244a48a2c03d00aa08643fd512588b21592868cdfd224a3c8401b91451e56012c20790d910361ff41f584f9092a43428a2d1251e4200dc10e845302e605a474c8ed1015e45128a3c92b0fae04d28a2cdfd1e42106c02591450bca178c19c84270b82100c5ef8827044a00328a2c22f0806209c415881b001a21fc1f682210b5218843148616a24b087422889911ca608bc02285bb224a0ff411991451df2015410c807903ce1adc4a05145845e08cc77c90e99bfa011410e84510b760ff46a98d55009643a4896c5e50bc612b624e84ad0d1943a622883f908123cac1f08085225a185c30d86550e3e1b7c2018447104e1164874513389f204e24c8d13313213dee0908f7aa287208c8a0c995011544fe2048842a27b0fac89dc825103144e601e81e903ca16a42dc894100f202040238409226f0fb489ac819225f209420149919e4200dc117814d0466097477c912f043200f489a817302d23a6476880af132144d601e82191e421a647955119838a09b234cc05104ba264420680ad0016100c41387e10ffa08b427984f922320c8c34c499180a210342018827103600341f681c3132144961179125224544ce894821d08a208bc0a6825d008a16ec1fe912f043244c60f481e7003a1adc4a08078a25f37f444990c8a25b11442db861b0d5e0ff2895c5b10d1944a61198ef8a21b00fc257910ca24f1abc38f512588a2354c6aa85e50bc601144ba85bb0d1a12841fe512388a201142dd861b0a6e0ff2889d113224302bc0a98134a23f1bac19b511d81f203f4015511b9efa025a88cc4f909ea3b440c78f2ca22f06340a49115905e2432889c7cd21d5444600d807aa21f437c40c510d88460fda885c6f10c8e17ca884d0b107d941261298f952091441e0918080a20b1e34435510389f213d476888171e5944064528226a1ff16740de50fda12601e2801c78d200522963f3892a901b1cac40688a4a1f70f740df50cb895e3a62797c5cd0b9e01a2447c16521991b462c285608d33052c768421d843a3cbc3688e5304761a64795888f03163b440ab90cb0f52023a865c69921be3caa447c6d11ca61a647958f2f21963be4120888f12fe37f44c1805508b2028c796824f21ef13d4871d0af0f7d223e79786991e561b4472990cb1df2394c3d490e31306223a871c45921c5432e11d90f721e23a648658091029a055c76880b5219a050c21b86eb015243e61308334a197) (ReplayFast.packedGroup 6 0x23249ec049127a026296dc417083a322a96cc9e50bb229d296bc411082a381a96ac1750e2214f2969c17507aa1c441c440079ef23df400352d18b5a105c1f64e99806e3a62967c0fb005522863e987af01210256024809490bf228442f439584ee07cc1ca409d80a20272966c92908c54b2e01c83ea967b118c01c9276964f2cf4593479d8f3a227a964c109112d4b1e2ec8c24a58b175c2ed8b42a58700dc0be83eaa583012403452bf8082038295ec0b301c14aee0ad88d0a25300dc89452b9a0223b0a614d0111c8930867be8f82983f3ddc4544b3f9f06332a59ecb3d183e176c2e68b3e983f2cf45a385d518992cf62eb85dd0ba22cf2596d09300fd2c9e5938b2d183e174c6144b2d8b9e17646104b2796562cb42e58b26a56f193c82f52b58c921192959c2410c6217ca958c17b0ac14abe0b883d503754ab60ae927b1f46149a955c81b22d14aa61ee9088a54f1eb48258fc710760fac23084930ad614f22a1c051080514f629e842f0a854a961d88264a54703f407b807aa54301ec03e81f71ef54a7e22b8474a53b1ca42ac529b87a20a7a94cc1691fad4a5e0288400a52b143c0c78560a1bb4374069834b0a55448627c9120a527213c29552918b3a0f540e0528f832e06fa946c32512561f9c114528b82320f5c0e0528987d64a1e4278526a50b1ca4572528383160292940c18b216949fe48a8464a22f445c0a2527d823a0b14070527b806a057404552798096100293bc92907d549d60ab9273806e022a30ec4cf03c9185630a84310c39042e08585770f971f2c43252718a1e051a937c02b12ae07f417b526d8dba1b7c223526b801e00740f65269832602a2933c255045149962058460a4c7112c2ca84788db31b6446452618d36148c37e47698ed20ecc4bb496b8d2a041c4b586c8a4bf112485543378d62250209ec13d066d49765948c250ba6307292dc4631082026292cc6db0e69267627a899ca4af060427e9207012d495631a8462a4a721047c152518096100c31a924fa44a020a926c3b50e71492e24891b8a423163c9085249829a08bc0485247808e0292922c6ef0a71490e3c6886b0be5490621c8967928a259c2af51eda3da433291fc195037d48f60b980a6a47705a485152398882185a91bc1690a1214ea91ac49b095246ea879c4b921e548ce6448460822b049408a82f6a463446c3d050c58fc2412c11d87fd011a13cc00290c5029104be3f0904b04761ff4047808d025e0014115522f82ca063c866522d831606e28dcc61d0c2e1b748dc522b8f1e1eb2914c459032a029290cc3dd038112ce2f285e3096612843464f7f9efe21b2909c3dd054521063de8840a0cb1e3441c4c898f4e2102242c427008a109c64492130812087425783fd090a16ec7014485895e0ff431a804b005e0304832905f029a20e441e88250f4a10040f78067041e03c408387c51fc21e3427984852152130427a9218a4231c3429c4c898812322410e8635242208728dec02f237a4032913c5bb0c2d4896414883c9913484c10e86351911403602590d8991308741178427081248946448dcf1bda380c64385bb20fe0ff46ff8493225a057430b861b0caa1bbc702857308be40342965225843a1024911c04b2443417c897d12f107148662dd8f34a107012c8415213884e102410e9213095e0ff42d4823b2431487e01785f1243b3dcc046521b922a023290cc64120be20ec90bc9090be1485627c87fca4270874320823b242144960ca9124a423118c41d904b12fe373c907c03501194596231916510751fa67be87e8a41b20647be91faa09308d4824520b8f6e482640d83eaa40f1ef44954981833a2602902c25523e9480e25780e6a073047c81c51f592561f5c3f391f4a40308d47d751ffa2760fb20cfc19f014947d68fa8134a3fb143428585b0a20b44142f851fb80a2025a8fcc4cf09d947de11a82269e4305247908144a3eb002c11351f384b203aa8f8c2f304c947be37383af0e6547b61d68148a2d300e48b445b18b6216dc34651eba25e1e828f4c9091f191f4641487d0a3cf15e429c4f8b8a06114c2bc853b0a7e12a424d870323763e2a84dc0a521363eea8f2c313059d478e3c88090a2df1ea441287b10fca45ba8f0c11f23bf01543e051dd8a06476e2bc853aa1370ec484d51d982da02d40a451d7888e05243748334a3ab140c29c51d38f46412c86351d181161eb47e38faaa39f074401551cd89fa04d28e5c58f0a71211602d805d05ed1406022842f0a2614442de83fc89ff13fc28084990cdb211433651c9a376111a8e2c4512219470e12381e8a37f00740f551b782da42ea8d3c0b5007612ac08f80e2a207130c248506d812e3dfc0454f2b82923c861d6882e9df316ec8614ed18092019a74cc7910115394e02790ea9aab1f0c3d74d538a7e06344174699830221d21fad1bf1f0508761fa812307ea087402a86990e1108761fa81231ca6354c77c821d236d354e34c906d07e9264607086b701c5087610e91970d330fd409191a71e42471479591c307ea1a6420489911aa635547688e992072015410d82131292028c0db81b9074a16741ef4ed1806e2644881815d092a0fac40c881f1ef23e84293856b037205ec0c591211da1471e0ca8459130547161fa812323860fd434c89911aa6355402a803d00f20154109821b1292)) (q (ReplayFast.packedGroup 6 0x3ecc7a691c71cc6177c7848259186e18a42128123010208247cc87bb0fde4e827d9cc37272238342ef8f090c5210942cd81231fca02047a48209275a08cc2b793771ea23c9c1ea902d038205ec0a693791f66398a9d6cc3727223834212859b024602047de8a68876b1cdc1d483b520594eae35389048fab1744536415989f20c940ac87d524cd4de69c88e0d238e3d3461b92811dc213f402a937900f54ea6825883b20bd1d961dc86f50ec94e9e1198f08a74b00f4161821b03c9494e929905ea747461c41d5381809208349c053a184660a129cbc7170d194e26281845527114e462ef8f09005e46143d687a50bbe407c7844ff388ae165494f81b9014a10240818ff2a71315ec2b247e99f2e1fa414253838b3a198a9bdc05d04c94d460258413270535fe3bd81c0986f197c2efcd7f0bbe3d0c61b841d1c1930de6bf8409186d360e27c81589aff177c7a186291b0635fc9a88e6308c620ec41c883d20963df43d2937b1c1a00bc8638049270a053404b806702f6040c9c48f2707a206ec995927b272d4cae3fa81f30092025c017806701de0e7c9955389829a05540ad81611dc23aa44c58f48a6f7177c9c48d811b0a4dec754803524f6483c0458f49045e05340ad8f2707a20a64127809b02f606f42cb865aa6f700ec08b8079008e026404b824f02f6424414c81b7045e05340475351a722177c7a18629274200bc9a88467107620f482587a5218e4dec9cac1030096019a9bdc14d038248b41e88ee102aa3c9a9a8c5df1e864e84314935126f63d342b884631ea220ec1ee904b272a07029d0d1451c194e7e832845ea73b047c040539b837a0124081817b246348c4033539984c204529bdc195247e116414880a8a6a300bc2ef8f430c52040c9a88f4d2452011c0338c8908c54d462ef8f43271218a46c08d850ae24dec2318f511e9220ec1ee8fdf024a412c9a88ea9241e08bc14c53978b223d229cac14d218d4e4e11b8f26a723177c2ce865a8bbf166c2ef51998b8e292a4b6c321040d177e2ef93911c1a19647a88629082a4d2c415887f0c3e1c9c3948f4d08aa11d48cc842f12da398a80ccf7f12fd30067b88793801e40622efd3911c1a18a4204934b105621fc30f93890cb23d4423885df0e8e278c2e98a692716299a2efd3911c1a177c73184092331177e23884090cb23d449c4862927263dc4007801d008e01742e38403105621fc3c985df0b5207ac0f484cf052a300430f539388124e447068629049e435686a934aa723109461bd389220d3006600874f186d4e3e3f38880a71b29b42ee89e2a71716842e0538984120864706802f1f214e1e081856b037d4e16024938388c632240345381883a118c6448970a6ff104c0418c8903dd4df602a8f709f23012c20a91eb1f214dee2b6856f1e8619647a8537782c2048c2b593771e9a13d42b68f43084a020423d82090c523ecc7318457250201544c18ee100f605ec9bcc03b10ea3aa27d9c2591f66023a9bbc161238e3dbc7315375a09649ea4b9c3d112e54dce0c681b6a6e31354040536f8fca08aa0acc32502b204e29b6c0b9031205129b5c2c903c94da60b883d5071d4d9e10981c503c94d967d1808ea6c7086415153618b7216cc3464859814a3eec0bd824f10b111962b68464a6bf0f541e88660a47310bc91c535d86020b029adc6f712a94b4622687190b2a05d430d853f0b7216cc82a502d8b3640b2822c4492089203623190af107d1b5e36b83a10aaa2032966c417259a4b429acc239203b0c943e9c4290f7e1f4c3f2901ca62b160498a5357806610641f55355806e0faa9a9c8251efa014494b8097097a4ac29a8c26104be04549a7c949037d4d3622984410bf615029a5c04b08054d262bd8474a68f0904046487b829a21ea292c3eb109e14929a2c0a5037e016c02e8958a687166423d53418b3611d28a0c5292282214a99fc42f08e9161e22685870ca611ca908c70f0c290f361e682170545218e28182f988a64842169c2ff05f104360798862820b04341698104a67b0c043645233805e48ca99dc0b5234141a601a9068a6730bcc10f5337800e1ea299ac45509894cce0ce814aa6631ca430f532f864a2d7a996c41900921ea43d68f7d0f4a026404b806925be03bc1cf81f326570c247c45233809248cc03353298f4a4b7a993c23701214c96013801501cd414e020905303d94c8e10c81e6a64311fc24c5181a096460298fc14f20c12486490808aa63b26ec98dc9b70ba6269298cc41908c14c5e00791bea62b115423a53138c7a118a988c44f07f94c3e02080e7261b009c0f5530b819a019a984c34114354c1e20b8462915302bc45453058a12223a981c181217d4c060ad808aa5ff26bc4d883e9136d4bf65248a5507d2299a97dc45701494be60bb80e4a5ef1a5436452f5876a1cda979c5bd16a54bc65118a3f067e28ca5a9c04507f92ae61ac835f069a2ee255acb5325de2ad419f8ab8a5df2d4c1a1834916a94b1e9638b28a5db01249188068a5d746f46e3492d855e0ad449648a1815e00d4450813896a72adc5a9835516bd4b4e15882af25a54ba670181551bd14b9e0ba838a96cb4b9c5b78b5d067e2d92973d2e716be0d2c5aa52e7868a0d5c5a952e581ee0682884c03322124b7a971c173096a010c07452e187da24a423052df883200cc03352dd806e) (q (ReplayFast.packedGroup 6 0x1a9e82586a71e6e20347f98f2924e61e5c85d8f008f2f05340538e051ae235b43cb8ea1029e21c476c51938c9e494a406c80d1cb542ee01b9184a14700ec83e480d8c6a09744064ff3814e381435390711e6d1a9e82580a71c0a49ec750811721463ca47f984610ad612bc211894309e21a9c48280809fe7412c41c927b1fe63a82851c0a71c0a412c93d8ea10076206c939927526aa053476c849321753fce870878d1e7613cc27c922f1db13e7605390711c09210e02a88429e57015c99a84ee8a5f09745d141fb886e0292053d1931e52106c0534107889a3e72053c0a71e62166c29780a71e62464c0fd8f371e56396c7f984551e7613d490381069fe7029c798852f1e56396c7f9844d08f13fce024852f014e3cc432b8f01041a22243da89709e5711348c98f290066115c23c86571e0223d61068f9083f707ec29780a71e62464c794814d02d249cc76c87a90f5a3df43d288f51cb601249e984551ad7140c9a948f5889a115c23c8657203e3c020fdc0a71e6214bc22691931e5200cc0fd8ea11ad63b640a7927311a21ea43d684931ef21e9429d84f30a06220c0bd8ff311e935ae0538f310a5e11348c98f290066142429d849326aa208c6b587a71cb6062c7f941fb814e3cc4297844d00c235c46b684ab214e14f429d87030e261104282905526c2071c2d392630082195c30481ed03d20b1c0fd821e9ad7206c02491931e5200cc84c452f814e3cc48c98f2900663cf46b58ea11e56053485193291e6e112c29780410a7a14ec283871d0d5a1ac407280e90206009c0f681eb045e0824046904d00d94ca679e8f2b029a464c7948d6b1d4201040ab8ed9016a046c29780e2a213012484c50a3814e166c7984f2b9e7a464c8478f289ad7464c7948f3d014e3cc48658f370896165484790cb1e6e3cf40a6814f1db2142429d852f892608ec96144b781ae00aa096c52f088d029e8c98f290066029c41d881b07da16a49ab849320960234117808b029a20f43d2804b03de4b7c1048103019245d475040a7809604b476c80a723263ca401984b71d42053c93987ad0f4a263e797846293031eb43d2898e896f029c8c98f290b5a464c79480a7025a3b642318d6b1e6e18a42d48d711ada3cf422989810926128c25b92c3045e46e24c0d1931e52029c0968ed908c635ac79b8f3d08a605cc31484610ad616a4019853b247208bc4c0808c9ad700cc93a89818f5a1e94797412d814e04b475081651ad6396c4c0885b1e763cdc6b7c56d08c135ae75080b502ca16a48c98f291ad635bc2318629131608bc2f58f3d0c2a48e479590cc931700cc996808c825b029c8c98f2921963cdc2c8812d1cb6118c851898b0b9e474a851d3d10bd63cf24c5c033011a4b0c3d680c9265104b60b48d711ada428c9898f00814f464c794803307da3a64411814d132a1e9c0468069014e3a840a790cb1db23cdc2c891931e52432c79b8d711ada118c13f8f012146396c9e886411e79029e8c98f2900660fb441187a700d2265404688191efa3a640a68d711ada442479d846108c615b413f8f371e02029c72d812d012e3b640bd898aa213464c794803307da208c4ca910927c63cda884d1931e52442401983ed02063a640a688190afe140c9178ed9025a396c0ca81b8825b3df404b812d0f194fc612a8950a7df106c9f6c241202139ee22383e31cf5402620d9008952f033c54b53eb8c5e118a9f3c4630f5620ea8c9d3e7043a464c79e93e9882608ec8de53e7883e41142da84150b82292a9f2c02f203e41349a350f98a2602a487c93c0a3d7105486d51938b7647ac9ed84150096114403090e91d4200c4034820d090a464a874c04321d14f8e86381571db24f86287922ea3d7105402591eaa7bf14240b490a8a7bb3df47cb53db883e465a99dc4f50a55458632b8476a23f11448b041839032208c7e38f7d0f4e20f404c806904f2118a0a0c141223d041e024854527a63b647948033020e1e8c40d83eb22d2124c750816502364cea083c0490132025c0c1839f1e5200cc6b58d6f00d2019c18481f30aba1f149ec8823132a49ec08353d9a2d2041a9ebc40f252d4f5620f894aa7a7024c47a8096a7a3114c43681690a121edc40d90a90b223ca429d849326a94f3e22a8478a79b166c23d53cb829a42a29e4c41108054f1e20a8402a78b190482f479b80aa42d43cd937ca7870dc489f53c1816a050a9dfc165021e06242cd81b8a77b1cdc46a83a907151bf636a86fc821b153408653bb8d6e03748f241b181b206c29dcc88d0d913f867f08896901f203c39553b781fe06829dac59b08f14ece3d8808c8f330cec1d5829a8577204c3cc82baa76305d49d6533d8d2e4cf29d7c6d5119123d672d81811e7520461cc83bf91ea20441df488b9f5a08a216dc855111507c60f882daa75b1c4429f499b802200844cd51d3805e01248e98068a74316a474c5391862a0b3a9bcc155064a2026048836910121eba950c6550e1e186219bc44308661e7a032c7a500c906c604381b1066e05e27d9c7190c31241e0ba89069edf08cc7b7433781b2110c219831302ea0b3c19b86b70a7130de0ae90048f370ec495045df80761e6a235cc370bbe3c243148fb308ae11542358e631e9a09647cc80510f761ee443f88290c4a101c2a58a0f1ffe29a29bbc72f032e15927d9d3911c1a) (ReplayFast.packedGroup 6 0x16a4825881b0c36022c1f5844100dd477e66386550cae18a410a871908a6477c21b843908b2186c2d4927d1b36364420687291d32053429f854121061354529527d806e417c20593fea3bf01546638657042a1c6415282a9055600dc0528fbb049e0a446778c6b045a1f943d8808b029a0e3c8ef82c301ee426a677c24f08a60aa41558cef0c3616a411687e5283213cc3df4cef849e18a4229841705520aac220822d0fc61f947e387b1107e21ec2b58466998f085438c845305520aac30c8615088216a4a0c822d049e086414e4215a1b200dc10a8cc719de195c93e8cb5197a058483093b2a4fb444c8999427086e49f4991cd0d22ee338a93ed113226600dc9d984171076412c40d808b07d605842498d0324be3362677ccc72226085486c8cef196a329c0b0922b23c3011c4a64cef998e444c10a927d006e509c21c84570c2e16a48f093e2998f4e0410ad27d21b2504c88982150cae33bc6538cc70b525092677d27d2826085432b9113226600dca10843919de186c2d4940107a2059c0c5916b824606da677c4590cae0a9c991916b19c633bc9d99379a1c220e28b5c055007645aa991cd1921c220e49de516b886e10d4042816b016a00ac0a485a506de288210ad37921b2444c6539133195602d463082a5264616a4663940d1c0a4efc10a4cc7a26632ac01b916b197a143c20b8cc707da24a46b75323a1b2185491c9322a6f3508421c93790c315086a10942b884a3fcaa09c2a90556504c32b8d89276620ec3f08219045a093c1e88298a8274364661927d006e50ac21c84572826185aa15d0d91986015415482ab1f76093c11687e5107e4ecc6c48ff308f2138c8ef527da1b210ac93e9381284e32d401b81612853022c3d887e527f9509e89982a9055600dc02a80a51f76093c11687e50f62023411b818b1a054e0601b94051aad49f6226842b21b249f430293812226508465394258432508e16481e6a84344cc15482ab00aa02947dd824f045a1f9441f818b277b4ecc686538188560aa4155941b1986015420b92551f7620ec1279416a4fb49f430a937984324dda991d1132266329c655816b016a05241b79322a6ef0aa415382a326b70db41bc8a18a4fb4364226842f085600dc2d4935b226645ac02a80a5031650028b5d1331ca60a946308ca7195605ac05a814924fa0cb4849916aa6b74f4ca0d48118e822042977c23726f10aee1a382ba872b090c9ad430386060e52841c8bf27790566118815895732ae4977469989fa1a62450c14f114125ae0179082861b0c344b55251883a4942824c051209123ee31888faa6cf193c9c053018b164dda963c0392601264e1218992a58b4b14963527d807649f28dec415237902c615680b0a1d700e4875535d807a4d9a96ac69726b9161e22a85868db3165c96a439d873a1b62881c50b2205507e21c8618a83b21dc311541b889a114c6c45419806e1f8c3f28fc70f620fc4939806f829a01baa0bc7e10459505615482ab045531961528c6526c1504e6c494118b524f4aa07d3ff08c53ece2298fb2a81b0f44151540b8c9e4c1a850d0a103cd502684881c0a80f1034201540585520aac11b9403a6de0232a00d3d31a194ffe49483eca6df4dbc3d853fd85520aac11b822aa1b300dc86c51a782da469a86cc2ad05560144206800d21b14fee2c6847aa7f311542c4810691e323c409953f7882e4a9a9fac50902d214fa800c037055a0a9c8009272a7e708cc96153e399c64f4e20b93d187da24a492a53b3882e49529b9c78f0f714a162b79284a6d7166c81553298ade4a7296fc165031a4f041d181baa59b0f3c0e0513382ae49d447891328d6700ec2ef811702ca1acc8489372a54b0b24072525f8076045c8765133855a0aa4899522b855a0aac01b922b24e5494e0c683c7037916862d08f66a45f107c82d52078b22048c4b951f3889e12d47db91e78a0a141c979516b816a052486683ad0076045c9b6916aa22700dc15682a724f6125488951c380824daa729c0371ca649ea8b0c641259944d608b92bea2270574800d0010f5921ee9aa887b24e5433e3f293b29f3b108492f4f3d80964b7a79dc41326953cde225858d253d3cc628191e69e5314240b785409c0b059c196818d02851ace359807b219e01f2359c05900ae3dec10a808086e70db41b981b68d4f063c28781670289029e3538f310d66029c7028d711e523b66210844926293a8627a92ac8d67029c70281231f3a3a843538f31014e381479e8f371db23cec27a8d711e52108492f803f20a21acc249807b0102015c48291130a4e15ac277849d0989444e79e8f3710a7214c4ca927a9f3b1a9c79880a71c0a35c4794844922193b663538f31014e38146b88f290842497c01f814d02ba055c7508ed9022e02d404081db01c13cf66b88f9d1e51396e2bd84789ae31a9c79880a71c0a10940538e051ae2396c02a86a71e6248a479d92811db213f485a817b08ae00dc2ef8fe51d423cdc24a815d1106444c7bc85ad10963cf4293844d0ad64a7a7f9c44d22c135c63538f31014e38142128d709f0f01448f94d71881a029c7028d71007a01f47de8a4a9e0300f47c34d7180a21034007801d236a3c0489a840d006e029c70283ed0b5216b410c91c31e7935b69ee87a890e342d4952937c901b013c87846a788221a9c3cbc83b24a9))))) (q (q (q (ReplayFast.packedGroup 6 0x16e42d988092836362438c817520aa0d9c2a0480998d60a9489991131a1a338c8bb86f98a2645ea335c0550bbd199e20b809f0b52199c16bc03705ae0fb2333c09f0b5200dc3338175082e1c6422983ed1f8e20f423184610c5215ac7d984410a7d199e0378c67013e0a946678cd322ee144c1b4c51126c1061e2d4806f082e00dc1f68823132a061a1b3c49307e20b5e0279184813f34fc04f806f045a0b543d887e518be0aac7c742d580de00dc0c3422d88a600dc693822d19fa0554a14422d825205a42848c6d02b6211c800418798be023204fcd3f00de027c699821d1b12202489991130dde34346718cab22ed027e69f809f0c5201bc01b8c6f030e44cc1168d03047a0234825883b277908b68898629031608b466c823d02c2202491586ef008e03f40558983049e254463a422d831600dc8bb816527c202d421b842f0882260c30d86ef10123574642856d083208b44944187a1b20b5c156866b05aa199c15482a70bd200dc6ab823d011a1ec43d4880b1ef232546898155026604e41b4836709fa0ee40c386f910aa1f6a64ac03705560ab46ab823d011a1ea43c580470f62202c31482a9054e062c6c88ce902b60da437780fd130602ac8058c949b23062c01b82ab055a355c11e808d0f521e2c023917702ca10dc2178441278202ac89f861a98df00dc6938d39199e334c0b093e118de022a69fcd3f08a61c640ba861b08822432494c3eb08cf24a42334d3f9a7e01bc65a8cd399a6444c69c4d3f82e2010416481ed19f3009c08d92be999f33f48998d38996b0aa4155803704664dbc8c24cab885e323e220861a98df412c69f8c699076119204fc09f18d1202615482a7006e2022636ccfd22ee334a404c23d02c22022634c06f05520aac01b940318bf08cc11b8d26813f185491c8719013e362489991132645027e30a870f247201bc63491332226027c6918c5f19f9027e38782a702ce062c8bb814719a633e41b78651013d31a630a870f0e3234e46d28c5f8ca208cc15482a716b60dbc5b1409f84662d6a037c09f21b201bc518ccb5006e50124b0c0b502ca08b6249811b234101be04f90d900de31bc01b822d0cae32f49d9883b1072412c40d808b26ae0534249878d09e6146466184530e321502116c06f21b2027c637841b055a0aac01b822d0b520fb440c804b0f1508b6116844d21b2027c0378c6f0836318415282a70c2a185c38a87190e1e46ec6618ccf2266444c3198cab194e02f40b582c900822f3495f84dd01d108b686c809f006e32f411694110c2908b686c8cbd054e1c643878cc3199e444c3258ca70592288a04fc22d013e195c4b08d910caa18a43f193be92c308b404f86571b22093c15482ab2766505c41d47e388b20654054422d845a0a9c1e882991f7a1f8c6368a31075a02a405180fd06de49aa3f1c03700de08b41e882990412317c10b8211054a0bdc02d8191014508b604f86550cae01bc147825f04c2093c4b085a9055a0aa41558037045a1f8c3c791df0096323a4b0c2a50552079c3c982c3099e25845178d9b13b525861b780fd014a02840c58679067522de16181e681fb10ac21c861a813f027c45b829d053e0c5c07e842b0872454430c81db12c20e8c417496185520a9c50c40fd855a0a94155803701523eec1d380fd008e017417b878f18d122de04f82a504be09844b08fb922460a8c1eb88b714614d6e04282f70142016c0598435005522de41788b694630aa4518512392c23ee489148b7916e0cd2891c2a718db076c510496184c2097c04f82a500de00dc30a915112c20a8c1eb80a10cf6504a4b0c61522a2097c130821704120a94a0994010cf6252245bc6790dd2252417b861900b625821b9c38702ce0cea050c9492245027e94d8c6d0b520aa41558037049e027c22b8ff308120fb441087e50459027ea06806f054a31b412f8261010a0aa415380370412076c10b88b71432027ca008c5f085610e405082f70c323dac07a8372813f098412f8085013e4ff2636c2a500de00dc91c861526ee1c54387935b04120a7c12f8261042e4544a0093e318da11347f993ff020d31b601b8c6ca8030a94a0080a498db08241528c6d1291504e154825f04c2170c4178a30a803016c62f82f6a7fb0a9c0ed8217116e4ff407c8f6aa7ff135462f91b905ee03e42484c5f9f22317a9adc2a9054e4d6a9fec2a505ee317c9288c6aa7c71b1407f82f698d31f8c9fe8c6898db317c6358c6d0c724d42677c4530e3205d449b4cc78c6608563948c5480df43640378cc7196a085432b8cef1979085686c8cc7042a114c10c93e3197a0a7493184390c2e18647dc870d14fa18cc66753e3998e43640378cb519df4ecc41d87e127f9331e66384572855331e0378cc70c52195467784591b224efe9d9883b107e1f8443f93fd014e4cc46ae53818e522822677ccc70caa0154037821505520a9c0528fbb07620a3c6c88cef0e0623ac4178a2f1432276c2678d9b8ba628d26c8c037280a0872663c21508a6331c21c84590c2e18642d487030e1a1cc48ef8d9b1b2218cc3948a88a3bf18d493e4cc7842a01bc02a82a9054e02947dd83b1049e331c3868977105e28e450c8a33099e28d431a87451b35331e22982a90556186430a84410b525064116406f842a114c86c80370e32331c32b91df197a4ecc20b93d31076) (ReplayFast.packedGroup 6 0x25caa4ac6592685524e3158fcaa9230914681548f8ef20702a46cdc302c236f2a45c62f0be1522612e83f4a90f1be40a554858926520e93b8462a90305ec04e547f85c209b2a3ec14d02f606f27eec1171fb951ee12282a2872b05841ca5479a49a06ea88dc17b223502560bd824f012951de0bd81baa8eb0c940aa888b22bd51ce825881b10f5237625488dca8e314240b7853ea8df00ec3cd4da585923692819c44b0b1a40ca8eac44b0af64752a36c14f011551ae3178c6ca8d302442d48790a8cf053c44d915ea8cb05dc29e4fa78c563e9a27fc4f909fd518e2d69462a0eb00dc83a5463806e18aca1cc40d10d142bea1c90af1e2208eca1c90af110a3c42a30c59d0f09366e0b48d9aa8bf0f540b381baa8bb1644255853ca8b70e8c1b6882ea8b305cc29e545782d214246675413823612aca09545582ba1bc44aa54539dca43047a950afa89642bca1c8e15239f00dc47a50afa39e00dca158409215d473ea1c91c71eb236646cb812300aa197c31b803d024201e47de82131292028c580824f239d514688987b0910b16b42068884a89f0f940e3802aa89b0abc073544b806e51269a38dfd9bfa1ec227dc4fb0f192ba62e98ae8a873105ca1c54478b2206e242fc6ef1fc51cae395885f0ae9510e08f9072a6b708ec9ad5439a87250f484e8df72447488c01b9443288b0fb4a20d4411031510e0258f2f0f4251064128f3aa87f05d429e543d8c9e4e8e01b93a2a8770c3c17b54398246015401e80790cbe3ef48d05437825e20eaa1ac03722c150ce25e83fea30300dc93e84630b5220ec8c081e8a86300dca17d185122a502a9d1d3a308c550b627e90e2a85700f44215429864a499a9b7c89b26dd509e4ac81bca84b0f5426e81c0a843029400d80e1061e06da293c4f9092a054c29349998b3a2662a0fc6c50d82158aa0dc1d301c950668a78078a82f13540e054158ffa21daa09c17301c5501608d92a582e24a92a01cc5f1add1dae3b58976a803062c94c413ba7760b3c358853c824300f4090813aa7ff0e941ef53fd8d7e13ba9fbc3a504c94f8e0c98191229d4efe377853ca77b009c95f538187521cda9bbc06700d2040c104930ea697127c9a55073895641ca9b7c8191f554d6e3208fcaa69b1ba419c534b816e440a990c1c70b4d19b610481ea88ff11fc3369320a64709541188286a5f303a401381eca22b08344eb49978c86265a08ec11d222942be2d6863107da41ec434882104e242ba8f8c2ef23e14a1e2b385f6a3ef21ac0028fad23ed491e05c802aa4370abc15981eaa3cb138c26e8538a3b316b42fb51cf84ca0ecc871855518a9468631a8a7ca32b174c542517b855e0acc33b86890b7e07aa088c03b022202cc071514f8436084c17b513382d60522139c27d04e62c32891c0f705ed445616392be932f16b411a8997000a41ea889c87f1b21265e900899723ed43661d58264a137009c0f2507385924be2805c23f207508b622c819d045a052a800c2350be137f62b392008c4709543114da5816a05ac95f4d9b8a12051a6c8c2550c411c5e6b8853b0e2e41526b8c53f0a7a12a482a4d578a12476269fc08500aa00f44ab4d3984c202a41d3829e9a67078c8e74d238026465268cc2af056607b2689cfa30121067e02d819e9a1b13e40ab85289a070b240b88cfd87a20e3a671c42f0882186266cc04119b2079c93581ed0422085c64a82b30141336615782c7229e0bcc669c05d2135333e0c581469987114c30a934d0c3532f624a928722d132d60aa815b1b9532c60c5850902d23f5c0a3801b192a4452653c03702aa0c949b78090992b09840c980a2990b13e427a8de68f9b45a43e6912098eb15b42b98e2098df092438c8614901b20348b44c6da436118a635c2491f65319e2298dfc98cb114c30984410a713186215941e98bf012c8974a3182060824036495183ce49ac1478fba91e3106c70948b78f52211e412934a9013085c45b478f89f213d477342d58a5a0fa423042ad855e0ac41c642a7856a0ac40a4409f883201040f381ed0412009c95f80e90206124c03690b126ad01be037822f006e02343d887e5282901be86c809f1462436404f8c61054a0a9c66184530e3205d40378cbd0b2a14fc22092d080df027c86c82a719861c640ba803700de4fdc046406f813e4364037823319610a9e86c809f00de32c41539113108e329a155c16903163f5c116c01b014904ee10d8078813f027c22b82d524c6194c037813b045a0ab41548037055648a4052817b0316064c39b878f101208f40aa88f1011920260378d5d18be4e046b8478f9a06348c68c823d27010b56037809f08ae04ec65a8808855704ec15682ab006e011c3c787ad05a920266938d39199e05840c59247245504ee04f844d08ae0ab415482ab006e20242ca871902ea3f9429e853f0812124c244844109e6142428383eb0c3620647bc878b008e02940bd813b18c924a620488558b364a7a423c2c9046627ca404c06f013e115c65a880890170cec1d58fba90130a946338ccf19a6059c0c580b5014a3814007801d00ba4d6c44a83cf036d0d9e38c844d02de14242c6853e830f02d40b58041059203a204fc06f006e027c2d48367030e34cc10e823d011a1eb47e39072830f0d9c0c3809e8ccf1ad408d91e486cf027c2d4806f054a00dc3338d3318d6)) (q (ReplayFast.packedGroup 6 0xdc04587a91d3216bc2d585a9045e027c02080c1213a01248e98209041e082c0f481c30f1608dc01b808b0f5a1e9476880ed009248ac7e387a91ef223446b38f3501624f62813d09d204e49dc70d81611c0549de0a68041213a00dc02482371e6a055c08d859b1dae4824876509990364262813d02704394696293897d045e027c02081732a66112c08d84ab26d624d4a0990ed0f920f1c05981a092fb08bc04f8041213a00dc8d2814d12fa4ba40ab81611dae046c05a93e101c63ce424992771add4ba684e82371e69469684e80371d32022c3d6904b0f4a20ec23185cf258254a24bec22f013e010484e8037023612ac8db92e9095605cc08d80e528ba1ac42c883e712fa52f4a5185bf28ee1a041ee871c92fb082484a92ec813f42741f3817107a24e1c7e682090422027c4be89351c2a3d548e9815702363694774497d82e20f4416483852976427401b950110461e9ca7c8ca11c2a16540de8973075a225204fc3e702e24e1c16483d1213a00dca47809f1c36046c6d280e512fa37a204fd477234a027aa47c11b20e549f622585090f3f12ac3cf4d0382e25452293d09d0a4e39c41178d031b8e533c80b85a905923a640b08e589a0742742938e71045e340ca908041213a333466583e702e20f441648fcd070a0824108927d0b5207b401392bf053e0eac44a527d806e0fb474c882302ae1e9c71f94f100d9340e84e8527045e54840b883d11a060b2493e89351cd549f61f3809f11fa046ca474527a13a333466581730a4e086483e4527a13a54840b9909d1b8e149c8d48e6b045e340c1648711013e39e42d4864b24f94e1e10c8fcc8a4f42742938e6b2a4205cca8a45278c5212ac84e952124fa16a4a7e40d1a2d2207c7d087c3092a1f34057852702f64e1c068554187da0fac661c5a90926330aa9fc17507a2092438c838f18de076ca06526fa4de080417b553d8b36041aa9dc70d0b2e3192a9cc237014d54de14d8f8985c23e229d0c4530c2a338c9d0853e9c4f08dc713553593f20a5451d5533846e08724c5ccf11d6233d44c55531aa5a432ca97c15b1e6954b674f81611d6d54ae6ec90cb1c3554a611b8e02aa4f08840065525a13a548e11b8e9ea8ef012440c88231f8e3df43d3883d28ed548611b8e58aa3f195ca8ec59b2967109423d54ab920a13c26b5c4550af635aa7c4c2df04d907ce18480490fea025c0f98f88a49702d40b2814898eb31d470c85711c3948468dc80b72495476e17a826ca35312aca5547c98a0605cc8ed47c7806e058468984fe8e4305c41e881c089ff1bd44ce4405880a13b224cc70d0b2e1e12241c24924210ca6220854082ff045c8d44137807652ca058c4830f8a1f1c2ae80b10f921c840bf84ff065204dc24c4f8981de0e7c7c4551b982a1d645f753a1829a4e82821c57b2085546605a951782ca0382a8ac3d11269492e91c924aa8130dbc0745371823e369283ec117007601e4a04811700764dc483e55138f6e3df440d883907d6147c230446788ce0fb24bec15712f953e601b94f904124b02a3bced108c2025c081856b28ed544638c84530c3534362b987af1f423432a87c24f04120a6aa86c63908c54a7627e818125392cd659a8b390e9a2c72a85c71919854e7610c939ca9470fb41f585a9092645d2a26c2b5289951a6122803707ce3f34a51814d28d105ae0b590cca91300dca44550987a60a8aa83c2af05660792780c4251e014e76212939caa0b109498a55039076118a820d041045954061f683eb0b52124ca7e54ff8cb24162a7ec041048a0b240bb92f8a9f750ec0734e5b8896396aa1dc2af287553e601b94a30592470c2d4802707da4afc41181030f4e3b427e6c0410592528c8e18027038e3f34074416f848a05bc6918fd6880b12f420254f7904a1ea2a7ac15529e70c94099c22b001604caa78c1031b4953be0c5814aa9db059c0db54eb904a49e2a74c16102aa3b92a72d4e50555539e870816122bd53962158cb0a1ff062c0b390fea9c70f7432c829ea9c313f40aa9358a95b1bcca564809848a202291fc7e304c216140ca941f2452017422c811501420f5c91f54df909626724b1c3d112c5013e878804f21d530ce37891d897fb30cc627876117f9487637791d9a43a4762a6ec41b1c2d536e122829aa9b34a1c3d854d7803a005403d442988523e8429554d589fa45248d954d38d061c6a8e0c2190f264702a68c4930dde52fa04ac97f0f521eb47be87a50129443e8879168926f0f442ca81bd08960e2ca3883ad0b2a112c07b81bd126e0682a67c2190f26253249ac59b1269405e02081170432405c3e054cd8b2a112c29f54cb8c5617baa64d4b7014d02560248ed112e2040c10481b7012a0a62918c0492461531e71d814f1c55531683293eaa96b0b24a5a54c38b52124c69181e7297e0dbc0a454c1804e005407454bf8b2250faa5ec17322e948262499209213152ee15782b1070952e62318841013552de0ad81611d7152d69de91c2a95f18b4a5754b382e641f2a58c58908f552be379815b12a952b631685f2a95716549318173214d52a60ad8090a94f091410e54a592fe413476854a3848a508aa50c49321d951ee1e8947aa93f16a47d4549d829a0242a4dc6bf0d821e1a83dc5ad047641eaa4cc40d2139487601b921c81ef070407b81bca92f52542cf86d909ba) (q (ReplayFast.packedGroup 6 0x55661e98722aaaf091caa755558e1e0e1aaa9c2372911554612392eaaa9f0acc15785bb03d94bae10c92eaa4070abc15a9202924300d4490554b8956552a116c50f0459553602a94b8aa9700ec08f944caa93011c01555478476351250fca2d143e0cfc51e42a78a120a9a6c1c037046e024465387a900163de46c154e7846e539aaa2c45323721c4c30a4fa7806e02443d885671f4d44ce05a8331226552b612194aca64b2254992546b805e51aaaa1d0df107154c64ca808eaa5f3ef49c585a503d144f689e882aaa5b53f4045552b816e03a2a94c5bb08a243a20f7c02f0592010402581ef00ce08240818fb59f6a470aa93c62b0be554962f2833aa0ff44ec9e35067a0ce208a09dc3130275259e022907e8af310e42bc84c312cd4ba697487acaa031954a8052358caa48d279ec83b107a412c40d87a5218e4d5c0648f3caa4702f48815245911a1f722f7c44f12ea011498885a90b6a17bc82a9244aa4308eca3555138e1a319291ac58f0e1a114c63292350c25409e2299026aa1316a463255018e1a1852a7ec7a9104a4f1e02593c6a9f321fc99854f189f247ae02591eaa2db168c2f348798c4221dc43c87e1105245b2a76d1bb2a21533e05a90c4a987541c123917aa97b0c8ca2b54bb807e108c42154b987c200fc4ab50cfa19e089a3e8c7d1110552962a5861ea92f05ec8605477884a1e6a42ec7d710b951a60ed838ea8231ec43d487e5104a45b28d7c439085646ba9ecc03f08421e6a8b6d16d044d178620885e0a73b104483453978d061c729c3ccf719e60bda0cfc459033d4be62d49150a5d700f4a8352e99f8e0fc293fc14f1da549de212946ea467109479b522baa5a0574a97520b831653b287dc1230b3a43ea904c6c509d946961ee85970381236e46d815502c23a028b5c72914e1330e01b904b1036022c1f683eb029a330a83ec24920f944f643f861ea14318d46364145829605140b38334a0fb1954a8450278e3251c280bc63326613fde38894709e031c1c9cb436d86da052275dc6791fed359e38e86730bcd33d693f808c999b05c416483848947128c05b80e281db0b240764cb5a58a308a4c5c9b9135a1d344df490388a6240a43dccb51bbe053c6e740ed808203b2107c5a5214102c60b8871928b9025604a80b12911027e04f815502c23bba04fced702ae3cd204ac0b1213a21ec10780951ce220349ce8e30812b21ec107909d012a39640588037013e38c40ad80910f52209420180471e01027e04f820fa13a02c401b8e6b011a412c41d93b281d716bc691409fa13a025472c80b1006e112c04f8e3f02aa02443d487ad11363f1c73a83eb09261f2204fc1730b2a14246ab9253105e533204ac0b1012a0864a3480eb006e0864a3d862918da4274758880d240e3d5204acd670162427401b8095013e203470d94a519ea0324961409f8162359c04f8d0308ba0f4484e8dd9199a33d204ac0b11ace027c68183d1048a427401b81750896165404a8dd9041e405a0b7c20b1031027e122909d006e023404f87ad0f4a3f1c1f6898b02de2034a958f5500923cbc636416f99ea05d484e8245013e262c9618037029e0324a528e1502de37a24c5c98b1bb1359e84e80b110f60864a348e31101a481c738487ba13a02c4975457ba3fe150a107c5090a0637a4a6a8e1e81d7109483740c5889635ac2bd87a9103221ea058c0c501623a642d4822f238102c610780c50162427401b814d1d76432c0ad814f1ace03ac10e8f351dae112c2ca8509202f14ec0288493227a100a075c0c5041e08640754d67a19608bc84e803d0432541c6b38f351ad246aa75dd09d0432548c075c05112c6093c0754d6784320f444b1947b049e18a4a5c817b22d50316058820f006e03146784cf5806e33c6045897d8f52082e4128542818b08bc84e8037029a03146ec952b1942327c0ad814f1c0637a41e885090a4e4db42d7816f1c2a165422581bd12c614ec0bd824f0926482c04d416fa13a327c65085270a124db42d78037041614241f694c307d5031684e816f018a54c4024814d213a00dca92815b029e087476b85950896142449bd2090a75031684e9523029a00dc0ad80c51f8e51dc41e83dd08c6192c05340c5818a0faa0b7c14d213a00dc1e8816f12fa333486589371ea933360a6909d006e3ac449bc59b126d25f60a683d1006e164449bd39b038105be1e8814d213a00dca3b83eb018a33c467a816f1d6e544c28f8461246620f40f987a52581031602480c482df00dc1e8947707d6124c36c83ed0b52012484e8ebf0c964e142318209107220f47be87a5012e3b440bd810302de06ec742857f03023aea107d09d041e548484e80b11c62432c73888d10b22124c74c85a907a205d440486d9297e081c73c89ad136a1d844dd420fa13a02c471890cb1ce208bc01b814d02b6053c72c8e3f07a21424293820f1cd624dc2ca9497089607040de89771cf214ec0c78e750e521374529420fa822083a2d7c21704220bda107c5270a124db46668ccb045e202417b8211041d149e0c6832d1b35083e2c8850903ce348c0a4836f287e124c1f5820b9f8e20f49d940c5818a032449e8ed12a4e1e8a076c3ed07d616a424992f88163010411783e701620864a6790172a0e16a41668e990b7e053433d907c816308bc293809f213a25f48d290272a52) (ReplayFast.packedGroup 6 0x44ca9a0c41f268144860c091211eee47ea899c4af20a1418e3dc88290f4a1edc40d840f27ae4d548318ed09e53144c89948ff806a23fa0bbc1771e513fd63868ff4a63f090c0ad8946a49f0904901c25307e946fe2d48614a32700dc27c9188a31b12d43e451898f1a1ea44ee50d980ba4364054500b8c62402a8c0c455269144e60c79298959b06742b24ac7849e222a562c157218d1fde017809082ef05dc05a94091aad0afe15f81630fb21fda160c2ff019a0b0255cc5bb1f392ad655a8ab9159a2b141a08ac6959b0d4c1a38acca18b431489c8bf70e9a311289cc74b0ec63032862c75f0eba1d145fd41ed80820b240f650a18bc6169a810c3dd014d3e7e0258419225e502a79dc23b2911343622b94fe99b73eec1d880a4998b00f48df807e98c716ec02281e893bb055c045492582aa08f404840fb891a03ec05f486f8b1e4eb241ac45708f1178621793b4860727a44ee827b13b10aee9278f3a854b1044029c2251952331402982a518e208eca3542a5a5d608bc43c4053998a0894a4c8cbb008a0f846318ca9054a0acc15782b5057608ec39d83dd28d631c49758219048a07ac65b85a90be221ac43788731f5a209441a89950bc2100c00480470002014c115802b211a0c0c1a48924998b32a4112823b04ba559a654c64104490aee1129499055e0ad465d8cd10c8a0aec65b86f319b6056c0b08ca925c6331266dc2251fc621cc4ca87e7047625548638005006a31c41158ca9064a0b5465642bb844a17a4342867705620abc1e882bb048a05d438d838682630014098822a97bf412c11d808f029a43124d4c05505d20b9c69f8265086a3eea452cbdf04464352391c17302361c8a3e7c7cf02690b5601d82d48777229411542d5855e0ad408b9516844b104416a83bb044a0ac41578cdb045e08cc11b8d2f1a9e55444d483d11f3e322c6bb8387231a05340b3802f0dde361c0458d0d1a11336e16a83bb044a336a6d3c2af056a233266dccdb1a5e4c4c31e883b18da1f846acc0051f1d336eaa88c8b005e4282391c4ab01c90b561dd87232042105c6ac90cb05aa0acc157824703da010466d82371b4d35661dd87232042105c16a803705660abc89c8d59054e341412381ed0082495498f8cdaa27308dc85cc4171b4f00dc8504cfba0961e5a16ac417006e3e7c0a6808b209620ec0b8824905620abc1e883870dde26a48c682d52a1a369a16ac03701161eb47e383ed209620ec3d78fa121960b542b98cfaa0430eec39182250b5200dcaa892db27a13e7e15882af07a209241c249a9849255a2462c50f05620ad4ab647239352193c15883bb0e4626a431482af1902106401990b90c9635242ce90211f3e231466a92c32196124ca898d3aa1730ba416e821e918b0acc157822f046e07b469480412ad22312810c5a907da208c4ca808d045e08dc694870f07aa0e1a59fc719287d26a63918b3f13513e7e15982af008207aa59fc2e905ba087c20b82b3008246024d4c723077626a420b8b3f19aa432c69d8c6d045e08dcab48d28967f105c9d14a1b849655a24d4c033007231da391c03d0e450a9e0b482a68e471c8c34482e9286232cc69f85c3118d1c8e15782b50e46045c070944d029a124c20b88d08e470eec39182b3055e092cab481ed0b52105c01b83ed1f8e20f4a0588c599aa432c69d4723882e00dc3918cd5115f08ccab947238e4622bc81092c6915f464c6944723807233c40ad82531a510eee22e82251b02494464f83272ab608946c0845d24a2327c1938ccb1a8a094c1dd90b928150eee1198d44864f451485742bb85620abc1e882450709089645788c5044a351412982bb193e012404c87b7209644e46a242bb918a0c9c15d8cf2864f22bc46282251a8a094c0498b3f006a4622112c8c5115e024c02283e105d20acc17582af056a089445a802b00be0c9c68f83bb13520a9c6d0815d1f3e33ca1ddc2af05622864342867702ce05a46b28da10e4628941a286f514360f746d94327918a0abc158822514320ba417588af012601141f082b3056a22d4015805f2a924baa112c8af012601141f082e905660bac15a82250056017c46292eb045e22bc17482e705ba0bac15d9387229a483a15dc045022e480a112c8af118a014413780930562021c45c8d1f064a0c9c6b283d111760bec1dd95551162088c15d8225167e00d40579372aaab231415888b9010e347caa4c325048a3592462c045118a52e617482dd2a9e55c4123821e918b0114462518d85620abc124955493cf17644f348af808a555caaf8ccb115e31c4462c68905d2465cab880730b862314a5c48af883a018465983e105d20b7415982b52aea087c10688af2a924632aafc0452abe558aabac22f2a9d55ce3278c6caae30acc15785bb03d5557e159954d05d20b7415785bb2abd558e022954d193e558cab7c22f2379558e17482dd0566558aaabc04505660abcab791452aae327c8de822f03ca082431a937eaadf0114aab8ccaaadb063c0a5556b85620ad40c58167028555a615882af0e3205d41c647df9f1e09543ef82849d4315b4750554d810a553285cc83b1072412c7be90b8aacf496c0008c6caacb1a74408c81105794a9e01b8e99011a05349535563855e087c0f253518c9e08349a855619436289c1a58a42aabf087c0f5555d90764f12aadc40b0129)))) (q (q (ReplayFast.packedGroup 6 0x33669e394f910550ed67db821d076a115c6b490631dfe45147018e591aca102420f8f2700964f1c413882d2096206c3d3806724e602349aa83ed019208bc2d48cd91d3d146628c87fc9e6b1e947e38f2f07d935967db821d076a418c77f8f371e6a45147018d650b3648fc94f949507e61124053856f1e4e106c5245063876a3edc10e90631f6e08741da93d50b364a7c22491cf1e4d4f567db821d083e109479391cf1c054d263718446a0c7380c80fd34926f93066a8d8c189daf112494f4e599f6e087401980311e4e3f4474f43b59f6e08741da841f1e4e109470180330812025477f901f0f46412c9ea4cb988360252506c41b21950ed67db821d076a112c79a84491e4e10bc2158e5927ba3bfc65c83f3081a432c74f8ed71c064d2412c8a0c9daf3edc10e859b006e418c8fd930302f6223c76b4cb99f6e08742cd8cb8a8c31ea49394cb99e6a1034865935319721ea4a3053dd9f6e08741da844927b90ed672c83b529ed5186a3092731e4d51867db821d1fa2416ca3054f79dfe3edc10e91b51e4e3f4474f905b1e6a53ae4c3927aa8c33a7c93d8f34876b3edc10e83b5262a0fca1dacfb7043a0ed47018415260a292c793938b20894f769828f26876b3edc10e859b1f6e08742a2847b0cb2029c39493051e4e3e74838938b1e6a15bc1da8c3aa60b103404a522b892644a28c1c049225144ce562904b107610746b74fb79f6e10448568e0322663c9ca5d8e59084625f4047906f1e6542b6209896a9f6f44cc79391831c0641c4856809e83f701540c581fb22ed06ae2848043096a4c147db81ab21d9460e017806122663c9c22e90ad1dae027c0a7844f1d3e252c9a88484a15b0534856922b229b010c08d84af21d944ce22e91831c06453420c80951aca44cc91f83f2a267460c701841922663cd49bcd3791add44ce2c891831c0610648998461107211748a680951ad2359491d889b1dad44ce22e91831c06453420c80951ad235942b5923d22663a7a897d12f24c94f56799808ca68305ec94c518388ba0c9c20b80951dfe00dc3278f3318d9453677f821d215e3964a05804927ba20e2899c21d0066104c6b48d651e7a499447f8ed7226602547cf8efea26748ec85748ff882613f4a3688ff0f521534a75509984a606048fa504f87b6460a65cce9f27c2027a65bccb9196e16f2799c23b04663bfa77ec0011f2d395e9f08ece9ac70f74a3043f387e6087431a8d6307e6104410e4d6387e608742318839104a358c7998efd228a150c72b4f39806e102c6364f3387e60874792c63d20be444c41f484f87da213c2944ed58caa1c346718ff49913118c6448ed09c0300bc9a38649209620ec0414d639c020fcc928821c9abf0f7414c4961805e4d423efc6370fbd14b624a852c87e70fcc11983f312c2455c70049619ac6357c76a8f2527b2395c2108961215616a41f98ab91e7230861208f8d04b230844354ed5884a25841f993490b364a7c72b8259081a283274ec4390c2525861f98449089a3c94a258f3887e70fcc77e4937a29a022a1f9c3f308ae3b521f9c9371d3a395c1f98f3300a23f4479294991e72195ca8e8961280e53dc9394fd1808644ca76ac59b020e3ce4a4c8f251aaf11249a04937926e3c9401a83f31e6605742cd841f08f652543148657014e3ce439286f112aa08bc022952f150124de1f98f3329323ce432b859b08f6102486543f387e63a7449b8ed51fa238040a785950896358c6af8d571e4a4f6421090ab1cae11ec2d48f6f0c52401477e86571e71355e7e88e0107ce413c6ab8efca09f0fcc74e8035126e3b540a7859508963dbc11982551cae024494f84092821354e44487b51aa53f461f98e9d006224dc76a814f2a590fce6b18d5f209e395c93b8e01209e395c22b802f07e63c947e888f51df90fce8278e5708ae498c2258595253e02140b98d631abe0f847db84b52186141ca2c83f311d63ce468693e51df9413e0b9859509564f548538f251fa23bf48278fcf1c01413e0248d6d21753f462ca9499020e3ce26b0c7b91052501a6a9c41b209d24de0b490ad02d2358470082ab1cae3c942848d53081e012401c8595089624da155c4570555358622585090b2a14eca66936d084a048c24d847b01023576262887d90fa13ba6abcf252932547c79c4d53889614242ca8e9d260a354c6ab49619e4a380428b815702ba3b5474e9099043a3574207803312c20faa6aeced51e4a103c02580331032208c7be87a700ce25c4081814d1aba35840f9859b245a3f4284cc51727c238040b2811b21323f4462f92650ad648b262fc40f18bd4266207804b213244bc2305099881e012c019856b0a3e4264aaac40b26a945c601f917081a300e40685111802644427d2c15d1f4a43c2aa4d5491ea2193478455498c8618fc78550d38a86434ca8bc62b0c414b961d9873280fb0ec49724015803a005403e550d99b60992a04c40d10194f5e1d283b1037d4f469d68fd318bb4eb462e4c0b98163f4c9d693d098171d143a6873f181531763ac8c5ca75b1d7c3a493aca7a31d1439e8c06a75b1d5462d53a38e7a1d1c5fc428d851a0c5c9ff538796d62e1c3a18b88a6e73b3c74b90c11e494ba601b92e90121450e01b914307e11f3620687cca693048c21280810b3611ec14781f7269250ac1315349874a0ec48165133883e) (q (ReplayFast.packedGroup 6 0x20f48fd92970a9a11825efc63524412b2610e8641082239ec231883b20962b248458bdf006a02d474b4e7ba86a08720fac1f50055393e37187309bf3124c0a688d082a741c478640d182a603425aac5970e1a14f2564d09d16aa3b3a4c1c25d21a5007e22b801f1ee125ae4b58b410ba631224b5c5d90b962cea232c5d9146510161998335016a144c6b442c587c247f48e4402988ca3c6456482c51e3a101478989831e16102c0148e9527c23b344be8e4f238e25ac6fc497d806e25f44ee4d4d82f615ac8fd884124c917ee38185fb0e2639ea202c0291d2a101478c844b058a3c746a4c4ab0f91351e20d88d0880b0b1478e85811a8e393c56489831e1600dc0148e951a92353404587a90f5a20943d28fc7081a0fb41f5849300821014a3b8df8880b16a4025806726ee040c26784049a8f260c7858d471d431ea44128d4b80a2501a6a3cac9130649cc7854b5d832e453a564c2c51e3a00a474a815727c23b324c1c9831e3200a474a8fd11e262b242288f1f0c8210441628f1d00523a549f08ecd16ab50dc2314ac99e2600a474a82c51e3a4f847668157159242b46fc4ac98052443474a4983858a3c74014918d1d29210e0c589828f5744ec9aa42c5858a3c4c0148e951fa23c2c2328f1902361eac3d4927324ea05847668da5014d1eae23290e11e3113360b281b8897f06fc05280a90036003c100805b27ae53ea232c0291d2a0b360b9836c858b15140148e9502360b34785840b058a37e401d84651e3212a639184ab02e6164408884a3098a47e2232c03700523a546b7883b2096206c93a83eb29423b32162c2cd1e1600dc20582c51c9e00a474a8d4b1a8e4cb4863814d06da500c78c436d82361c8c70185911fbe06e41bc830f061b0e9c1ef42cd80523a541628e4f0236014402184af21da495c76642c5859a37e420984651e160b142318461061a0db2162c0291d2a046c02184af21da3b34209883b1072412c41290c7158a49e40a681551e3212f407280a70b2213b416582c511e511961668df90096104c22e90af225e0c361668df9005e00a474a856d1e321c8c42d8e0301620adc76686ef25de029a166c45d00523a546a48d4d00760c342b68f19297640e439194131e160b340e980b703b642bc8dd919e861b00a474a811f0076117442190390cc23ef431a8c351536133427084d51862314461784bf061900a60148f0b15921eac0148f0b159200fc21194bb1c9e1084789927b0f52119478e858516aa12a41fc4b5580523c2c56484211e26108c3308362895310445ae4465959200a478584211e2649ec825883b084600fc75084a908c910862108b551f393dde8d98f7726052b269658f1900523c2c564905aa59737e48e6d4fd24f545262b68fd982ba2482564cdf900523c2c5648f13215a05740a78f1927be3b32564c029083e3c2a40ec449083e4c521b1c63527160d8a3d5d0711e3112a624983f708a20db63208f1e86c71044611402986da37e40148e4f06c63b340a7840f19e10d8e1b68df90052393c9228f19007205a41b184930b2248dc229844b1e3e3c4c20c87ab22110d8e9228f1902d20db46fc80291c9e00e42c883631e261064965881b22110d8e9228f1906da37e40b48509299a106c46892c302b6029c38c8362809b02bc01c814f1fb24d52014c36d1bf2491478c80390b2200a422582ab081e3b349e388272096206c0a793550122124c02684f30a7605d4a9c404d86da47ac6fc40299e26491478c836d1bf242bc22984190b2200a421b9473201900a6789836d1bf2491478c881d1e3a42bc20c80391a9201346a680291d9a053c47f89208053114c2c88509280248dc01480bd0952472240ed0af08a63c4c20c85910a06207425e9473152f012c4138400951f2a3c0648a96951f2a3c0668ac89153048ca23436d86da3c4c20b92451e320db478988a91d9a00e42c891611e3e114c8139237014e124c95d4cf1807233c2454c36d1e2600e40a788a91c9e022c205897c9153471c78e84fd248a3c64057814f115205ec6aed149239922a602a85910246028c0df81b9074a05d409083de86db491478c836d1e3a11547e7436d86da4b447bc8545248a3c649198e4f1aba22a47664d5da48a3c642c68425089614240b48123246e11ec29f936d0102126c6ae436da48a3c64225814d02b6053c2ca80a71d9a51c4284842502460704888836ca5a3491478c881925a2056c0a78595014e3b3481392e4a6a710349aa52d190321ea49228f19007202441178237014e05d496892e5a0ea3c7a968c719081a5502922c40d21953cae2548f3096bb10bc215935296ab00fc828849d0b36048c6ab808122e24eac795436384763c7a1afc5610ac61434972435586aa0d8c1b2835f178d0d8e1aa8b6f06c62d521aac35906ba0d545ae51eda5922322364c0f3030a49143644311855e0c4417b5159876645625dcc361069e2ee2239c45708e52d1e3a4874d168d2efe1a0835b06a62efa7e9cc0b1fa64eb4604518d889e4632827c59d209d475e11b8f3298171c9c60551818e924e8a7fac4531fe9418e02294b89f6f00d4a364837842220da1e6c24507993c9e05a91ec9dff0114ab846a3808a553a160c6a305813a7e22591809cb755349ec4e5988aa396a241c6550905380e0b9945c9b2f08946cb4d69810e475a6b2c24b25a1) (ReplayFast.packedGroup 6 0x8546f6841b1a4e34ac10a8ded03e63bec2cd822106da390c05685eb1d1205947608769014e034c1f982151e2637b23b4c4570b3607cc77d80d307e608546f6876908f2108445b476981a60fcc10a8ded0ca64dbc1da45eb81a60fcc0f98efb22d210868708818815b349c69582151bda034c1f981f31df6166c110836d1c86115c27a80331a5a34a40568e89092a4a24210856f1d82029c941818b00ba016ca1340ad9a4e34ac10a8ded03e63bec2cd822106da390c08d81b902f6062c76080ad097f124c83f9354815b01040f98efb01a60fcc27a80e3015a35721b6c03323a6432c3b4808a844307cc77d82151bda00cc0a6815702ba3b04744811b037205ec0c58e4323924bb4884808d0412206c11794a283e7085403482151bda08841558ec1225e18a410a8ded0bd60ed40f98e890b5a053c80241f382e6380c7ef877b06d9034e441821d08aa12fc0698883043a1ecc77b93e11d8208546f681f304423bea441c2150f663bdc22e8068897f12fc1348efa897f48a400e800f0fc608040cf81950f663bdc06988830b12115410a8ded00664f847608d2d1a52055c08d93d7037e12fc4cc943b051a124c1f58823132a024411781e48f67034c3d98fd104391ece10a8ded01a64f84760918d1df6055c85647698f5a1e943d48f7d2655034e74480d3042a1da40348ef68ed33a24069821d042a37b43b48585042a37b428187b3029a42b23b4cefb0bf7057485640d388aa17ec441876901a6390c06290cb1df51da624984950ed23bea069d229003a003c3f18201033e065410a8ded110616240188d2d1a524d5440f88230f8626544be8ec1009a02bc0a7810301a602440df8999056e08bc14681e492fb06542c484550a1e4102441c215081e37b2210c03707d620647bc812909f201344418179212d085610a84211db20874481c12322e201642118ed08f17104482f9225252d108610a85850246471c7218ef70842087421284552a0a11ec8868081085e0ed433584bd081a08548e38e43252e2094785466b9202157a210cef7042a471c721840b08423a249f0866b1d8225f477d4421842a102c8e38e430b0a3a544c78efa842b08542108e4300aa40e4744812322e2020477b8409084a087485789031fb21e2a562c12308460202210c21507e6048c0408425158a087210ac3f31a5a34a401e821b0426085410e842508424a8c4a4914f1c8606347608f1f1dee53547e88e888843085410e90b51c86419478f84211ded419610a821d084a084c1048d2d1a524d0c32983b528c63bdc091917100ae266210ac21304360fcc6968d2908ba2b1472180551292028c31a85c70246085473dd1f1133108561f980a70cc23fc410a4ac588ba00f42088ac51dee108c83891971df60ed42b6864114924e0c5264ac58246104473d803722c24d541da8493158a3bec24a8d6f1d1220ec876904b24ea3b027ecc5911df53b462e3841114953a560b791688c0318043924d6b8de22672678c41524f61ea47be91fb0f5a1e944128049005e3b442008103097a13ac2498cf107e6115489d4cf189ea15349564405885e1012335cef7006e4f842bf866b22c20ed2562c5910f163a248d3866a931f1e2c1da803520e2458477b49039fb215b48e383f28f43104c490478b88221e2c77d815d0c6a41a23c5c78b20e23bda3c5c40b21963bec229878b029a053c760850928e63fd441d80a70c724c1a3c5c40b21963bec678892120d6234474c8e430c52124c2d491c72a262b141f9466b8cd60874205866b043a3b043c5849311a2055c4c7466ba21a390c212866a8f173b0401b878b1df62774825897d10763a54721478b88a6240ca2c87c909e61c341f980a70ae2419493242218442463c6b58ec08443106c019808d045e49cc0a68e4323f20fcc11087a110323b4496083eb07da040c1048493019216a48ba8e88844300cc04680491efa4c0c85f80991d8205ec94c80ad04421e2a8fcc0c51c8535ae72187a91efa4c0c1f9840f1ad507ce0178e431a56349c4ee87a90f5a3df43d2840f03e5463e2cd918f1c86112c8fc518f8f5a3f1c721918f23f33bec20d91c98f5a1e943d48f7d005e34ac69381f3a1963b440f992c0a31f48dc249841b26a922de224844d116e3bda89dcf7d0f1a025c27992b0a25f115c931510d95723c7c77b500d80a22f7e2088bde9e3f0144206918e931f12ac77d48b79f560ed23b4d1d51d3e102420f8ef7018a390c0ca93890fc61da472c40c58a0603122f5c595089a115c23c929f081202142f585fb9aae3bda2f5d3c7104e206c32980a7089a34b4694935509263c4c1f985030bf501a66f688b7043a01a445b821d081e00cc23184610ad6263c744900d2096206c0468fb72aaa0fb476084930bd648dc22983b4931f087420784610ad6118c31488b7006634b4694898f0f461e84825881b104a0234aaa83ed24f208bc24985a90bd612f4a2c83b508a61c4c908498f881e00cc10e898f1e3b0fb44238818931f012c2078033131d2b162b880a680d3103c019804b107620f479e904b10361e94744808d07da01a40b9811b095608bc2d4820922e922de10e840f1df6500c20790cb1d120fcc9f08ec1116e2b12789c63319b13c2e40c90748bf717ec8ea479180661e444bf4ecd88ae041a74ac66b238e10246b783f29cf720647e38f7d104a))) (q (ReplayFast.packedGroup 6 0x1b5445b889d112e2234084832b05a206a44e8432b87360caa168c9b325ee0b44464812b13810f664f6811b06260b3c35a8a790ba62a2a069d3bb14b606bc0da93bb0a7a295403a831301b201c417683df0e7606bc0d48221277614840698aff17ce0e6c09583510daa232476988072782227c167868f116d034e03a85210626036403882ed07be1cec0d4822127761a441ec830b0ba6034c45b93b91139034e9dd8313127624e45f18be50d6a034c16748b786a21bf21eccafd16320e6c09583510daa47b437e434f8bd6151418984c50236279a03ac31300ea04ee35588b680eb199c0d7931c80e30abc47f82f100e22564267407182760d3c4b581af01b22bdc1ec807500e201dc0ed81cb11ca230c2e888ef11da00aa461c8e9118600aa472c8e511ce00aa57bc1af0276199c98e4aef823623da34ac9b10d2a26ea575c05501452b9e22890ee95b726f44df873d13752aae5558ab10b962aba500caf10b9e2baa4d9c30b25ed268e3a9874115f11b2670c8f151e8e4fbc7af434f91fe0e9c110834f08821b221a7c8ff074e08841a7842f0d9306bc0a345cd93f228142e88a00869f06bc1a743918a1214e21a7c1b5069e088447f83a702864f0405e9271098a0c4c16786ab277613a21a7c22111fe0e9c18993c1059e1ad4355868f11ee04a409d8a7309a60d3c30d81d3074e0e440da85eb137626d44d989a3137a26943a9830b0d910d3e11088ff074e134c0a3831327820b3c355850911ee04ec53980d927760e9c0da83cb136226d44de824d069d04ee0da813a83ff07fc2e64acf8866110c29d43a5838e1a3209dc14d11fe0e9c1d28a7301b208849dd83cb023623dc09d81f514f6050c0a39271003610dc217917d159e2b6c23a84d30f020fcc0ad8eb495b72b6c7568eb51c5a2b9c75c4adb95b6056c05383f3043a2b9e2b88253141d0d96126836500d23a6c72a83b50f4300d492741f5829a1e840fa4adb9c5a056c72a4acf80d2056c7474a659bca05546ff49d582c201a24e4c42b085e15923c0c78114ca27542a589c8957f40fc1f94aad814e0fcc2b8821c94cb15342a78a6491ff0c4c47f43a586260e9447fc8ff28752a8e11b947492d70c4c06b896a93cf19d4167434f8ac617ac1a7851d13cd0c4618887510e7a2bd2550c65908f129ee0a6813b03bd263e0e281e8931335440b08d7891b710b421e853a83bf077c46d815d24fd25f63bf84ce92833c8c0ae8e96865310c4194436586ca28dc1a68a0686cb0d941a889f48f0329c452e85571395169635f86c10f010c465798af70e8a2bea0f0ce19081e3d1a06cc0d907ba133a0e7c989196a4b142ee8b4081b72bbc55685d915d90366333822103c20a544a08311039e263c06d80d903d207145398a7b1542138c2d2897c9543299c5178747154216945734aa1852a0f74053834d140129ce36083a92875263e18982cf0ce619bc0f0829506221e4c4c782af078e2a8c08a49e78ea63d820f0c98f06220a740e781e125b225024c7c94106220a44539898f0bb229f24c7c9e713d125061888941052229cc4c787b294e70e9436182032875263e4a08fb914fd26269628c509283088451a8941131228141118a1493130c440e781e1048e0a54461898915d61ecc626898f01a6171a4c7c1cf04422fa447b8c4f06a20ed431f90209283073c4a086b514ed0c460ed81cf06260abc1e38f6d14e5073e18981cf04220f1c18888ff8cde22de08d82ce83ff07fc61285cb1845073e47f85a904420f1c0d481af116e10b42178147039e2afc550898e83bf056c46d41cf8626073c0ef82950f661b0ca1d820501a625ac0154abf916e10ac0d483c70b521e4c0528abf0f660a74101826c957f22dc23783c70b520c4c08d8123059e19bca1d81c503d2011421348b7878e16a418988b7052a0a443c9811b059e19bc339943b154717047ed434f8ac617ac55f8acf069e0fca550c5d50ba227aa4c7ca4f0ba6277a4bec88324b922de0d781a9078e23fc2d4822106261ecc361943b04060714102829d03be22dc21a843701a600ac0a3896b859e19d405f48b78b521ecc1e386c32876080c14e81df040a2c9c9dd8b53116d23fe2d493bb087600640088023086607a45a98295164e22de0da84790ff6109a441c8830baa17445a148839676177462545cd983a31242eb8c4a83ff17342e88c5081a707fc06947b392d63da462540d3840a034a3d0c5230a422952202c4050f422d042ea8c228f433124202c4050f42176c60e47a1967610162e785cd165108860d481af04420e8c20290cd0665101621b843d08091da61d183348bd717ac3b48adb0aae2b923b4c54f0a9a2b7a2f5caa31542152c55344b780ba4bea1b6c05d04be028a110c31307460b3c3388334842b07d44da851d136107d64de8a5b0a3e29ba0f9c05d0145034e06d84b6815b07e40fa406980d23bdc06983f3042a37b401780ad1df607cc7448221043a4f7c760814f11fe1e82110c1f31d1201a477b80ad1df6113c06983f3042a37b49ef841f10aa3b047bb8e4283e701a477b80ad1df6034c1f982151bda06ac4a58ec1081213f402590da815b01a477b80d307e608546f680ad1d12046c0218fd1095e43b410e91331d8102b606983f3042a37b40ae80ad043a15b43d040ad80d23bdc10a8ded0892107c2cd885519e2390a034c21500d2) (q (ReplayFast.packedGroup 6 0x28da06ec7b102fa159c24993bf0bed03661cf80ef0ab9034e2db82c480e3195c6308106809b01c40d480d9036a0d94026811b01ba1b1426581db07aa0f141e8837506ee0dac1bc833d03a20434069837906ea0dac1bb83d1078a0f540ed833d03a204340ec82af038a08cc7638143028e02f411d851326c23c5a0ecca0707422812086c1c500520b447789271028e40f4119821481bb01340ed807107aa06a41e881b506ca0dd41bb836b06f20cf406e810d03a207640f0c233005107660ec8a6f1516298c51b89d303f210f20ecc1d914da278c51689cb14ba1ae4185873d03f20aa41cd86d501e629c44648a7303e2200a0ecc753146a29840f9843d13a1074616d81e113790376026811b03b601c41ea81a901b206d41b2837706d60de419e84dd01b903ee6f9815d1b9903761ec80dd137617744d240dd81ba28b451a8a371456271411085210a9a0b4477892711ec1037606e89c10bba274206ec12b0736037415b938c81bb27842ee8a6081b3048c0da8365009a1ad4038837706d60de419e853d01ba07440f184dd09960f440d483c507aa366c06c80fb03b20cac21640fb8a7a129c07d94cd05760f665148a471492271c1ec89ae887b0e6c15b40fb9b3610dc2818fe5207a03ec0ed82af287645cc1028663039d10b629f84331a650b6e0e289b1134a26f434a89bb13561bf416d89b287f70fec5588ad70bb62bc21fdc3fb1552175c55743fb8bba176456a417d806e05f41f843e99d92053c748432b87c60f84216853f09750c4e39e89ee81fb1bb42de40d588b204ea056cf4702ba3a9a026c0fd09be01c41e880fd01ba124c026807106ea0ddc1b58379067a040c05684d909ba132c0d483d501a90ade079854d0655035615b80d5062629bc51b89d314c60f662a6812b073603cc195c1850fba1f6c4248801098219a419543138a42299c3ea8a4881ab26dc4d389bd137626d42f6875301aa3afa0fac03d03e902b6056804d07b208cc18943d980e20dd407e84dd0b990e863a989fe8577103496b40d5806a035207ec1b506ca0aec03883750b9a01c41bb8379038a0aec056804d01fa08ec1fd8f4881fb0d9415d80ad009a01c41bb837925fa4bfc07e81a906ee0dac19e83a10bda0f640a39271086e10bc7af84751eaa0f441ea857104663c621ecc2c9069d0e8653b8a2f139a1d4c34886d506564b2445b436580e20f54267434f9d6e053c77742bb89ce01c41e8807106f20ddc27182bb09a60dd41b5833d035208cc086c9fd140e27d450289a713f627fc4e186d50ea649847f0810c8577138c056804d00e20ddc1bc810307aa048c08d834f038a37cc78b8f0d0052191415d434f88120ddc1bc841f038a3c5c6f98e8f1e0a00c47d5804b20cd0c4e11d8f16842b281c5028a09138627fc39e83a083b3110c21e802a81fb296c53c83e914a102b60da804d00e20ddc1b5837906260abc29e80dd0936137c26e84cb03520f141ea8d9b017e08540e581d91eda03f417a834f015a169c6b840fd94e650ec2b180fc842b0f541e8837706f20d94a66821486cb10dc7f282158cc62c9a0fac213131d03eea0f80fc81b303ec05f848b09d101360268a7300e20de41ba8cab06ee0dac0da81a9078a0f540a380d9287603f635f86c50f0234746d880d383f207ca026c07107a2013203ac2f519a5013603a807106f20dd430a837706d625f4091804d0592542c0da8cab03520f540a380d301fa07160fa821481fb37947788ec7041a27b44f5875313c5034e0f981f905a24c6a026c12300e20de41ba861512fa0ddc17681b500ea03f41b5810309261adc06e81c518c6348c26e84cb03520f54069813b028610bc22684530ac212ec34187350f0201341b281f303f200a47108f5b26ce39da1b2cde71d0617ec77342d182ae053c75c41f983f2088409589b50ea626f2110ca370ea628b20fcc9cb0ea6274a0f9c9bb146a04ac4e841e1936a1d4c4dd413b80ba029206cc0fd1392323c2b240d582ba49ec6aa80d4809b3bb47a38eb503c2013203ac1d900e20de41ba81b500ea1adc06e84dd232e034c22980ad091612ea03ac21300e9034e07e813b0c2901d6038837906ea185407e82ed03ee07e4069807506ee542c14b81b5020606a41ea80d9223e134c213844d0c3617944a287330f023c547378e191aa63d1a06cc07106f20dd430a83d5099e06a407e8377036a0dac16484e901b204ee23a935e81b310bc056814701f5034e0d480aa80eb01c41bc81b503ea0de41bb81b5042901c69dd822101b201c40da81a9035e01d40fb81f315de046c0ed81d301a6085411080d900e206d40d481af00ea07dc0f98aef0236076c0e981d901a604ec4b582d1069e02b430d91d6815b10cc21680ac869f111421f80ac85a3238447180ac8277088406c831300e20bb40da81a9035e01d40fb81f315de046c0ed821303a6034c16786ab0cea4eec29e83df05ea0abc0a392710a0210dc2178441098a186c27484270bc21dbc1a786c881a74eec29e8a7b03ea051c655836480eb2bbc189813b0442034c1688a37044228d403a822107b2276a1d0c6d30a9e0e8439543d9836a0884516822101b20c4c03882ed07be06a429189c50e7626cc44888610aea153c18980d900e20bb41ef822114721dbc23242d181a60c4c06c807105da01d41ef873b03520f64291869b06a2) (ReplayFast.packedGroup 6 0x1ce00f822f25d618a415885e920c6089416d8d730836109c452401f80e6007c11281f1228a0b6c314828f0cae19646d9841519b243546d5824f0fc50a3e17486890b8601cc00f822503e2451416d8d9720c6091c20a842716e908a6342867705620abc1c3838502ea1c6a0fcc4590afe06544c6401f80e608a414581f105523dc400782930bd2021431486890d0a530c0fc85e7089216a4147801e85530aa416282a907c207c40398085008a07e44ab85a9008e522c3fc93c8855317a432d81f100e6451415442298bd201cc0f891450452196c1b582a985524b6c84e946b19150aa603981f1228a0aa46b9436b86d619fc1cd841116e90e6e2f482290cb601cc1ee873b0cfe07c48a2826f05620abc204946b16c22d645b48393067e0bec1e08c8710260e1c4468773267a2e0a1b5c229058b01cc0f89145192218a49e388271212404c0fc422983e2115c2f480850c521a243428677045216a42df83e10892179c223828f89e64412114c07303e2115c157895083e301cc14792eb03e201cc33f82dd0cee196447982e70d0a1ccc32b828b052a08a46658db304ba2e745db8749176508a61148073052607c4147867f0cee196432b8685007a091416294c30e3a0e6c1b586850d16097465b439b84ba33421b5c6f3150108a60398293051e18a416285a90be221ac419951683e307c465f828f00e618a412e955104324bac6cb82c5048a16a410e85f110d63eb41138229000a0c941ca8d0f054e362a1b2c89312fd0a3e0f8828f197e4064648428f80e61a1433b82e705ba0ac415786570cb21ccc4798365008a0dac1cd8c7119460a3c1458295048a321c38e86f304ba2e845ca833f172d0a3e0399507051e0a5c12e8b4b16a21d245a7439b80e60d940fc85a906d618a490f436b86ca01cc16e86770cb223cc17386850e66195c0f882db1b66107c20a9535149e1d24529436580e6195c0f8836508d632e416d43658c520d947e5901919750d9633b80730cae1a242df82dd0cb223cc33f8c8b0b5a0254441829316fd0b6e6488657193d0aa603986590caa3244a498d9683f301140fc82931a3107c6152807385ce07c4039845705d20dac17381f100e60ba41b282dd05b60ba410f82a886d7003c1328fba85530aa490d42db86d60b6c039868905d2170c8bc8c9f118e34fa1b5c07303e20b9c174826526fa0b6c22b86291ee202a4007817b06d60e6c1ec8c9704aa40bc3d885670fde40042d483a087b313e40ab920505b50e6e03982db03e20b9c174826526fa115c054836b07350e8615982af0cda0a121cdc1950316346c63e8d1506ef13d48ce436b80e60b9c174826503e23dc4007937d05ba0acc157865d043e4b4c4c242db80e607c417482e705b60d96132937c85b7320416d862905d20b7410f8365243e35121b2c02f1dfe34bc20d8fa885b701cc0f882e905ce0b742d489a9043e486c00782651ee108562d482e905ba16b46978f9d043e07e2039c327042a0b6c659807305d20b9c13586291a8a19fc8699517161e175490b887685b7085417482e704d607c4342867705ba194c33f8733005223cc19382da8553181ca834215855207c4039867f042a0d9412a82e905ce09ac33b82dd161e2d341b586530c0e23cc5d585d317650dae01e917b1f061edc8388fd12096368493d8cf2855318a4039821506ca0b142d482a886cb19fc10a807305d20b9c1358255169a0b142d486071996545c8f48876842b19fc03982e905ce09ac0f886850cee0b7410a836b199631c4329820d0e6623cc668832716260d9458884710e8e2c321b5c07305d20b9c135836b041a0c9c4ec436b842a19fc17482e704d607c4342867705ba327c12c86530e6623cc65182db86ca11c4110ca0f142a1d1c50b421580e618a410a93f1044217c443588731efa26547cb800101190856638821512fe3dcc7c6407383e20b74174821f084a01cc17482e704d60b6c193c25504ba32ca16dc67f03e219dc16d865d064e2e8c1b58b4d03ae2eaa1b5c5d117650c9e19e82b1055e1dfc3b9876d0efa0e1c0eb832717262e745db8bb5174e0bec3508810864f2e6c5d68ba5175e2e4417d956485b7194c482836480e707c433f82dd05d2087c173826b0cee0b6c3298ab9120a01cc193825506cb2e8c5a68bb30c0e17445d5432785d20b9c1358cb31a5e1034297407385ba0b9c0f882db0ca60f7c33b89050d0a1ccc174867f043e00f4135847100e60d940148cb30b8a0974193436585ce0ba41358255123a0c9e48f895685b719fc17482e704d60b6c0eb8327196609745a6432783ae0c2e12a89f085b718a40f8820905ba0ba410f8f9d05b634bc4428d4485b73e7416d888506150b6e16d8cba86170b6c66541f183e20c2c17482dd1352087a185c30b1a6a07c4104862905b632fa162c03d243507c619382c50616083464881f10cbd0cae15782b522690b1616283279a6a0c2e11285e90cbd0b6e02882590fd10b1633f82e905ce09541328b0e856f4b6c02941319a6a32cc20893c518da20ec41c80350fc23df466a91fb05aa04c467f42a9a00221ac4398f7d132a3bf49a342218b5216b40fc8c8a842b16a42d68cbb03f3011490d41f3a30e1e8a0f8c2b3055e082401e895b03c9076610f917a83a3086456241c5864e553469741a985620ad427984f92666343a086ca25067e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e62347c23b1de90c7e18e831f09dd19fe2fe860b088d19b61c38b6500d119a63348b6f0e7a2db2334c7490e862e2a331cb8f16e21d545c64607a89a415422984a322fe15022fdc30f062e07aa2f8c22f18d9177633885be8baf092c0f645d58d620b3a2e9c0af09f212548b48819103e3de43e18fa121b9174630c86170dde16a442745cd806e1c647d98613045e527a2dbcb7317920d4c5f745758a064ec2299c23b04ba0fd400280011f2a089a297c4f52281140643687bb10fe1ee4017804904ba106c79a862089cf106498c84630ad615c431480a7055b1c349d0822f25860ab49534183809200cc20c8182878745dc0c58165086e43e21c2c419108d0cbe8fd8841278903a61648043298203a40f691c3016e02cc2de85af07860cbc1c244e38f9e1eda26cc4550a16111a232c2591265117e807845e888b105c9f6444384aa21e221fd451230910f69c78f8e887716a48b14435a5821ed47cb442d846e31b21f0c23920750f662d48037226d0f063ff93c6876324c484540eb846635648c240b9817203aa1d0c9a513720a0c4d6412d8a6604b21cdc31b11e50dae1d8912285a71a741ab82bc85830b0448c82d2864f14342af42eb8702235a16dc6ab2721040608092ce858b46bca7f42b79c9e22fc30c42638e7618cc39488bf18a906a60e28053055e098c0d4872319bd06a60e282a500a606a416282b71ae506a602981c504c60a9c68482c51ae606a46c0801f029e0b6c6a792d302ea361c32289b885b7014c0e282a51916098c1538d091f6e1ea47bc814f006206a46c08243064a51d47fe824f09fa1f8c6bd42b7856e0312162c1c500a6007c34282e70d160bac1318595054e498c8978e59266a1ce40d087811af50ace27a91ea84c707140298d77056635ec4628d0909f2098a159c1c500a635dc27a8263838a014c15291eb191506a60e28053018a007c17482e70bd208946b981a904920f4414f8f9b2a7906a602981c5055e06a466f82630e4635da131c053038a03146a782a5191600bc2f482251ae64fe4a738d7a835307140298d4f046e0a9464581a9054e35dca7e90f0835303140e28053048e353c0ad80c1046e17a41128d7327f235ec1528c8b003e0ac46848f77064a32ec55b912f02f1017e2d4817c80a7098c0e2805f2932089420d80c51b2e0a9434482e90b86109c0d4805305d20b9c136852e8353106c019801f278e209c8f58c23103606a4319935507da362c6ce82ad892616a4a9d426380be5264062801f0b3611ec20482ad012a115c89785e11b42098ca788d1e855b1a2417485c305ce3b349fc81071f360ab46648f1319a2091ca7142ad84ba2842154c4fd23d5017e0629499054a327c1128c91003e0ba417382eb056a0ab412382a9086a10ec22b8f9b00be3dac14e42a9854a526411282a919210ab61529499044a324464f80c5003e091c8a882a98b3652641528c9f044a324408380c480a732fc20b8052854b07140629551043200f48bd41c5818a07440e2428f803e5472114c455208d08562c493ce83b313d42b69140838b03140ec801f0262085415281c504ba32fa0e2c04520b60a942048c91197e07147c14215803e04c415882af008a418c1528d971922362c65f823b009225fc3d887ad0ace1e9410a85f10bea18fc37786f71b3a08741ee8245070d085601785a91e5e34644af94a683b3076414785e9044a085420f8228851f08a40ec841f0812365c10a864105520ab4159828f02ae190485690db273e011c2b6922919350ace6cb956b04c610bc24282430dee490a156c4f309f2098c14742a9a4a2325a147d25118f9098e15882b529dd08566c58215035306a427a8d92845319fc00f82630892114411442638cfe007c7c990630453365c1148c91082a18ac6114229803e19042088a4c842b47ac64841d9a0b61a2417485c3054e0abc15a92e3003e113c0ec82b1081208546488c7d18ee0894320814f17d62bb40ba83250909085600f844f03b2129c15782b525c608549f48224842b00bc34482e90b860abc672804b278e20b45108a570f4e4c2a0ecc41f1f2504c62cd841f08f503160628d35044a17a40988c8105d20b7410f91bd045e0a3a0e2c0490f6e1ee482587a512fe25c411782092a0d04c60628d35044a17a40e2823b0c8204c2062c59b018a320400f94b2818b0854697840f018a34ec69790cb19aa010411440c5842a34bc20781d91a8a00cc00f912f054e286c6598cff1a52031411b81551a824cdc04641d983b2010466a82151a5e00cc1318d3b054e33fc0a791d084c707640208cd5042a283469741d9842a17a403081d8845334ec69782af056a432c66a811b1b4e37e407341d985d20b740ec421585d20b741148c8120c6087c6a2828f042a08bc315921e84532ae46a283e11a7e0ba41738263003e19fc193862b176107c660593d1181d01ce87087a8803f007c119801f045e07c403986a3046e0ba417382dd05660ac415780691a5e00dc1328229043e32040f281e70836003c2d4860307da0e1c1568819034a3df4051886d196508a60f88073003e08bc3518d2f006e18a401e95071a3208242d4943883e301cc00f95470466007a039c0730cb2195c00f822f03e208dc11483b4851f1a2433b82b3055e07940f380450b7d08a61e8822880e70a3c33f8072851f365c0f8c23b003d) (ReplayFast.packedGroup 6 0x42221a7d0711dc255241a746aba68e245495a46a38d3603dc0a780351d964584351469b806a1a6c32793a923091a6e0a780f7029a056c34d86a3a0e23b0a34dc03509ce1734034405f8926017a2e6c4170b99139e01a942e869f4ea49a340f782ba00340a78de5029a03040ef80671dca1a6c2738edd01ee00d48cb834f08224f9a34dc64f0c82192c7638eef1de20f4424182490e1e51a483e44e782ba019c0a78ee5029a03040ef800d1bca03dc01a841720de22bc76340f7806a048c2118edd01ee3b1c8a283d11c7a07046a681b681ef10244574067801a053c0ae80c1029a019c0ef80f71bc9060e43b893281ef345c68a8123084a166c0dc81c1079e0e9c061d0930e11019e006814f006a053403380c301ee112c2ca8183253e493c6dc41838812107c9f68de081ef112c2ca8123084a22a4919950511be02040e0847b086e0e9ca6693b710f9030e03385e9029e1654006815b029a03dc0c18069024610940614183a93241c49038ece81ef526434d8de080cf053c006815b018205340338c7d10f631fc2738de880cf165403383b50246109490380c3838211ec1ea865c80cf16547e78437214e533435787190e06341c6828123084a126c040847b29ae1a347de8603214101962e38fff040a3dc2006c14f006a056c0a6806700ca00342ca80c31c6e115c6ab8ecf29320ed476688f51d81030e06180f71c7e526434d8e3881ef165479b912f01ee060a350c0a1022a4b320c1c1830cba5094a1f40f7a25e007c2ca84571aae0f444b981bd01ee04940c980750142342c84f8d20886b44f49e340c38e32533422080c3195e32b46b240c38b2a1c64a668437020e110406191791a01030e897801f1ac900360328067001a053c0ad80c1029a531c10e859101861c64a1f8493094e3b6c04b841b2585025e6888d0f045e025a061c5911a22343c77480c307a252644b981bd01ee3b6c09290a9129210dc03a40c39a22343c857868f1db50196033800d029e056c0a68065043a030c44c8ec4818716446888d0f048a025c77494991db6113c02284a700fa16d4988409788a61c648b98cab0a7d0196033814f02b605342ca922f00ca341c682809700d2030c08391730cae091c8a84097829e056c033922f00ca3b3c8c180c91aa501960a6814f006a019c917844b0b2a0184350806504de1a8c04b867b09ce012410686ab083610d2355d3e51dc1025e024809700fa1b1435f922b09d11a8e16e82e90cee1a2400f92d31436087c47985c30b7e1eca04bcd091a1601f66b8871709363c02032c6a1029a053c01a8067245e06a4351844b0b2a012404986ab048a0f444b99315037a040c0bd807d012e0a643dc820900c91aae2078ec28d471a8c2ca86b68d4305340a7803500ce48bc2ca84090d4206a435586b787a24e6c4b946ab88121a8e68084e71d9608ec95c46a18812053c033922f0b2a012435086ab0d46342c69091290e32124ca1f46ab9436347a351c14d029e019c91784090d42139c8e78ee08d43012401a8981268d1a6e8c88d5689cf1c6420ccd65088253320c1c7190e221972061cecf29320ed2033c14f02ba019c8bc8ec6810735b49a3406782ba00340a78ee50182077c01a814d07a2019c32b834f29323b74224859b083e07040de929f020605ec71e84152461019e0a7815d001a3b9403381311db9019e06081df029e0f440ae800d1dca0534a4c8eef27f2092414f859b038206f4766807c801b18d4209804b083203040c181df09ce09240ae814f006a020c9bf883b107a3cf410487a51dba019c061800d0c8b070c63144e7829e05740c18ec7006a4d4220cc41d03060574060834f0c82060c0ae803501824f9c1a74183829e056c0a6818308320ed434d935b1d9d10660a6815b029e060c6828d0708a610643228ece8833056c0c1863509ce0fcc281841889cf056c0c18f3d09cd106620c84530b2251cca81469b9a0a341c347c44f0c8b42a425391e68307053c0a681832152129c28285070db252fc3478ca9094e113c34d86451a4a4bca34dc719089e1a6a347c14f0306129ca5f8719029a42a42838505083a113c01a8c6d0d1e0904112869b9a424bca347c14f006a10740a681832152129c63685070a0a113c0d4868f1a024bca347c59107a21aac25394bf0e321b6485485070a0a113c117868f195e4bca347c3d10b221a8c4b986a1053d060e20e868f029e00d40a681830bd21c6411285cd1d861644ab984530a7e342c11791731955173638c84530b2250fc29f849308821734314948283071644347814f006a1a6c0a686b703063b0c8b08eca830700d40a782411dc238fc0c193570192322413a893c8d6f1a6c046904b221238e48088e3e8d3711748578ec31dc21a46324824118d91a3e0a78035029a1a3c117808d0f5a1e9420e8591272a25ca347c6910d361c44351868e8d5701246448463020620e488d81ba8d47117432d46a184c2097c08a95211a411a3e34d87110d220f4422e8061083a1a8414f826112ee109c4fc8a4d1476294c3a6868e8d4302547708ee31c721914350469b8d22107431a869a8d43012492d950f27091a6e34d9485297d1a6ea908ee08d230f4422982490e3233bc76a8cfd25ce23543488629099e1074231883b19863b7c77185910ae21ca434acc45188e1d545fd4691849231ac63785e503b6)) (q (ReplayFast.packedGroup 6 0x424c1bc80fc81ff109409180810b3601ec23d84ef071a52542908fbd0ca61dfc3b9801f08fa535c0f484c9076a04f407f85a706f2075c0ed91d716c9148601e92a289cf115433544c98b36109423d8123010201ec1c6865308d613bc3bf81c1029a05d40b38171006e525427584930ab202443d68fc726a504f62cd842508f6048c040807b071a3ef432984ef0efe1dcc27586a912020c7c00f847d02fa07a41da80ff06f21bb4346849f059e04f45128c03067e2fb209ec13d17760d145e1413d86960d5c5ec40ffa29e020203dc59b084a11ec00f8123010207a403d867501fe139a03dc0ff02f6166c212847b0c5205f4091901f0a42194ca4a85250d9e13243b9877f03820534291807b0d361314341813d0d5609348eb86630cda00dc7f480908cdb05342fb8165059e2d943368f6f1ca117de2fb868f1e0a3dbc72f46638cc611aa355c03f20a1198e01b83b5024607040a680ff097a1314341813d049a475c5b2809105b61ea42ef8825008e198a34dc44b23951a3e27c935923ea01a4334c2531ca101ee29181230b361484212847b0a4a1dfc0e0814d0992525432984bd02f6407c0b3817102ea00f403d9051008e156433485cd9f4e1732334c46b006e02443d488250cc7103420045cd8bee17347a390c11d4917de7618f6f1c71173627c88751d4e3a2c84c8e288ab3166c0bd842508f608ec23582331d263c5c3e68eca8a47048c2cd8521084a11ec07f801f02fa02040f484550a45149621285210b3611ec07f801f02fa048c04081e909e2121c99a84c50a474c048a7452181fe166c212847b003e048c04081e9120a13c424384e796ba131223ac6690cc50bbe2cd817d05da0b9c17882ef037e26641d4838d08ea19d424394aa88eb131499a8564871b13ac47c84ee86f30e8c1d6902c83d31b149fe417d886e4cfa05bc59b1d99010e006814d1b96010c6f181e91bca05846ef951509ce37840a6800d1b96010c6f181e91bca377405b83791bd6194c6f4823b02f90de605b8ddd09ce37840218de3071a37a42268379236a36e21bcc62909ce378401b814d001a372c0218de303d2379422b83790a42146c291892907d6215423885251bce1ca4410881910fe20c42ac817b0152093c31243798086378c22b873b09ce378401b814d001a372c0f48de502c2377c2cd8475081214946f383790ade1ca4117908314e114960ca902a86f31cec6428de70ade1ca42928493023624d4072938106f20dd45c7438d829a00346e580431bc607a46f2823b0b9a377205bcddd09ce37840a6800d1b96010c6f181e91bca17dc6f580b71bd208ec3238c32816f139c6f0814d001a372c0218de303d237940b08ddf071a377412582c900821c142268c7f18fa1a3c30b9361016e2332347c233006e17f42eb82550386433a1c6c0431bc611340a6800d1b9607a46f281611bbe0b24125838f071a18641e295248bef37740a6800d1b96010c6f181e91bca05846ef85f71bd2182638782c904964da22fbc14d001a372c0218de303d2379411d85cd89ce37840bec6430b5a00dc9a3817d0f62148c94344e7801a372c0218fd11bc50dae0fb836a88cf092c30a41e9a35207a46f4948f1bbe119c6ee823d18fa31fc2ca91f31bc2112c255853b09e618a480141e9a91e377c2338ddd047a165422584e70ca612ac6ee8ddf1bd60ee40208c7f18fa51643e4853b0e2618243018de7117e415439481c716e23f140f444e7a91e377c2338ddd047a31f463f859523e6378401b912f240636e2233cc7d18fe16548f98de1293237a408384ab214d111601b93468713095449942d7849653b2074c50724da1502021c14d001a372c0218de502c2377c0748467088a0e246f084170b52524416b8ddc88cf11146f08037071216a43878deb0ae6105c3258466888b16ec1c443a5859253042eb4389859233e42eb434f8e0a1c5488f85bb094a0e942eb40e9829a00346e580431bca05846ef8de90c820e24222834f1bd231fc63e83d129320914a488de1199a03a437084b90e3511163208445048a0d3e6ee8fe30ace0d3a222c2c900820f5463f8c7d199a4da437084e71bba11146f085cd0b7a1294a9545cd8592079c3f8833a89cf0b249b483d5199a1b8463f8c7d2932378407484a50e0216f40e381ec8713010c6f281611bbe00346e5814d0dde14843788deb071208bc164936887131bc46f583d50dde52441648ddd07120c8c355800504561f941a7c83f256d010e0068dcb029a010c0a6834e8087010c6ee8c7f18fa046c2c887231c0648f4255870d1b7237ac267864b09da12f43c540438236164470184ab159e429c46d80431bd21c346f584e7006e3be46f0404398fe31f42228de12186010c22784a324da16f2273c65108a602c46a48ddf1bce08f42b88cf4812f30f461f875517e9019e25394be801b00340a78067012e030443d80f7029a00d41a787191bc652fc25385cd1bc10d3e6f48c7f18fa52643478de0812f03dc033814f006a056c1a7821d09ce3b148388edb012e3ba434d82410c8616b43d887ad0ace3f1c2fb94d107e1025e033834f029e053407b815b043a1c64a5f84930b22025c8388edb081a4b0a34dcec5268e3ba21a7c34f09cf09bc0d4814f01ee056c0a692071a0e46aa1a7c6a309ce1a8c34d80f7029e00d40ad814d069e41c42cb8ecf07aa) (q (ReplayFast.packedGroup 6 0x16a4a22427d89ea05748a041d98d860ac20d7cdd11c1605740ec415f82be180c1b1415f82be04b417681e3008200f40ee802d0b76182c30686030d5a16a49c581cf09de06bc79f8e0908e608a49e384151cbe3d1c4168c2718261ef42a790be835f06bc13e8e1105763c7213ec47304fa370c206857a84fb106c60983fb092e41fc1f741af9d4a09f46ea415f808200f42dd815f035e13d414091eb1ba10a060af81af008200f4016860b0c0616a41408473081a0fb440c8825278e0ae62a18db68503010401e802d0b52374c20d842107d906be020803d005a16ec30586030b5206bc140827d1ba50a061148dd704fb103478e41af9d4608a4753415f825a010401e8017002216ec2fe860b0d5a180c0d784bb0912111c13e815f21960a042398229015a382c8428e6085033d04703845902ba421472e415f84fa17f430586ad0b7606bc17681e303ba00b430686030b5211ec27a84930dde0a042b782b90e1e08740af88530a550ae67a290eb02ba4a4a140cb251792305460d85d9182e137c2778a9917de16dc063874d043a17443878f4484fb010435685bb025a06bc25d848705da078c0ee860d0c064e2c0e7866b0922137c277827d0cca0af42ed866d162e2c7c5a28b3105721d8c14083990a96203c1de42bd968231545e98bff18622a6c17e874f0a9603c4031810a84fb0af413e8b40835f180c23d81ae892330d42ed8b32857b176c3368b17163e2d1417d876305020af213ecc5517a609f45ff43fb89222f345bb8b2b185a2fcc13ec2fd04fa1d3c1fd449189d22dd45e58c2717e209fc17e849089d32c2458a8b1b0a6e2cbc17d84918ec60fee1a982bd873222cc15e41af835e16a472941af807a07742dd86ad0c0605740d782bb092106be27784f1035e0fea248c5bb007a381c248821d0e1e1a6c275896d09d112462dd803d1c0e35d46b9812d03c6010400985b30c1a1ab419e85b709224d8437f86e11e8a2ad42b781791e82063ca434491867a1a6c248851102f2173234dc4bd24f21a5e9ba88268d1f16cc2e046698a1a4d82096c603025a0774334938b039d17de4ef85f7149919a62c8812d0e1a00f42d985bb0c06081c17085c30cd119b658f8353162d19ae58585db170119a623d82bb149517de2ec8a4e85631afc0e74221814e08f4014412d807a16ec301812d225e109a096c5bb007a04b421b85b30442172400985a90c06183415884090e061c34176802d0bee4d8446e9103092212f412783ff104e20b440d87bd07da198c3fa8e0b198e383a331ce61198e39922fbc2f123b504b6301860b0bfa16ec0088017007a04b43f942218b2208822e6cb231569088601e82210e1a180c30681dd053a00a438c806900260ac42e682ed046e15762ae89ff0e961d745c6455d970a2e243a38b788443004c38c82210a1205a4790428388ae109a110c26f002616a4301860d0b7600f415885cd08121c3438c82ed03ba003c2ae8b2305e20b7c14193ff074e16448b9814d0441173638185b30d5a1afc26d936120aa1344248455d8e321c0c81a860d04de16a430185bb007a0ac4204870d05da0774007828307be0b94170859104ca45cc0a681a50443028c11082310ab3280c4eb827913e1088605382211d3219a2141c7190c1a180c01e81e30e1a0bb40ee802d0506029c2c890c50ab2157413e8c0517ea1d1c604455d970a2dac3b08b788ab343142ae8b2085072ad429a82310ab21734141820d16060cfc583428396c62c141418b5e8b9b37ac2d3c25528e9156686283b916d50ac6386871905620b7417382a7035209bc2ac823307be321c6518c7d07724cba176c5bb0c1a16a417682e70b4e1c344bb45a7807a15a46458559035115a6020803d00a6156463b85cd192d0bb62d386db0d8200f40ee8017002216cc2dd85fd0c161ab430193610bee0bb21d0c2a3074201a2176c6db0d8201040098569117e493439c91530e1e1c34a4382ed02f2077c06d45f789b2109a2e6c233009d169e0ee85b30c0617040e785698ece081c16f89768abb0edc5a48b470e9e138459a455985d2018413782dd043e08cc88a453796562c241408b1a86d70e0c29b42ed85da170a102c2050b850c7618e836a8a6f14dc893453d876e18a414183028a4b021c02b92468a47143c22c8acc8a4308ec2b4908a872f03bc1cb855c89df1ddc1cd44e7894e14f20b1d3af02c61f6440244c98d520e6a1fbc0210022038217fc2ff07ed11f60068e808157211405543f78d2e23621c6c6c304060bda1bcc451244d0c7e5f98c2b068a2f8217cc45107ed0bbe20f8ed683ef05b493e413d88961e7a07fc70d08a6195412392350c32338c2dc91bb09360be207ec24104a6493c0028001044e3dd47cb40c3a6fa07dc438407b8246166c21281e9010201ec7df847b003e0bbc061407b80f603f407f8425024602042cd847b09de0e34a4a852102fa139c3bf81c1029a3ef4329877309d61aa4480817b003e11f4a6b81e9203e453c1bc818d0dda04f42d3868d0936127c2ac85cc827b10942cd812308f6007c040807b09de0e34a4a852103d2453c1bc818d01fa03fc0be84e70efe07040a686530ee613ac249817b203e16a40ed81d7070e04f45b292e90bee40cc9b9413d84723cca07ec4250246166c040847b071a13bc3b98901063e13ac00f847d02fa07a47ce9171093a) (ReplayFast.packedGroup 6 0x1e7e20584131c111e7628684468f3309c45cc47818496508a3bfd0af1e911dd63ba8e0c8e73178c39c477d8e263caa3bace63228a3c2235ec6bd07fd1dce05a8f270e551dbe31e8df28ed3108c01f87688edb0144872476b846e023a3b4c4af023e250c040911103b6039a292d11112c90d3e125834f0c3507660ec85248cff076433f40e983b203a23b3c1d922391d4e0ec926e82030764080473983b2319a39ac1d912ad1cce0ec926c8e5707646b4471783b23daa223c1d9088d07560ec81d480570764015451b82c2058a128c423232d089e825955c82c71f844848fe7025e1ff4113822b0a3609440b14709807a470c00e811f00f11c0638c86ff8dfe08bc79c92c3124e4a9c31484930ad6542237fccc310764c1c93286290ad64e8237ed1bf1d311bee05d93608ddb4c4c41d8639a0961f8407542ad806e102c63689230c520ab2118c231088513ee82584fa855b18e42b582ad00511b568a790fc8d93307c86446c3aa864faa27dc83b256d13de003883886731bac19c44e790ee3642260c71109cd06160c284f70fba2124260447f89f611fa33ac16120ad145633a85148d7305949e046b784aa5054499443b888210ea359c18102ae41b2355d3c1111e144c3b44349946626e41a48a228bbb1a042ee46a983b20ecc937469d83b240f49a487348d37465453a468f806a003404842d386ae0b4a345c2411d151a1617282f107bd19b620588f085a71a74169879d0df519ae12c8665806e0fd2331c3d50f11181e35f92088bfb0c9476245e1806e25522efc4d50bbd176e11b80688ba7103c2058df08ba300dc8f145cda15e3d0a2dbc25504ba391a2bec2e32671122628284888af71104920417f865605fa061d145018515e6118942889b305d443743e387c613622bac249254115a62be85748ab7115c550453786b62ee2210c74d08410fbe01a83ee8a5b00dc1f640f581ea25aa295c457250514a622590428a23017441b44ef8d4a13ba274c3a90ed5125e08c9420892300d4a3344898d0615e2243c03528a911ce11d94f488d3114c76a44218c5231721fdc1551b050fbe12194ae87cb08dc65343db85aa1aca153c2a724750ef60068e9702aa39f21d0c23b274d0e6636d88ea858303bc160438d84764e4a1b4c6af09750d8e10e83251db50bf612e82551c890bee1128d7285db0b847e142d385f60b4a15ccd130a510a0e0ab8ece84fb317c9834151881a05420ecc3e50b82231a0a8c15103b1098e79693c683c7046c6d241e19f4614aa0ecc0390ba5034e22880d2835f19d49cb415f8f9604120a0c167031e49c2096c44d0ca6078206dc0410592092c0b88fb4815b046c25581730c0d00b615a80bd26c1005e05686ff0e1e057c09681e3008200f40ee80170022003c2dd85fd0c1618343018263005a0a0c2238fbb014a336c0a092290316064428a80f702f21a2c13e877707b60e3406d402d8572098c0d780ad0e1e057c204812d0082077401685bb0c1a180c90982ed02c207640458f7f1c890bb64a08e5100d208348e942b984c602b4387803d03ba16ec30686031bf6484c6f7823d0c6e280a131c1af02be102486585a902be102474c85a90c1a04b42b481af015a1c3c0208013029a05840ef8cdd05fa3c820d7c0ad0dfe1c3c0af8409025a010400985bb0b5206bc6768ceb1d4a4d841318e9883c3167c41a41af825a16ec056870f035e00f470481dd0c1a180c79181d924263c120ecc20d047a275a0d7c15f081216a474c85a90c1a04b42b480ad0dfe1c3c020801302b6356c1319360815b057c204812d008200f401685bb0c16180c37785a903b206bc0f08363015a0fb440c881f104a3e8423c8283278e0ae4176815d133a352c6e242ed8a86370a056c1d9035e07841b1815f025a0bb4020803d0b76182c301847908120a0c9c583690cc6421466380ac86d3331c70543638c16180c9e741e182be10240968041007a077401685bb0c1a180c2d4836307da208c4ca84091d324b74a5b80a7281a07821b1ceab1e96383c0ae952c85fb1b7c1b442bd9d6615bc75742b184663a32140c64b005103de07b88bd1d4907660af8017002217f43058603035e11a42f08446835f057c01e85bb084d057e0ee860302be06bc2c581d905ba0ba4103894f039d076614087050c0607740af81af03b2004c9b0868f039e135c88142818c060774020812d02be06bc2c581d9007a005c00880130b6616ec30586ad0e3e1a1493686e10d1e11542ad94870576077c0bc8ad2835f057c2ce81ae84c705340ef85111e4106be0d7840d035e00f42d985bb0c06170420a8e0f04c6382a13ecab5074106be0d7815f0ad604b4020802d0b761bbc140827d0b36057a13ecf3f1d4609f47a0428182be078c0ee802d0c0616a41f68e9910320534412828105621a3c0e784d709ca2a3c60842b1825a010401e93c71ba90a062d4802d07da208c4ca92dd0c0618340d7815f008207747298a4b149a277c7dc827f053a166c74641af82be010401e81dd005a16ec30686ad0c0616a414081af083a29344ef864b0c9e1764527877509de0a8c01441af8ad61bbc0d7841707da207c7e38fa1107a35bc6eb815d0a590a060af856b025a00f401685bb0b520a04704841725c10a06301815f0ad604b402085bb083a0a04752892102b63c8c3878f4b0c962932140c41d005a)))) (q (q (ReplayFast.packedGroup 6 0x3b602b8385029a03b423384131e923c14704879f049600bc0f981ee88270534112805702ae0464209802f08c221e47a683a110011186209824b0c1207bc3d2883d08c215cc0f18ee2823301046df8c8d1bc202140c59177016a369421b8e05021e0464055c7530155119e02b87c902ba119c4b08e8a81db0e140a6805708ba102c01b85270be21dfc12580ed10463f1c3d3883d03de1dbc98345f1806e102c0a6805702ae117c11780ed10461e9c0f781e30085149e1c2845d0a4e1dfc12585f104fa18a432886150e1e3e7c14046518816204a2f8c40b00ae1bb407d452780ae102c865845f01e613ec292c51f103d13ee62f926488bf4b0c28f8926870b015c1c284fb08be42b4704445f8592015c08d81711b4a039424990ad08ba37bc7068de10c1213e470786510ae60aec22f44fb870a015c3e490ad08cf015c6f78dd109f649ea1c2c40b11a2124ca02805720d6102c74c85a90c52117423380810efe092c30a870f237a0e12233c05720d6102c74c85a90c52117411780810efe185438790ad070b37cc3288e1c865f49cc1c287a881e708cc6e640818816432c93987a920d6015c1c2864f1b99015e481805680ef08644b1405781e609bc1528077286a08642f4845d065e1a2c0a68467159205840aa8117129a04dc85180810036016402b89891dba42cc26a925288cf09147e6432f80ee03cca1a8219007a1174233868b0a4a1fec56483bd0036056c0b08ea526820cba292c0f300a20864122940d12c618a412790a524b5119e03b80f3286a45142f88e28844f05840ab886081e703cc113814d022e018403b80c10a321494034816102aa119ca1a87fe844f01dc28c852500d2090c113452581e6045c28c80770d160e7c08b8da5286a3b0ca2187d8844f089c047451b859205c495f451981e6146403b864901824f141a8c3511075119e211852481e701dc2f88077278a20e47be883b0c82146c233907108463a3ca158e251f0647ec079878a89cf18e4273451b88ce1a2c28d80fd00ed146e03b852700ee146c9e243518482412c04680050fc224247f3822b06a2058a28dc077048220ec825808d000a192483884232856146c716468b80ee089c4b7451980ee104423f446780ee14642338e8b0be300d420895208a4f00d4208869088cf01dc07e8467029a00f428c85f1018a3a2c7228d3102ba00340ad80551e0a1424034936d0a4e453c3fd45f180ee1044348800117bd1466a1a807688ff1924120916488cf104403b8641273a50d4345916480ef12cc23385190966451403b889120e2403423f451980ee12cc8a2955b04de01843ba888d1d5200d449b44b38822117403b865f007a18d45ef800118da08bca9791a088ff38c40ae8e708193086409b4077819201dc233d1e117bd03262088f25019201a431a8bdf000210b2064c0772886094406442ad8fba21c2064c41100ee224406486ed1e0a055c0b0886f1d850326a1e8037029a01dc31a8bdf27a6520c00485a9092614641d2925f00d20f94763407780ee03241568247228a0864229803d08ba22440a6800d010e14243fd801b0f263f5c89c818d08b6111c39585f92a7d0ab6064914500ee0ab4898900d1c510ab68a287010c6a40347138f38819301dc22e80c90b7611fc156889102b6003403488210cc2119a23fc0c9232e102488f85bb00ee089422e847f19ae18d45ef84b3000217c48cf447f81920ab68cb84090dd9032603b8061112203240ad82ad1e4a1a8a156c00d0a12056c229840b0e0201a4a05883b0b2251ca064c07701923c9474540c98e0250c42ed82ac80ef2124128889108fe057401a863500ee10fc7824077807a18d401a841118da08bca978bdf008e2cf40648a4b0ff601dc4cf447f9122104431a8bdf24aa40340238001107620e440d882507fe1af44498e2d1d4a33a491494830a5a3ad434f85ab08fd224e31a8bdf0002146421f8e8a8a33104492a883b0c6a2f7c0008519290522462088bdf24aa0004830488d843211ac754815b28f60ed2441c237076904de25581368ed73ca48798186897305843b5434fa23e12e425291bb08a216ec1a7487d80aa54347dd45d782e2175c1648117277921e60ae81571d524f84770487182c205740ab83f31cae3a5a437d37100d121867618da500d1119e38c846690a7092ca8845efa32e135488f439f895e4a920c2c4a70bdd03ce1cf80f30ffa48543ee8184909f0104a09433182ce0cc40a3484982461f040238bde908f004c9864845a556209a3cec5e50f3921062f19320906f4e3c2bc48338c9e29aa418c4511fd515469e28839104a20fc43f864108220ffc30f85510f1920862cb9026903f51049aa48138b52510429648118b3a4862407c59d2551201e08f83d502e224fa402c2330bb5200e2558b54900315b44914775aab61dd23ffcec31d1637bc8d38f048d47164403486a320e2129c59f8df68d4716446f78f090162409c3518e8a89c7138c8fd47f98ec22f123fac26f035248fa03ec17500f91fce0ae906c8fd3092494d470188161c023eed0e718d11f6e81380688fb3055c78247d58f5249ea27fc16109fd1dfe3bf8e708f9f164435047cd9c1633bc6fd476d8c521db23e5c325158e1f8a3e4cea51c1200c49a88f0489ef13dc6b747c38f261fea364c0510d911eb608b941b21451e8e6dd90af1bdd) (ReplayFast.packedGroup 6 0x1d245fa451f82aa3bc228acaab1402176457443b7876e2d9429b8bc7068e2f72210ce99083b3d3c7a591491d550d8620e84171c1d07c660581f11fa610843a88c0c86b714541ad8bd106a62fe21adc36106b62f0228acb5716f60d5c5b343b7876e2efc5b2451180924b043da809889f71bac19a44c1882e37ba25cc4b916390cfe4f989f5067e27da25ccb370e862ce225aca6b0ea229b2242ce67009e38aa23fc0291e1a1f1c787446182ba11fa140c64f05010be601f8423093a0be2016c02d08c1043e02082c902e2043c95e447f8ade13d465e418982464a4208ec11702ca167405a811d007a06e496f81890da911a678184671d890dce1b98cfc88cf00dc55140bba12602ec015446188a6104e0b4841288bf184439988d688bb514c75644138a12445a208c4951c55102e36480070006457a1ddc11b065d0e962298d48873f00340aa8e7e870b00d4a54405f88a6184c02f853886a346d465f434f99ce3394346432f8496146c01381ec855b062c35c427da7c23b120f9c1571cfd058e82687f682871ccc28a871e825f29f42ec8a7e81e727a44f285cb13d503a624780be811b1254206929322d102260b9811b008a113c25a84a31336164430390a701d24bca02bd2510822403402b408182360e7a02bc0f3278a0204046844f01e60224137805708ba20ec825812f0476023c9078163129606ac2428993008504be040804501120914a97808d089e03cc2f4845d298a468427984d90cb5023607993c501e6022404080571076412c0468c731b8649ec31786c31b6e257c6dc8dbd010e07ca046c83b209603cc0448057011a5314279812f1bfe090c4c9808f241e37948bb8162825f02140408057025d023641d904b01e6015c93d827d04760234047800503de050c0b1427d81120f44122904b24f603cc2f4845d04fa05c4a488ccd0dc20ab4a67833a855b09840c9829f037a1de432d427d80ae1b0c2a888911b96375c0a68816825f412c64c823b025e483c6f281f31ba903ce92a8081011203cc898883b209609f41da82370ffa023c27993ca84fb0204898824502ea0204022845d2a5e468432d858f098103ce04487970102015c82580f31b8e386c042904b24f6376465092151bd207cc25c83b483e702d413781c5008a0914164876b289e16d493540f3810209bc0e2804500ae091c0798dc32a5e46842f7923f14d2195463a40f3810211448cb826f00ae49ec079805708ba12140b0889081e709bc0e281f30b7620241238451223e465c13781c5008a43a4a978c7b0bde137428883d1269d022667d8081008a015c04480f312de053411d808d241e00140b1827d12ea12d486190a9125a164408d85b50c0e415213ec1ef028652320f7c04302ae29920a1c14d22ee02d40c584f302860c8c1dd41638102015c43d8dcf02c24f7c6ea40f3811203cc11d808d241e00140f7805705921c8c0b18df302ae010c9bc93e11be9058e19e864908c6058c41d422782ae010a0f7c0571b9a19241a8846281e725bc044c08100ae022407981ef076a05840ad81551c3637640d5804283df015c040808901e620149079529223e373c0b084a71ba903ce402808e81130894040805703de02246e38ca11bee08cc9078dd905921c8c70d8157008645dc3b5842f0b6a43a2044c1ef0102015c2dd84510112483c87480570dda3732044c08901e60304898918501f507be0408057011e022c01a81ee83e731cc6e3834f1b6d07be0798119846637da079c5bb08a243a407940ed8bca2372040d251201a03b402b81191c1a08ec6df8081082219049e28c6d107600d4825812f1ba207bc6f084ab030e37ea0f7d20f1326374442d8de08233015c076808108ba04641238427057627e492a88910c6a08dc41f814d0f9a21fc23493311c1d046607680571e4a37ba076d00d0816015c07681190816015c22e8635084e3ce45268a4b045e196c7ff8fbd1abd046601b845d044e07ba076c08121722f7c023863500ae1c0420586ff0e1a4c1c41f887f046e36f4053922926620fca040d00d24a2015c0768e090102015c13781a9112218d40ab815d055a04646e840ed81da102c91140ed83e6102c040909d00ae11746e18e1b276620ec825881b24e64b749aa852d029a08dc24985a91bfe0e946ea80ed001907ce0f984fb065e102c29241f3912207cc0b0840b2196015c6db85f11b7907ce20580811122015c0ab804308ba03b60c5842706da4662040c05701da02040f98f051e4638243cf823d005e55ca0f9c08101da07cc02b81611bf6258403441f3a15a020407680571bde37ec11e808f209620ec02b92b71bdd02060f9935b03e60204076845d04fa1dfc0b083b484fb0e1413e86290ca23e7c0348e4902b605547478ec722ee55bc91c43858816058422f827d09f601a413f851f206242c49aa41f3810203b40f942278d221e8a0f9c057081607cc6f98dff047a1dbc79c41f382c2117c119806881030204939904b107649942b5840b0f522094468849300ae117408d8427286613aa0f7d0af1b8d0206856808120d6015c3b740ed80ae03b40f7838503e605740a68157082601046d381191c02046c11344139ba2380474541f381da07bc85681f2870b3c147008e0883e7015c22e8def057611fa0f7c0ed0bd2015c22e840b006e42bc34887a31c92432c19785f11c49)) (q (ReplayFast.packedGroup 6 0x179419a934d005b0bc401641cf8b2219420e6c0a70b22380c9fa8539269a23741db82e5059d043608693810166073410081cf232e09ae20485ef096a09aa0e7c0b3021a073410081ce84db0c4457841cfa702015c136826b039e0d82136c21d096a1d0456d81ad0be212e42a842018636133c1cd834507be16e41d18615045e09cc02b847f0c6e28cc543834b1445073608693810166091c30a85b9073607320eec427024608643e0829d040209b2089c219022643f20e6c2470c2a16ec0e680a700ae39b47a28f57006e0584750808a839b091c30a938b0b76073410c8312839b1b542138640821b02cc0e68247021a07742dd8451232e184c2048e4f03e209ae01480571f0e39b20eec247068e077402b802922f2385a086c24704d6043213fc03d262e1fea086c345099e099c2f4810d23de09fc0e7832909ca13847de82d31422103417e427f8576109c169426b899e116c30785ff0b7223cc16f8359021b043413941cd816618542dd826b039a1cac0eec347039f17a411084b31cda52247a241cd8c2a16ec9b18427057609ac9c581cf03b607740e69153076e09ce02b821c839b18542d481f1014e07340ec83b702365464199426b8c2a16e49d588f305c20b7c092848d0c2a16e447982df0e6e0b849d584cf069a16ec2d485e90e5609ac01e81e5003a01fc26d84e101ce1cfc13f827306b601a2246c26d05350e3e9d586bd014e01a45568272862704bc189435989f60ccc043844686ab1cdc39882df0ce223ca1a2c6d3232d0ca613f86c2856310ac74e427f8d16123413f41d9a9920d620e6c6150b52338c0538361076e0d541d68359111e03dc1a2825d1cd903de74c8e651e9e3d2c27b8ee28167092c67180b30ae2092c30a85bb0bd203dc39584b31aea33048da8d368167092c30a85b301663ecc0ba80ed065102ce12586150b7616a407b872b071e0f14089873d229e02cc0e680290a32172a059c0b30a3507361c783c5049603dc395873d229e00f430a81cd03b216e41cd93810bd21d0430e8adb0966003415847418366108239ec38f079e092c39583c5022600f487e438f849603dc39586150b7216ec2d4873d120a076c1c3838f23de05c40f885e90e7d1cf612580f70e5618542dc85bb0b5217a439e82df11e61c241a3873e8e7b092c07b872b0c2a16ec2d485e90e6e1cf40f8812301b61cfe25985ca8e7b092c395803d0c2a16e447993a5003a1fea395c615271616ec15d8373884e292a07bc24b0c2a4e2c2dc85bb0b5252441e893630576109c1b987370e5624140ed81f1071e059c07b472b839e0f44a6d947f11e515c6229817512190dce1e886150b520b7c479872b0536076c1b9838703e20cb42b8472b87a20eac7f8838b03e2059c2b844c389860402380c591096b1c0425a8a850e8e2a22380ca7114da1d1453543a98752496237fc6371b211aae8a2887c897305943554443846a110a080c4590971004e00981008d171d5c345407585d201d2363c4530ef9135e2d9884088cb12aca3244438c62110a1cbc305072d0bce31d846480eb0bcc03a43118d8e0c4213cc2791415077e978930f09ae1bfa0d3c2db108e4bc40ef81490296069c37fca1f0ec61d2c52241df83be05e44c541a18ece068222fc24b08bd1bae17282f5043d1b4601e84cf040e4c5c1908078817702ec9b044b9832a1b4218ac5852249086e16d8315022e2cb205dc03d0436073405d914e891b2ab41dc848d180e23543a08c0884e71b9c13984b889cb133c27284e119891b9e5be8b670e862dea34dc03d0f8509ce1398798809b00f417982e104264d7402690fc8c3b2814503873d1411049e30e8127234512361dc869a8203123408046d389b6447a169ca51143a294c51d86d30e860b4a36ac409232e0aea320c64114a1040608084c48d7b133c1cd83b68cd306840df4113822601349ae8f7a868f0d1c33487590ebe2a2a334ca410ea2290a2b9c50b0cd115c61b080f68ab33cfc2b78f4088fb133c48281e685a30b440068e8684ff09fc2b785731e1d09d613a855884ff3c542b88f0c84e30c0c2ac827104fe284a07bc35901ee0b4423e8e531d0d09d613a89e904e2284a210c6bd08411b265428a890e7a2a1a328cc19149a1d8c328868a8d8728f4535874d14e10dce1e88387075e1b9c1b946bd896a2a243a08a86896b1d743a58a8c86e70f441b9427584fe09d44ec4421896a29ba1acc4210b950d36009909a86870d0c1ac834d144d0d0e4fa834313ed1a8e20d87908b9f173c351875f0e9a2a3235cc55104391a8e542874915110d1e5438a850eaa28fa19fc347067d1a6e5ed8bc50696301a348c0372281025e04b869118861d7c5fc447f88fe3c0a34acbd50ff22f3a348c7590eae1d445fb468b8ec61d2c60746518e7e1d5c5fd436186c253747a2430d83720c340e0431393da0c4c4f54649806e2052320ca4f0e7a294a317c9bd134626d22ecc4b101c90d4e34a918118861d0c5fb434786a60d1c984435394320d4c51345cf947e29043a28a4488cf1fc4079c0f308671a6c2ec85cf14ed0d5e1a38bda868b3bac2338f4486830d4c1a08bbc821b5584086834506ae28620e5c1cb03a600ac21986168be353a410e451f82c2147a2e5cf571d66394c7a2455182c2056c75645378b52450a293c60b002e2574399802303c914968628fd5187a) (q (ReplayFast.packedGroup 6 0x5403c806301de22fc07988f728b6145c25a85310a6a06b41888633150a288c5198a7514b20d244e78693060204ac06782be805b005403c801704ce1834016863303e101e6031801500f203c43198fbd14f903de5488aa515b20b0456540f181be116c34d845f04fd01e63198079017703cc0ed80150c16018c07788bf01be048c22d80b30e660cf41be83c501761b145428a231342297c18880f105fd01e600a860d00c603bc01e88bf01e623dc0f2801d00f206d425a40f3802a018c07788bf0b9d03be07786cd0da103be01e860d2756049c10340e5a18a149407287610e9e3162072c525218a30243a38c048167182c399895c80c7005c00a80630e3202cc06dc1730b221c8c08d82c7061902ce0319131002a018c38c801704ce22fc06d860d01ca00a409b80a70c9e044c05981d30fe220bc97840e5917e073c38c84530b9e1b3410384cf108e0b8c16f83210b22104c33440db8e32036c014822104ea280c4f88fc504f627da06dc7130e32036c23e85cf11ee3f140f340db8e3200b40e785cf0d9a133c138833f00d1018e00b801500c6036c125860d2a52099c45f80f70226173c35286cd040e133c38f80b3024a1b840ef806881b7018c00b8267002a22fc06d85bb08a2447c1a285ef0d5e129425a91b900521bac13a40db80c6005c1338015117e03dc07784ef01b60eec07940db917e03bca2d84ef096a06cc0da814701b6257436f831281b716e42d987050592036c28d80e50dd6122c3464147850207c2077c5cf0d9a081c267827105be0774034882f067d018e00b8015117e018c125860d01de465c1a2826a81df099c45f80f701de044e27780f39f8a03ca077c5cf0d4a1b3438f80b30dc21b7c0d3806880c7005c1338015117e018c88f83450bde0de425a802904ea1bac8964063802e005445f80630b5203bc07b85cf11ee079c233857d062e3db40a440f784ce00a40e6813681df1a9423e406384ce22fc089806309de23dca2d80f7096a0a040d981ad036a0d245428a231372273c4d080ef05fd044e13385cb0c6616dc509406384ce018c07bc1cd0051018e13388bf0b9e0a043668207142627a4138812505fa268401b940f00c61302056c167028d01b601780371c0d005e123801500da114c38c8713226202b400b847d0c2e178c07b83d723820d840ec8f6706e503de12384530c2e178c389847d22621c649b180f6802f005400b806d226202b412381ff09de044c1b084270bee168452541ff802a01b40168719226202b4053824703fe076c19f41ff848e0a8a056c015015a13bc03688bf0e01044e1e382190226476c14e41cf89de1c02056c01500da1c64229824726c6073c05686170bc603de07b8f670293109c0ff40f78536079c6918f89109e1752056c247039e1c6445f80170b6600b40a4821d015a0a6c0ed8ab50a6a157486280f6815b073c45f8f89015a16448624149805a16cc00b8247039e192c0a4829b042e02b2016c7190e062c8c016882e8293091c32585b3002e073c38c913f1f1202b63898719117e16442ae8525155a03dc33385d50956181c05640f78d2a0d041ab406d848e005403685bb232e447c1a2837908121b742f1912707a24d8c07b80571cda385c017827704ba082428840f7895a015c6498f131b2901b60368279048e00540a480f7238204dc0a484ef07ae516c123863503b20a340f8ca131406088c51941d983ce1ecc358820e81ef091c00b895d0cf203dc089c3c707ae044a0a4c0a7048e4d8c1b081370c6a03dc91c814908c620ec41c904b05e20764925851f218d0766a6490c682932c8c41783ad111e5324231883b1072412c86382f081ef04dc1b080a70b5225740ec86e10dbe492c28f80f680db09e412383d126c60d8400a81cf026e07c431a81490412118c41c883d05e21e940368103065e107401b92c11cee38cc8a48e72829348e4382878103ce348c1b782eb02920b4428a41f18e0a005c0f841379cda04dc7a241f18b52091c1e893630c6a118c41c883d0f4a0bc41948171059233340f88a3105c90ca68ef841c85e338748708e2085cb0a6c0f283ab223109e61238015117e09e4a2d83d109de0bc491c831305ca13bc25a42f1802a09e427783d128b622fc4ae86df05e20c4e25a81b3035a051c2f88311937626e43a289be86072bc43a38af485e30f44277945b117e12d4172c1b3035a051c3258a8913721ca455f4279848e005445f81cf0b9d09de14d85c90f6507c61648ccd257e0394a8c833b09160bc49b041dd8236036a0e7c6cd2a6e081a0e6c63d021b095450940b3860602cc29e8278816728fc13b8a12802b043422980b3002a16ec8cb911f068a12844ba86150c2610248dd82471c9e1a140f880290dda367a00ac10d08a602cc0e69381002a0b3c34282d303ba13240e742d388a61104283850526c2184a0eec5390366150200ac1cd021a02cc12383d7078e18540ee938b002a1b5452541378a02385a00ac247007a086400a81372361073e2c88420839b07340e782cf8052015c100ce6d236a3d120e7c347039a043422980b30d7e116c13381cf0402184c2f285e30b22237463242018d7e114c2d985b903ae17fc82a8025088d073e1aa84530c2a18642dc82010b220e3a0e6c10d08a602cc12393630c2a338c15b86190b7616cc2dc85e50daa109c0e781cc8403) (ReplayFast.packedGroup 6 0x2b4014818302a606b2111c11b02e207020d6c22304a606b4786425389ea37c401783b0844737c40178f03215e391c0248223031a3c32111c59d07aa1acc7628167252206f408d817b0fe63a320a9c03f015a00a40c1822302a6088c2ce81232976391c02880811d1a0574890803520da3b140bd945e84473c0c8578e4704a6088a13ac42b086e1362129c1750b2e0f54467817b241a41d2111cf03215e391c786803700a21acc762859d0246517c0bd906d02ba4dc474640ad807e060ca4c8057015a3c0c03493df29c23b12056c0571e0608ec0348f0d02c2023c05694bb29fa37c206ec62b072902b60348f0d02c21bdc11d808f0f5e3e8499d84930f5220947be87b10ace13d40568e4701ba37c485f854d082a49e206ec9430b5217d203fc0dd25b900fe01f822300fe081602b8f4280ff015c03f41dd90fe06d203fc2530446081401f81831e8a381c120897f0f5201fc44d8eda80ff165c0ee816910b614240c58ccf1d4609d436c807f09be517a13ac241043a056c1269029153e2aec2a78ac084e305a4284818b1086333c575842b227e4fd2129c05704a509b6120920e84a7088c102803f03063d1407e8e5d0b2e18c46ba8055024200f46b987fb04263ef44a48c3515d62c04127854921c5088ea188222844b2b8c56e854b15e9088ea2590af0445081601f8183040a08947a482531ea109ae1d0897e84a73d0c2ce856d1065089602b90af040a088e8da8e6a841f1ff412987b70135081602b8241110a00fc0c18f3f09ea1e343df87a90fca03aa0ecc1d90f1907fe27a81f1848224c496e41df8b5a12120eec0fd1cb9076647d8555216d00fe02b803e831b165c0ba83d500fe44ac36c403f807e3d740c68f551b32365c2cb91f31d6206b410e823d02b6408c8388e14831b00fc0c681cfa97639ac7b7816102ba055c1da8eb126e23ba20c6d1791c2900fe321803f031a076410e823f03064f946488089039d07660d693e51c2d073e6e9821d02b6093455e8169039e378a0c6d3e5030600fc0c6821d12be38420c6c08127ca38446e9824100e500fe321803e815b05849b2867480ff165c388866280b3063419680ac807f08d421181d9215610c401f81dd2642048c7de807f00b2171a0eec1d903ba108c09181df080a52ec10484af038e483c3d887ef0b6e0a120efc2051ece1c2a0ecc1dd20e252ec25781d883bb1da44a194bb20e207662d481c7186e0732039c073241d073e27e901b1141073607e8e66838f03f471541b7804e004a0c1c057030506d631882590c4106b6388806683073c3c7ac81831e8216b48578c211cd1069e321895e83073d64787818301fa39a20c1cf0f0482190ca5d93f11c2505262d68037048253649a3414784823f9c12991f712a5050e17c85b11061013639d804c81ef01d405040bb84aa08cc04bc6390fd501b611b94f280c7393c39886e5088d01366209381117e0d5404b40198e760064036806300ae36547a080bb1e1e18ec0a181690a12062c42d945726da3abc8f7804d07e60ee40ad8ad105da0e8c1ef943b06360c64181826d01ee14c457141439dce3c3c01b804d07e604ce11e85a6809b3c3c31d8d951b261cec38c823322f2384c077824b270e31841e2804d0d5502ee03680571e82018c2298019228a54fc6588e1307e608dc773803302aa0f9404880090f52209415d84028167055411b83251546024412787b10f522bac3f28f7902f604ca031c06d003202ec02b8f411ea600dc0a183f302c202cc78783b9047a18ec04880630f6102ce1f9818b228a19b411b880d1d5e046c05941439ea636546c9818b02863c3c11991791c26210c21b9177015a3abc19190f11f0a499a0a1c18b07a21fa41b69399241502ee036801900ae3d047a98ee70f1e3d4c05d83fb07e502ee7a9803702ae02ec7878233026f24c404840bb9b2a364c05d412589ea044a078c84d114d01b6078806c822718ec35b40f18c7603c2036c12500ae1cec00c87290c6601b47818037026e044c10e413788a61c640ba813709e62432092c06d0c66015c39480190e764514a9f8125043901b602b806d1e1a18cc27a81378ffa21dc99841278f1e13f47724125884e0aec6169153270222fc18f406d8032015c8a2806d024a08748a294e71e263842092c019228a18cc394873b0fd23fc421382bb1859044e042823701e605a4a00818b10b6515c01380131d1a47bc0ad809115be2a9c2a987a881e708dc76285fd09fa05543e940f184aa18e40c140ef8e6e3fc40c98aea819f1024a1540bb8fd2098412f824907a20a8c04283cd0b5e028402d915118c21c5c38286fa8167059425c81b6803302cc00c80bb0e7646d465f801481771cec2f482fb0029006639d801881671cec2f48225002901e61338a1280c71fbc991402d84ce2b0a00cc1a90029005e27c8fa4802b005400b806304a20b3a00ac063007a005c00a88bf01de00b408b80190e061c643898173094601e43469361038e55143d685311fba17ec18640798d0a173a00cc063005a005400b80190bae01e4078863303a6201450140798bae03bc05980df08b601e200cc02d00c6005405d81db0592235c81b86df0032116c33f40bb8c660054306802d00c602ec22d87090a4d02ce45f84b480f302cc08b803d2a3201e430086110286111a03cc11720a649ac2ef402d805a))))) (q (q (q (ReplayFast.packedGroup 6 0x31e203fc5ad00fd017e02f80070e76032c7aa864700be001c39d80cb1e7e00dc6c48d8d0182048c0308241268e19944d087b10f52095c08287ef1efa1f148fd839701b20c2414440cb8076048c254405f800e042402f86470212048c00380cb029a0382065c0070de2042428b81230e76268454380cb02561c941c080f90216288c0668a588257145c39d8a870196059c3924109800e0424323811082130424088d1b51e85042606085170246001c39d80610de2050c3c781c1029a17c4a74811113422a1c082871b0f8a1b6c3708109151228cc1ce812b041d070637885170e7606964dc8a8702e21c920a1c6f10a2e1cec92f84b1150e1c94794871a82173abc73f82410815032e39d80cb1d5e3a8c15e84f50d21038602f86f101c20574065c5170e762a4457980f915b2125406585590a5e3d0207cc3690d5e534a070ceaf03fe3a8a02fcf431eb210342308eb0805b0f3c1e282f6800f015c00391c7005a017c014858b01c233bc229870d27ea41c410e85b708d103861288f031e1a07a42c591c71c8e03841ea81d51d1a103474a40e19e063c348e3821d01f24f841fd8ec480bf00b4003805f029a03846778503043a3fd40e540e180be00b400391c7021607342c583d5029a03840c788ce81c3003430481f31d59017e0168007238e038402f90710401017e83891c719de114c386857f27ea140c7fa8173043a218c11e85030d8e126c0e081a5006a1c342d2823d124a1ea47be80a300be0d448dd40e1800e471c070810b811a39b2070c27b005a001c8e3858b0e1e0f542d287850e5a03840a18f6f197d038613b800704f600b42c583d5238e1514091870f0216038479f410b8216397413ed2451c55042e19e806104b218dc133810a84ef08cc13b427b805a001c13d8251043a08f48e381a5070a1ea47be80f9014509ee10e823d04ed09e60468e5c84ef00b48e280070182471c0a0827722ce028a13bd1c7006e02443d490df0cd6399a129c0370122437c3d441e982ba055c13e8e8c83ab471c72393e11d8a13e408bc051022e05c40dd817b09c6000c83641cd8be24f8435c41cb82aa056c77593e11d6507260c781ad82ce06f20a0c1c127c20692093c14106464122016c1ad005a3c44786907129323c0a016c1ad000e161409191c70a8a0184016833d04ce049c1ea85b70c6e042a016c21d047a001c8e3802d1cd63d5433590711e8500b600391c7043a08f42c281230a8a00b47339071110a3972016c23d005a0534047811d83ba1ec2016c2590c6204740ad802c823b18c4030811d1f320964318823d0f6e1eec48487ef25660d7414341ad800e161409191c70a8a01841338127035a3c442db81c9067a0f54315810a839308740b081c8835b001c8e381270b0a048c2a28061035a0cf41ea82670b6e042c318808d1cd5042e5d48b9f152a15dc18288650216234c16c41ad800e08740b081ac83933c4410e81c91d1a00d406e41c984764f8476284f92a6224aa0d6c23d238e06b208ecae3023a2a420e0ce3b0cd63b6a0d6c08f0f523df43d8856720163e6473541a59c56057e3358ea282a33d540e68f0c824f00a47ae80fd1cd904760af857682230b2c2ec40ef8e1a0b4c7fa408d84b208cc31c83f50f6e3bf2003c03f04a2001a00ac0151e46055476e401582c20a0a003c057000d004e7bc8fee800f00fc00380291e8a00dc6ce8d9f1eb63d142068637007a0054042805501de04843fd82091f7a084c4348c55129216a458080a522a2155c0ea81c9002630c2003c123000e0234229859d09b20f540ba850728f21262046c59d000e114c38693f51c0608740468f031e820ef431b811d28561024118408d843a1674229870d27ea02340798f0e811b08742ce84530e1a4fd4701839f047a10343868453200e10ec2e840078b3a048c003808d02a20f5438787890f0a1b2c0888f031e823b6c7518127037e05ec11988748223044409181bf02f649343418681097617040d2823308b9069631b8c2f186a147462940e181c2103411786fc82a308740bc81511e063d0476d8ea3047a4254860415182f208740dc817b034a3c3476281511d19069610e823d08ba00dc10e840d101a539c757408d8b3a02341ea81670e1e1e148a9824b07150236003821d011a3c3c7a08f531d5e08f4a04408d800e08740468f3f1d4600d4a7340a39e063e6472e408d8d72167409180f90316015442181bf0146033c0d28f0d1d1a13d4046880d0dde08bc63041a58d72087421b8087047a19242e884930b520ac48a88777278613b40db814a81f31ae410e80f902233c349228e8c81f308f4070d2730f523df420686491f3202b62088e66800f167409180ad01c2001c7878f411ea63b9c3c780f90c12087207cc157006e08f409b40e19a2235d46c78d370b4a181c0f481570e1e124c204821d047a1922003c807015a00ec2ce812301c2001c042903900aa1cd407c93e3037d03e61e581a51ff6028a070c03b0b3a048c19581b90382413c1e5909321fa453c01d80f902222644070849f03b646ec0e54007843a17c4003811d9e063b6c72e823d0815001e2f8821d000e399c1fd8e3a800f49cc3d48f7d000e3e6476240ad8b3a059405686c50d82363c69b85a50e1e087431b8161044a3652056c2d5023900fe01f80ad0307015c78841538f1a2062056c057007e) (ReplayFast.packedGroup 6 0x15c73f422580ae38ea10ec0571dd1086e02b8d0e8427015c773420f80ae3b92100c0571dd507fe02b8de283f7015c76241f380ae38420f4c0571c2d078602b8df083bf015c71541d980ae39a20eac0571ccd074e02b8cbe83a3015c6e041cf80ae39aa0e6c0571cd9072e02b8e4681df194c07741c792d2157a0e0c655242503b622980ec82870f740a141b38b0a4a3a0d7c035154506961d989c881c7272407141a1a28a001a0c4c1d1000d05b66e287a11bad038e2b285630a16038a0afc65f007d05467be81d881c7143407a40278b2205cc7ef84ab023601043b880e3037246dc01383a703410526052800f092d051e284816d0ee5010e0aa80428287484c408949b053e0c740de4141a45207e43f1805d1ff100ee0b9811b007504d60ab88d081db195438695010b1e186467185a50a72168c076412b84c249a2093c1730956164408d872309e22044267412189fa4a3208bc6c10d5104460ba91dc8217090c1c24109815e060409a885d253904160ba87ce81fb454c1c340f99f120a62070c70f01c102e635380b881eb011497985bd098e0fe2079c7f11ff5038632a8d6281a3055c27c80d081b3159c1f040d1846e4072067c02f0729033619a86e906b102f61e8818b24160db408a8c950036381205cc50f045a40a418a4059866202f42de82450a1e016405c86a6819753040f640b3848a52d204cc44f0ad1005e3c687a92119001e003865f04a2005c05d80570131028e01e94188133026400b80070cc24d7c0c48807081a02cc0b38e8d01463c3204cc01700d202648e38f0f000e19842ce80cb1e1a09c407940cb806e005c04c91c729ce3c3a04cc099002e02ee02b8f02814703447624099802e026402b80070cc218a405180cb0c123c3474685b7217a49ea051c037000e18a4788823b1fd9026604c801700d200dc0038629082e10b204cc0171c8e554c034401780ae028c02a803d0ff6084c00386610242005c00f8d750131028e02b8017000e18a405191130f7502660918098802f00dc05d90af019a005c00386290cc2033c065880518d9033600b80bb215e114c02a803d000e19843fd85970e1a032c109821d0d5608f421b80cf200d032e229870d0b2e007c1258cef26be136497391530a0e141465587830d7e4d8205dc057006e005c0038267236a08cc2db86610cbe165c386845327ea38ec551821d02ea092c30494c7156502ce003817503121982056c0f5108d005e02b801680771de46bf4017800e005c39d8660802f001c00f8123002e3d146ba827900aa00f409087fb0426026200bc03b00aa005c0918007003e19842ce803d02421fec10980ad047a08749af8807037e2524337867d0976181a056d42b0812015409080070cc2048c00f80ad016620346c780988167015409080070cc2048c00f8ce7013102b6a15840900aa04842ce8123000e007c30481fb0be2192424986070133252473d8aea8077005c0038661007608f410e8609011a026201dc03b011a399c206880d0282055c129409984fa399a01dc0070c5246d47338e690b6e43da00bc65f000f005c1288057002e001c00c803b1e06471c2db8e4700a2358404c403b802e094402b803a80ff0ee405d403b800e005c00c803b19de08741dc863b017500ee02b8017000e00648e3808d1cba399c8c98e3b27c209f200bc03b0306015c00b907100763d540e780168077005c83880570076005c03f80071e1a1da40598e8c80ff18fc003403b80ae001c00b94bb0ed2054411a81c70c8e121a00bc057002e3c44003863f002e3c4411d80171e223c0c056803b000e3a340638f0d0b2205d403f40c78c7e02ce11d8486815b005c0038f031e2208ec31f8c331e1a4874701405f8926192201dc017000e3c4431f8007002e3c4410e86f30476476478140178076005c2e68e6a802f00ec120805f002e05d4a2180ad0b22048c85791c7245a3a8c76d8f41292e22a2056d44b1cb9005e01d805f0482001c32380b3000e031c05690af238e156479f8ea31db61bc400b40ad9cba399c7158e3b298e02b437884f903c243c2063c123000e059c06590af1e7e3a8c063920a8197077c72e40b38482001c3239371016642bc8e38f3f1db63d04378815721c2537a059ce5d1cce38ec01b86f102ae255202fc007043a1bcc11f83b90c8e00ec39d805f019603341cf85e11cba3a8c76d8035016503362c881230a1205a49b6922d01c208747348e2b02b62bcc56881af0752131411240cb843a001c39d80cb02e6469c8e38e3b02aa3f0202fc007043a1cec39280cd0d72017c2f840cd8de6301c57981b3187e03348e38fa71cb903367d3855880bf4f840fd8e691cba1f1c733403b8222036401d80070c8e017c2c2824101f205d40a38127019a057a07cc0070c8e024c0a386f102a1031e37880c681c31614091818f02d206e206cc0070c8e087437981468077017c091803b20e6017c01d8093000e0544120817127c2191c2c286f102923b6c27c8157157a2bcc1bd811680774f8401d80070c8e161439d821d077208fc37980d92a9635247018723085625ec358871d0db60c9c4c68197123603945b581d309a2086a06cc0070e7617c40d2405f80be03f475880352359031e06c837b11ee2a4c55e80c716b5036654e8b8715e6031c1ba8bd6819b191c120826d001a1ec457187ef0eb6)) (q (ReplayFast.packedGroup 6 0x21dc0da8def0e420c7c6fd4319862a014400e8dd71ba2107c18c8dd509ea1ff443b81b51b9a04c4a4a86292662376a18cc01d27be495c6e5431585e60c460498f3b260a10347c38df685e701448a587b91052501c9ed8e0b22961ee441487bb10fe166c1888def04b2014431b840705e61894707854b06310c461c284090a850bfe38c84648453078c1394207892650120b7c449083e08a2097c41f1d3d0426316893281ff1274a91401da336007203bc15b1a8d01c63158cd880b310cc9c5812e803b007403d807702de01c46fd8c8b191a016400e823704ba0cc41c284092822014487890d71c1218cc07f8e0e80e3016400e816f00ee166c0388439020e0cc2038c01d02de01dc02c809300e20cc432b87e880e3166c22682671f120f44124865727f201c42ba8ff1040e039470740f98e5215bc61d407780b24f6c00ec01d02de0a1c02c9197223e1024253807703e500760c4810900b205bc0608277000e048c13781a90126091c01e82190f82007484880f923610426003805907a20924837936308121db203bc6970a85016617f8109006a0c440b78077050e01640f993df094e113c18a81e907de09cc0888322862b04240b7803506220bfc03b828700b207cc9ef81ff089e129c36c82730486042c34c87b10512159c79886ef2a4d0166084803506220bfc0b7807701ba09cc143851705b2030418a81ff00b20d6a18ac4f90f1a1f5203bc03503120c5414180dd04e641bc03b8409049e434a18ad20704e60fbc085827f0f621ea41b190fb0fca3de40b4817b08e608fa17fc10902de0b1c0c4820482130bfc0b7803500f6383420f836f02120c54a758df685ff0bfc4c1410986de042217fc07b05fd0e0611d910485ff102417f836f82de03041b7905b06550dbe225859527f618a40be9315292a0e040b7905b1c16383c39483ef06de187c0ba8877299a242442f438182de416c70642ff881200d4084831502ba0bfc6fb898701150bfe060816f07160caa105c9470b524112084c16f292a042470d8e091c3a166c098881d0c52386439483ef1bfe0f44a6a861f1bca22040b387bd037a0974a404109870213d417f815d292a05bc1058e0d1c46166c09887290ade04246f4904527162b8461d816710ce0ed437a8c38841752540b7820b07170574315905d20890e0617f94951c3e031c71042ffa92a05bc98a94b1089211ac105c0c71c1d05be04982ff260a0de4922816f03e61644229820b092648dc1c0420ba48a0de40b781f30b2210349aa88191ef2082c1398cef204e0a248d981fe8417103495d416f881a082c249816e84170e2c0ad814d05fe195c2cd844d08f2491420683790416429c40c8dff0a5a092497c438b85fe195c2cd844d08f2103401a820b0f522064048852d045e4be20b7c16f26a90e1632b93cc87030de412e80c1035e07fc13994d519de0a2217fc40d06f246d417f90cb1be50df6a03840d10890bfe8da834f06fa166c17f800d02b61f6a17fc37d236a0d3c93987a92aa61e3403484f305fd0df68da83791e7637da1bcc1bb0126048c10c91070812025412387c10f2616a40b7852c86eb003424985368623001c1884373883e41121b7c27300f637ea11ac15d02ae08d205cd229003602e20d7c257035e07fa1b4c3fb03fd02ae04280aa800b08341b480050fbd0da612a8637041a0a143ef87ed0012242a0acc25502b2000c5514363901e001a1aec1750e0e0d721b0c08104e50d76854850525e50d6e0f983598512095c27a803502ba005a1a3cecb08360d1c6f44357844e3dba0ddc07b000d065e0b984ab0a5102ce13781a902e20f4408780b30376065c2d7417f82ca046c0bf83db282e497a1aac03320123c5a1a8c4930221054e0a98faa86734d3419c8446831f18a4323803e80b3063c13781a900b101b60bd806c869f001c0f0434d800e0a221a5c23b12a50d260b880b2868f42ec024820d23150d160438509088d0c062258300823b047485d4341806e0c4219fc5331d2501e632f863700f10cee2998182866b0234745433390324d52198c08d1bdd032e370871b0d5e1ab4065432d9c1e37ec27f885129590cae0b680351ba10b860aa932681eb1b1407a40bdaad602f2036c15500d906de28584c280eb0b8403a4021804206da194cec3064f3dfc4ee4317889a0c5a192c08d03c10c8e14494d503fd0c7e31583e0863b167c32c81428637144c19840598a1e016435343198ca630d47ff8ba8862f194c10a43159be6493c70d43138f0e45643c4431183c2493c163430382ae08fa0b6cdef249e38320a8d3470f621ea443f8f7d11f6054485b8727060605b2186c2c729320a1a184c24301210c163299058860705ec9c443018b263fda0e3c1c70ac10bfe0ba87192999015e02b85f085f7015c35c42f980ae1e3a178c05720350bb602b834e85cb015c1b142e380ae54ca16fc05719210b6602b8c9285ab015c68842d380ae363a168c0571b3d0b3e02b8d948597015c66042c780ae3852160c0571eb10afe02b8eb0857b015c78642b180ae34da14ec0571ea90a6e02b8d8a8533015c7a9428d80ae3d6a144c0571c250a1e02b8e068507015c79f428180ae3d0213fc0571e8909f602b8e5c84f7015c751427980ae35ca13bc0571ae909c602b8eac84af015c6e9425380ae3a32128c0571e1d08fe02b8eda846b) (q (ReplayFast.packedGroup 6 0x14b2061c4f50ffa21dc2a280190c524cc202ac0d701a60b1c02a828903e603a40ff80d104e6092406184f505be1ff40378877202e07a2074c0c304ae015414481f3006a035c00082d903a202f40c040d781a60b1c0f980c301ae095a069c0c303e601541ac40c380aa07cc14480c309ea54a4163914d03fe4d641b040c3a29a089a02ac00103a2021416c82df03e6116491f80c3095e4d2c02a82c701a62b9a02ac1e10c6203a40ff921500a903a600081d1033a143c0b5895f04e5030e00082df03a248fc0f081f304ae03a416386310482121c0f48583018503a6000825705be074491f81f301af078411990f10daa45ba061c00103a218c412090f10f621ea443f878d09e644943938622817f160c0ca811b255d02b600081df092a09f2051c2411f4d01e61208078805700ac0dd80010056451403d81d4805700040f9802b1be6370c0518ecd1c360bbca4c8e088147166c0f9409788ae06542c493150fc604ec1af826527ee134c0d9407f846610f437f402b8056095402a904b0fc2148202ac8770dfd00ae04b823300fe00ac14e937d049e368c72d8f491b4200f43cd840928224b72015c26f000e01fc02a863704de115c9be80c319b647c4132937d040607f417482f500aa115c66d844d216a021401e80a309ae00ac06b824b017e111c2ff9281015902fe09f848f206e02fa06bc03d05d20bd450181e503ea17e435a80d7088e1be4074407f800218dc738800103aa09bc07986531ce6099c185824b00fe3952079c26f04ce043204bc637012e386c07987b110fe1bfa079c1f304da11146ea8fd11c11025e11980f304aa025a079c11d1bfe092c119826f04aa27c407986ff10ee412c3f092dd1f1e1914704411d800207cc6e183b9025a387204dc09b088d03f62c984d925221b6426e817c80a316b491b93f509261bbc1f88fc900a103c601c94070b5a10348ff40c9819201f62c8807c81c312241f140c98d0e19cc2d982d681671034118409f8c5610d204dc57b0abe14343718446812703c43b2408d8ffa21dc30f4083883e5252037c65507ba16740e0814302f2120c070870f03b603f2028c5ad2995012620783ec803b05c416483f7065e1e749b04001811a3c7c024806f1fa2014404d85810002113422a801d020e3524782401d80a2026c03793e100920004028809b27f23c7c024806f1fa20074017832880df3c7c000804927b6014404d80010092160422a81070451007600e80510002026c024806f0b0211540838dcd236a4f6c6e8406f810601bc04984931a9610343d54093810600dc0008051013601242c08455020e4f84a0281ef100a3a84048408380923f4400080510136160422a806f1c12041c9f083571bdd01be03780498002014404d80490106466c1d281f28107014400e80828093014400e80490107095c1e08051003a21b412b404980a2020c02481ff05b2026c04680d103c209cc2c2808f823602ca041c08f0106014404d93e105aa046c2c2825d06ca08dc0598272811f00bc1934083811a00bc024832703f5012602893e10135000629980490002014404d801d0126020c0c182bf058e32e48c68204810714cc024800100a2026c00e8093089635246ec80c91d250126000805101360074049826f04b2012412083650106095c0978151006e0caa041c04904b209041b28c210b5209bc028809b0002140c861808306820a1a041c241027a40cc0a686ef00f3023c7b992b280930004028809b003a226416381971bb10006049809f00020124017811d023e096444480830f721e9403c8fd102da0d547a4416d823a024c028809b013e000408f8259005e012404188890f6e412c03c8fd113ba4f841a3826a823f027c19d811d1fa2000404f85330a023c2208ec09f003a0cfc44c8001813e014400e811f000237646e68c21023a16a41b9832a8003047c0288fd1036a05b400080371f2e38340ee87ba82db06d408f8fd1013e01448da816c836b047c7e88051013e0c446f7411f813e0144192409f80a20074049809f023e14cc70d8eb71fa232e47a4417f80a635da08fc1b5013f027c299809300a200746ec82c71fa24c14706409f8a66047c04f802f00a2026c9f083270439027e08f853300a2026c04985811fa24f84681809f197211ac843847a823f14cc028809b003a024c064c2bf103a0c5204ec227011d01be02881970135014603d801d031201bc00e81bb00f60274064811f043241bc0918189069209cc0b0817f00a208fa0bfc17f02ca497c33c86bf0d82203c26a91270c5e0b4208fc271041e0b4c0bf40c98376027403d825d0192047c10c8189069209cc55180d1006e0a0a064c1bb00f600740c4805104f5027604e80c903750276838807b003a01be1bc827a80a3014412e803701264c14206940700de435c413882b105a18cc40d87fd10fe1ef41f693550c4e027434f85ab09021aec36b43198476060a17fc58d05fd0c5665c8ea885e701647c8409ba336026a114c01d066907de4c9815524e608120dac53305390606a738272816313d4994409b803a06d412b8289013606040ff914d050e554c114409b8a660b1c12e801d04ae026c3de9529050e43d4aa981f3016209ca0dac01d05e60c540da8e0d1fa237620dac31506323f447058051036a38240fb92571bc106d608d859b1fa213d487087fd10d6) (ReplayFast.packedGroup 6 0x46720cec7f52452162c0ca85630e5e4dec3f1417f801a08d41384123821a1ca40a8403d82460a340e2802908ae01d40ce81a71d7a00f4710803102fe3d942e3909f0c5610547a7841f1845067601e8e21033a07a47b0803d1c420a3432b8f65213e48bc7a741e98c52069c75e803d1c4200c414681c50052195c7b28395014e00f471081231b6247ac27c80bd1de5071601e91791c4100f61468425051a048c6d88daf007a1e6a0d3c1231b6236bc14681a71eca0714710914526fa51bc72d8029049e10244cb8f4e838b069c7b2828d1fa2427c7a741a7851a3f447a78daf1b62048c93b8e21006605fc0ced179005105fe146812308ae3fcc766865709c20bca0a2c441087214ac0c5801b0152052c1d581448267107c42a40b1812a07a204ec0350265024e22b8d5680ff1654483402d88ae4ed2001c0b11bde18dc0168e0d000609b401580b11bde0a1c0c4812d1c1e01fc70584ff0ade1ca4049407f825a113404b402d84da00ac00180b1034e37ba001c26d00560a1c0c48457010a000c226802d00fe382c04e84710ca6383c031856f22d5027603f8287089a062422b84790b320a1c226818908ae11e42b58e0b005a10240588def010a383c031863b0e5205fa03fc287089a0854143844d0ca6062414380b1012d00b6143844d0312115c23b8653005a4c54705402d9c1e0a1c0c48457010a15143948063050e01fc0c4400384da00ac0588def050e06247068003005a382c12081c502fa06743d490f11ba245dc04e419d84da4384015402d84da00ac70680b11bde18c4143818908ae00b40be819d1bc213e43f19125049e1c9c3fe941c805b16241434003838a38346fd8189005a382c0018de1031610240588def0c620a1c0c4845701520294127804721ad000e136802b09ea1024143818908ae000c0bd821f0149000e094826d005613d40588def0482089c86f87a90122000c8a3402d81623834143818908ae06740168de0833b08b40ce8523075e035605480d504c900b60588def048206240cf826d0056323464584f9032a0354016878d037a1ea40b890f11ba109b61478e0d050e062422b826d1fc90a3e1478dfb0e320a1c6468c8b02ea1062147c0b11bde0954143844b031209a42ca8835025a0aac70586291c1e378441b893284db102405884431bdd02c60c480b1191648fa0fac22d23de148a058c2870312115c058953d1c1902c60588e0b050e06240e288350ab64a7c707840903ea00ac1558de109fa0a1c0c48457043e3eec12794150211087e02390da83eb1ca431484f5011907162cd828681630a1c2cd8287089a3834705844b005613d43c6884b0ffa215c0e28e0f065a02c46b583d128f90716143844d1c1a382c225802b09ea1ff443b88270312115c03a8659292a10242e3862b07fe529461a407f80ca2a0a004c07f0012435a0bfca7114a611c4544416f8f62159c7d74101806e18dc21f4053803e014c22a858108f206a4226828f003e014c0b7817f05d20b74147826f043e19dc2268689003e014c0b785bf085e170c00f87b3080a1344080417f81d207d49f7826c80a7007c18c81c500a60a940fa8d7b1916115c93182b302fd0c6631b84e6862b06049f28188862304746ab949903410c2e8f5818885eb116422a81b5000e473406942e5800e034c8bc80be84f30d3413c828885af1b9c5b7874f171d09a622b826881fb05d422580fc85a7115c25b80a905974fdc0de40fd81fa197213ec59505dd09e68a28006800b106c002427782da1964091423f80f6001a115c233063107de206910e827308cc002408b8dde0d2a005c08b001602ec04a828704664552045c00b04aa02ea005c277047e07f40058205011609cc12181f70f52226c3e58280811707f413b823f012a0a1c017827907a248fc14084fd02720a0c045800d1fbe09ea045c931011504e627e918880170254143802f04ee002c11f8139050653f44ee41398b222cfa005c1fd047e09cc1728155046e02443d887a90fca3de4445822b049e002c3f1813909fa0a0213bc095050e00bc13b81fd05960a0405e827329ca09f2165c0b903f909f6a73828280030004614426d8002332a135c0011991099e0008e4084bb00046e34259800239c2124c001059508a60008e62844b0004726421980023922101c0011b7507f6000827c83eb000465d41f3800238ca0f7c0011c5907960008e2e83bf000471241dd800238e20edc0011c6907660008db883ab000411241d38002370a0e8c0011b79073e0008c72839b000473941cb800238a20dac00103bd06ce0008e50834300047324189800236fa0c0c0011c8905b60008e4a82d700040ec4151800237120a1c0011cc104fe0008e6e827b000473a4123800239da08fc0011b6d04760008e78821b00046e440f38002397a075c00103a903a60008c7081af00040e940d380020742068c001039d030e00081cc817f00040e540958342001e00380010432048c88381890f82102413e8047012a091c1ec879280ab02fc02a830c817f00040f98055050e0b640e882df01860a2422c923f036e0784068825727c2046c0ff815706d208cc139801d017e05c412583bb0c0a07a43198abc81a3015414381f30576432a061c05503e613d449587e721c21ea406180eb03c1030e143803729ce09cc8708819018607a424185a90576)))) (q (q (ReplayFast.packedGroup 6 0x21422b8446811f1ca461d408b811e022c10181e108ae062c29580a90276006c7028264811f023c6f9808b0406078422b844d00d22014056822d1bea04b49ed80290f8e000a056c0cd03360eac054408f8116080c15581e08117022c04780ad1be502fe2048f36815b078405682ff1b9902b60f0820308ae0c14014800d01331c6422b8305010a113400285951e6e05d4031801d167d023e04c8dcd011e000c0fb8ddc8133023c001840d03c2080c0968029000a37d42b78ddd09f2089c0478003006e022c1039288811f4f6c0f0408b9bba080c0f0845700d22014021806d27b637ba036c03701222a8c3d887a9049e1f947bc806d015101de0028e1e80471664177401d89b618ba008c00701a5001600e801100ee008c043802f11ea0012011c101000b00740088077004600140c0807b0406106c04590cb03bd022e00e8023002200149f081db09f201ec8f58202810f01ec0c44077903a0042011c01108aa355c008802327f20074028807b0021014612e8025a932000a011c01108aa355c00e801127f232e40178005004606cc06e82288047001400e801108aa355c2c483d103924fe465c94f103b9004600e82e5003a035c00280110046075404393e10b0a03fc01280d108a20bd43ce80f52529009600e802303aa00149f081b502ba0254069802f29fa4232011c00509f2007404a91eb01a5004600e8249000a07f42c2801103aa0fec139808f003a07f4002801103aa025406980ad083604d2008c01d012a034c00293e1141a06d2002c0050022162c00e80770116112c0118569004a02640c0803700d2014483c815503b50266045812f0009022e00e808b01a20014008809501a601dc05f8cb903fa0264139918d036a026ea7e810a8117007404a80d3000a140c00888631fea33bc249814d04e644c411b81fd08361922011c077000a004400e844b004a008c1124077803a01dc0459179012e022c03d9179000a0044045844b0ad208cc00e81d1032e04bc08f800302b63e9a045c01d00ee034404a93e501a501de0028503002200747fa8cef02d205cc01181d504e602740da4023862e0042002c0110b160074075845500ee041c10c8233003a0044075845500ee162c0838219004603cc002802a80ef007412c801d00ee007400880eb2932009422480f280ef0864120802b2926008c07940258cb20852011c01d01d63b640e9802327ca0962011c01d01d63b640e98011004a161a008c01d002203ac22a85890046041c0158219239e03cc8cb8025881204e2011c01d00220964011949901e5008e00e8011103a03aa008c077004a022c04d80df002208ec07040118afe01dc74f845524c6026c281829301c604440e380d5004600440ba81a303624e241cc81ea8223112c28191e481c701dc22a9263052a15fc74f80e30136009400e81bf022222b4188411192d2171418840e18afe3a7c0718455003a038448940e38896115428184db09a2071c29c40e192220c443b08747125e243c274891681bf022c11d80771d3e026c0438025089615fc28188b11182093419e81750222533445584db06e20dfc1bd800d119622e445a88bb060e4b541c98761077d03562658336813715fc03b844b004a4c5422a85030136111c06f85e70ce6035438e84c70221037e22584550e66035626391d4817300dc017800281170074012807701160894982812f0451022e00e8025023a01dc225864d025e08a4045809780f60972045c2331f62106c1dc93f306a20ed2012c07719de11542bf81070a0625e400e805300f6065c363808b012e009413381f3014e02740144025804a037c4828fc51159025e363805308961154281844701c21ce2045c5030afe25e404381691f1501de2bf801d012a034c04580d119de114c139913103fa025c0ea93e1246e06d42498076812f00746778273046e0254069802f02aa098a045c01d012a034c01780c30afe140c316949903fa113c8c681b507de09cc0ba808b0a7d01e6a4c81fc803b1fd400e87e30b1202e40ca80d5034a025a00ec19508b200743fa813b1ff21f8a00ec0b90fea19840fc81950b0a158c892852313921fd40db91c700aa038c00e82bd097a143407a81c50175007600e81f90b0a449428681950ac606dc4e480e301ea1104291941f0fea02e403c8573022e184c30b82eb07060dac0bc80410236039c00d9228822f16140ca87f508b204ec16587e280f342bc141827f040a1bc403c401d83f21614892850d032a158c0db89c901c603d4291941f0fea116402b817f0236007485783030505038e0d4826f05ce03560ca845901a902e60ca858b283e1164042819d01c609a491484b7033e1f8c00d800f00a64d144ac81bd029644949808117112a05047df865928f602e40bc414b89a605f20a0c7e3032a12dc13240e3833a038c0a081950b16507c8e38055034e1164265934482831fd40a040e3832a162ca0f91c708b2052c88f87f503d201540d380e30e4e027c8bc818283d3052c0ca858b036e011488f941f08b202644c6897526224634139872d0b5216d42de82ed0352365c321931e82971fd40a590af0015052e43191c700aa48a400d819d097a162c0d3923f0296002c02a81e9057a103c31c8a9682970654287852302961a9c81441e9a39e07160fd85d309f2420493c41a78352231410d829b09f2) (q (ReplayFast.packedGroup 6 0x136004801d04ba007c1018241000a01cc0a84009804a007c02780770012007c00e8051009a37dc6f481590769013602780251fa201440048227009a000c05c80910f62159c04186f70b5a17d2041c01f240201a2028c04f00465012004c009003e00746f98e1b00a2000c6fe80510006013496e405180a2013a02ac6430701013e012808300120134002801d009e387c70d80731bb1013e02a80370012013400f808d01221ec42b385ad2402013c6f9408d806e002400f944901f5015601b801f28923732004c01d011a007c0048dd9004a112c02684570046010402a844b08ae02142ca912f02e603f4a2c865d049a0ce41da877b0686269a046c04d011a4044001922f0049023605f80248013009479b84090b1a112c22b84790c52002413e8003006a013412d4009803e00740048df68117062c0d6405582ee051a028cfd1004b015400f801d002242bc001844f03c20b1c12080050512008c012923703fe0144248825680a3009400e8055003e0044857800305be0b648f940258b220152011c02300a2124c0458003004a0904961808b081a000a012c08b000602e42498025081a0faa012c01d004a12ac6ec825d10462654026802505561a3a045c4a7004b00ac0458055004a000c2248133095e0232045c055004a000c224801d011604cc12e408b80aa0094001844900a218c41208133095e107c105811e804b00ac02a801f003a022c12e809d015601342498024813b0074045802b1bb200740ae80051c3e4384a30408b80a2028c0158055000a007c04e808b02a202ae03b8226813b00ac046814d00aa007c113818b0b360b4a046c15d023d022e01584f503e2014203bc457055a14ac0c590d880a3124c002801f003a07846fa8203190603146fb845700a200ac045808d000601dc0a680fb02c2010405a80690316381408781490155023600f81e1089204cc101408b800a007c6fa801d1bee080c0f0822700ee020e049800280ef13d401b90f521c210a44ca8819012217b41f840518926129c001801f040600146fa81e105563cdc6ee840911360cca011c01f003a004402a90af0045013600f801d04760462012c40d0c91008e2538002803f001400e801f04ba0b1c0118e1b04fa007400f825d058e008c70d8e1f1a1a388c3198003055637a427e8025005b093ca164025803e0074163825d0046386c1558de908ae3dc4054801b001e011c0bd9413280e1f446ec4023803a007c03b84f5003a007c12e82c7004a1ff443b8023202e388a012c01d003e000c20680b909ea0974163845700ea328464f87fd21c2539c4138819076a501c296916926aa011c2d48dd90926336c12281ed05924c9200fc025003e015422481330059007e026801f003a196c225802d293204cc001401f809a007c314802d000a007468682d905120c342cb93df03fe226c4358184809b00b4002801d009a0a24186805127be165c1ee81ff0106093c12f8261062608ec0458321031a46941398173035d022e00e830d27be07fc16f82d9014209d4090827281070a7c11784911fbe095a028c04d016218b400282890e5200b416c8591054e07fc27e808c809b44bc016c02d0022020c00e8051021a010c0e980111fa2031c08f4043805a48bc008402d803a0142004c2550011007600e802d00aa09cc229804d0b2e1c349fa81ff0086022c04e8e0304ad013601680b1005a001413c8729003a09cc02a8011046e010c045863b0c4621dc3f0857924ce52f40ff4043805a00741398237000a09e402a801129ca07fc02182f109fa1f4a016d3db000600b401b801d03a200140a880e9039e1134026810d0b3e539c11b802b0e1a03bc9fa817303b2124408f404d805a00140a887290e764f6c001801d03a2113411b804d0cae091c15b8633171101360458637016500b6226801d000a115ca9e802d10aa022c3148409009a08c41f9404d88ae04b4042844d000a018c2cd953d00ca4f6c001801d009a00ac15580db10f602b4053822100da37aa056c01d08ae04b4042844d000a018c2cd953d011600b4314806527b6000c026802b0556036c43d8037015a08f404887b110fe0e22056cddf09fa044a026c0f9006e539c053401d800a01340568dd702e20a2464d8c9d02a2021422b80991c3203542268063007a00b442a859b0776078ca028603044e0072056c04d000a0a2464d8c9d27b6054404c8e1900060df40fb80470a56379a04cc44d0191013619e80d3089a035402680cd00fe110428285071436214c9b081cf194a31fc04c814f05fe31ea026c04d0e2a034c06a8005005622fc056856f01c209bc06f859b00ca023a070c0d50116195ca3d83d1120a166c07240ad8496034c06a810d1946329422b80ad0116195c1e68d3901ed02b606980d5021a00ac026844d015a180c01640ad81a6035412584f504aa08cc87091010f52070c87881ed1bb5013612580d301aa4f6c001844d009a186c30a802b0bca195c06f808b028a00dc070404d81a60354026844d27b6000c32b802b01be17e4056808b003e16e42d98125006e329437c80e184664384113915e81bf022c092810c809b034c06a844d005600b4002810d024615bc319859b009903569ed8003089a194c387812d049618246718615023e01fc2d48e530055034e02a845305b20b7c06440cd8b2a0aac81381d0815b) (ReplayFast.packedGroup 6 0x453400e82730046009e000801d0c5245140018027013609c2013c001228a033c00140238002195400e914500060a7415982c0803b000400e8d0d00a100762cd8001003a3cdc0028027009a0bbc027401d800201340138409083e0074033804300da11bc030805308ae00ac0118075009e0d14a3886dd22da179c33d880905ed013e0009145009e000a033c001083e451400185810b1a013e027909f00cd01860008007004e013422b8023003a01ac20f80610b021634270847108da1c94027869d0c7e1b22030c007000201ac20f8409004e013422b8023008601b423780610e4a1ccc6b3834480db000422b91450006498c027909d00cd0186000845700c24572033c0711e8d0186035846f0086007439b841f0812009c026802305160a4403380a700c242741c8838d09b611d2033c00100d6010c00e8737083e009c02682ab0522019c027406b8002009c02684570046007479b80050e4a00f42cd847b009e018439b818b01520a44033c6f3051608e416b4059852a0162030c001228a000c84f8f22809f00048a28003213e3d2a01ec0930001009e2cd80010a2e0144002804d00a6115c0158023003a01d41778737004e013c75d82f70cde19ec38d85bf007a01841488297052a3002030c6f10d7e2ff41a985ad0ade35f202cc00108ae01d4148943b204a3dc201ec001228a000c159803c804f145c002801d00a21cdc026802300b219bc33c871b00021afc28b91450006009c31f86f118ae30fc3a38c5a80b3000422b802b00ea014c00e804f05ed0146000800500a6115c0158023003a01d432c859900a201563378679293655642d2404f8002062c2cd88a2809b00041558001003a008c027805500a6115c01580751b4601347b18659000a0142026c73b009901560009145000616042c685991ebe3c4c7b1404f800a000402685990cb2014c22b802b0046007403a8051009e36b2028c2f707921b3c8ad404f800213d400fd145003d013600080530046007422b8075228a000c002818b0b36228c05080499b6a3c4c6d64043800216040fa4037805e058c035402b8002016c0cc80a4804f00f41598da8804702dc000401d8002115c130819b0151004601782b88013000411b806c800f0214000c007003a00240008005004d0026003804f0002001c7e880f3006600240808f9104320824a9e8657048e0a8c02c84ef18c1002600080071fa200240794001800a0002004c259260a4f9410c400180220004011800901e600dc079802b239e086201bc001005607bc65c802b0072091c01b81cd1f2208240e040379e2600aa004c23f0011008e0008023000d004600080070022008e09f801d80f60022008c0070002166c03d80030012001c20f93db208a09649c5841523d6027c2a38c128003000491780068003001c0008011003a195c01b859527f6041c2048023104e08fc9e38002803b004498280008023000400880070452010c030801c8087021c0034011800e021c003844b00021654083843700fe072c01a8657000a3e44104805905b6091c02181e68003000400380490002004411480070b2a000c0e58051030208cc02687f680a300340ad9027036501360c08637041a1ec43f782fd05090126030808680230004003807b06290006008804d044a0124028841b000101460278006809b00440268049000e16b4351804f80f6000a026c049000e455c04b4049846608ec1124011800e004411f80030202013411780490bb50136a7e920e80931654225807f0e322cfc1b383751955004608081de800f0014008824901ae012400380eb0027114c0644011800e03ac00984a703fa124c008802f08360fac4118995009a06d496382728027001c07580490b222cfc139804d036a08dc009404d800e009c0754013800e03ac2c88049167e09cc229923703aa05ac27e815500221fdc00987a88093034403c80d1002200bc00380eb009a09cc121804f00a2030c31686f307de25540da81550091014600380eb089e165c91b81d5002200bc0aa83090f52226c0b5404f800e129c075404d800e03ac22780d70492019c253835c809306ac0ea4007800e0022021c1430cae11349c58247058a0adc66381a08047412c40d852d26aa16a424991512492429a00ec005000632e40a1830b004e4f1c03884fd0396209c0d081dd20960c0408581b280130024011801d00060124002909f028600bc06e83f304d605ac2f485170086079409880c704ed01260118009000a05b2021c17107a209141648ccd29220c74065402588a2092c2dd911f225a186a00ec01d004713d400fd1eb0005007600e8003000a00bc0b5844d22f24f1c0b688270cae206ca9e81310872050c02485a91f01007600182b3000a04f2004c23322ae000e00e800904ba007c1018643003a002401181d3000607444af825c804700240214003803a002412e801f040609040128023009a0434323805103a6112c2ca8175246e50fc29d86ef09e617cc43989950d1e047c02792dd0005014600e800904ba007c101804d021a0904002815122164384435404d803a002412e801f04060904002815100461b640e9804d00e6047a026c00900461b640e98187000a00240a884f5003a097400f82030482089c026811f009e000c05c816f0121013e00f80090406007412e80250046112487785a900a9))) (q (ReplayFast.packedGroup 6 0x142c8804f00421a3c0128819202a124c59f82e2804b226c022402180260114002804f09fa24c2009c011012e002c0288005004e026c0498169009e454c0108591204e17ac0ad82728023004c01e802d008a00449ef806e8023004c01e802f00fe01940d48011005200c438780248063004c01e800b00a20574002804f09ea029c0188137002600f41714011802600f4005805102ba001402784f5014e15bc01a82730dea08dc0084035802600f4002804f0ade1ca439d802d008a002c028815d005e01fc013816706361cc42f78ae4805f004c01e85e9000a013c0538071015d00b6009803d000a013c27e91eb014d004e039801300b2001404f809d00c218a4026802f000600b4048402f800a0184039801300b20274154804c80330c1400acf130051004e002807300f6000c0178015000201340ab8012802b015401a815d0027018427a8013002e020a009c00500c201cc2cd801f089a029400e8029002a03e2005c00b012a000c002801300ea54a400c807f046601da00cc00b2a520254001802f000a006439d803f0c520204139914d00ae090c184804101b21ec200cc013001602540018005003254a403ac28300e60ddc1404019800a01d400580b10082006403b407580ea00fa03bc0950006455c03f404180160254001915700dd006604a8003000a1bc400c804f00e613d42b7914d0102015c0084019812a000c01780050152254a009c09500060f9c04b80330032046c00583e7012e0254001840f00660104025859d0c1209cc00990ed00ae109c27584bd046e3cb42004013812a000c20784be801705cc009800b012e200c03b40138026022203bc09500060f9c04b803300330254001800500ea006447a802880270ad415792e2801712ac00540018002004c03b40b580260fa2059c01301f902c6009822a815f004c0af40ad802606ea055c013059902a6009818e814f004c1a7403f802600fa052c12d0001028e3508000800f001c3a940a18026275204fd12f000101a600980688053004c014409d8556000204dd4570001025e0008013215d024ea00800081234df4000408d90b20002045c0131d91017602e800080b7016c000408780263a4a042c0131e2d020e0098f0880ff004c0c1407d80263c6a03cc0131e2901d6009866080e7004c05d406f80260af2036c0131a0101ae0098d4280cf004c69e406580260ac2031c0131d1d01860098f0680b3004c782405580263a2a029c0131d2101460098252809f004c128404d80263b0a024c0131d95011e0098ec6808b004c0fd40438152000201bc0a5000100ae7b88000804f062c00040238326000200fc457000100760328000802b001c03140138002007ca4c80150026115ca9e88830002007ca4c801308ae54f403a859b0046001413781a9228a000c00e9263079a028402a8048803b000400f801308ae54f4002802b0002004c32c83d1002a08bc22b80751aae54f4011826f035200740508105042e202416188fd204a17744058386803f005411d8001003e004c22b80751aae54f4011826f0352361423583cd0141007e00080150026115c6ab953d07190056000801308ae355c011801d004e526400f80430322011401b8015077a05548978fdf1a160a5c02c40378002011400e801f001a053401394990026115c03a8d570b36008c13781a91d2e354401b40458002007400f800d029a009ca4c801308ae01d46ab859b004609bc0d48d0319c21a82021c001003e053401394990026115c6ab859b003a4dac0de83d10779009e00f80010026115c03a859b2a7a008c13781a9003a05340068027076a05546908e85006f4a2c050402780020074006814d0026115c03a859b2a7a008c13781a91a0633dc350401f8002451401340138026000400e8005006e007c17c829909fa083a01bc001000a451401b8427024e00048a28003278e209c825801d008a0b0410e8043057d0116000801d228a000c84f823b0d1e09ea01bc9670b6a0004002801d228a000c9e38827209600dc16a82a9059d00de000844f12ea09bc0d49145000600bc82a807d21520b8ca4e40138002001413781a9228a000c017801d006e084c16791eb278e13e441382992096004c170827280870004057801d001a13f48a28003009600bc44d892b0f521f5c3ca90d10d1d00de00091450006091c13781a9006e03b4021403780024514001803700873c4c000801d228a000c1548200806f0004123800504de06a400e86550b3a0f74a4d806f0382046c1088217269d00ae00091450006196484f80488047000422b812a803b0004011802b003a539417d914504e608dc013402b8002008c1e14027800600bc1314023800a000400e8023059e02f2011c001003a008c8a28003017a3c4c16840238002008c2c7818b02d2221a011c001003a45140018023005619540c583dd0b3a06f4045816504e6009c235829d141a0afa015c0010056008c137801d035245140c583dd0b3a06f41b682bb293606fc0b2811504c20a7c1178247053a081440682be80570004011826f003a06a48a2800303160f742ce81bd06da0aeca4d81bf01160534081811504e6098464a82390542011c10480368047008c000826f0352062c1ee859d06da526c0df811504c20a7c15080a9008a075c21583fd09ba0fe2011c0050002008c1e990fe8047) (q (ReplayFast.packedGroup 4 0x34000800700c60014029856f0e760044207800b003e0094394800b003a331c6138471011d001e0068001000a014c005801f0032003400080870016112c008840f0066007c2c684790c5241ea000c0050026001c03c800500160004a78808a800f002c00380a50029001e009800b0b36046c01080110066007c0d4840f0012019c042804709fa001c011800f002e055403480a32522017401487fd005621dc1278108802f005c042400f810a053400b40078236002c2cd801f002206a401b8043037206fc00d800f00b64f5c003814d061e08ec02f80e68043009c26640098016004400f80210092055c004811b0016166c002817104464a449c092850051008627a811b0016166c00f81a9004205340508157126a4a4403683c50052028c2b7805d0c5a1ca40464021802200cc83b40138016027c055803b1c050026034815500110036009800d0042001403c4021801a03040088021213e0044094800b003e06a4002806b00fa026403480b500110086002800b013a022a006c00b1e2600a4052804b00260084789802900160294008840f003e027c04e800d016601a40168009009100b6006908f0021009697a8ff10085008600880f10109004e506801080170254009806f0022000c0058a0d00a1004e00880970016014401c80030026) (ReplayFast.packedGroup 1 0x40568002800345e4006800b002200040028053000e018c27a8009005202940a980868013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37216 : (runProg 6 (evenMask 217) (s37216,get4 s37216 0) p37216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [24, 58] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h35 h38 h52 h55 h72 h80 h82 h85 h99 h108 h119
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u55 (R u37 (R u35 Z1970 35) 37) 55)
  have u44 := (R u108 Z2223 108)
  have u51 := (R u55 (R u52 (R u35 Z2600 35) 52) 55)
  have u116 := (R u52 Z2647 52)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s37216 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z979 91),(R (R Z4807 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u39 39),(R Z5744 u51 51),(R (R u35 (R Z1787 u33 33) 35) u39 39),(R (R u35 (R Z1787 u33 33) 35) u39 39)⟩,⟨Z2788,Z6834,Z2788,Z2788⟩⟩,⟨⟨(R Z192 u72 72),Z3825,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1216,(R (R (R Z4896 u8 8) u51 51) u72 72),Z1216,Z1216⟩,⟨(R u57 Z2070 57),Z5982,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2939 121),Z7182,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4262,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1398 27),(R Z5303 u51 51),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2296 37),Z6248,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3188,Z7642,Z3188,Z3188⟩⟩,⟨⟨Z739,Z4658,Z739,Z739⟩,⟨Z1545,(R Z5499 u51 51),Z1545,Z1545⟩,⟨(R u108 Z2466 108),Z6558,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3311⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1043 21),(R (R (R Z4833 u8 8) u51 51) u72 72),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z1857,Z5776,Z1857,Z1857⟩,⟨(R u55 (R (R (R Z2829 u39 39) u51 51) u53 53) 55),Z6877,(R u55 (R (R (R Z2829 u39 39) u51 51) u53 53) 55),(R u55 (R (R (R Z2829 u39 39) u51 51) u53 53) 55)⟩⟩,⟨⟨Z345,Z3880,Z345,Z345⟩,⟨(R Z1252 u72 72),Z5065,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2148,Z6020,Z2148,Z2148⟩,⟨(R u57 Z2955 57),Z7247,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z608 80),Z4414,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1430 91),Z5370,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2345,Z6284,Z2345,Z2345⟩,⟨Z3208,Z7689,Z3208,Z3208⟩⟩,⟨⟨Z776,(R (R Z4747 u8 8) u72 72),Z776,Z776⟩,⟨(R u27 Z1572 27),Z5540,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2516 121),Z6662,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3351⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3696,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u6 Z1111 6),(R (R Z4856 u8 8) u72 72),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u101 Z1901 101),Z5849,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u52 Z2871 52),Z7067,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z459,(R (R Z4022 u8 8) u72 72),Z459,Z459⟩,⟨(R Z1331 u18 18),Z5101,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R Z2193 u44 44),Z6140,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7332,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z660,Z4502,Z660,Z660⟩,⟨Z1502,(R Z5408 u51 51),Z1502,Z1502⟩,⟨Z2380,Z6474,Z2380,Z2380⟩,⟨Z3267,Z7743,Z3267,Z3267⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),(R (R Z4768 u8 8) u72 72),(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R Z1631 u16 16),Z5601,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R (R (R Z2641 u99 99) u116 116) u119 119),Z6740,(R (R (R Z2641 u99 99) u116 116) u119 119),(R (R (R Z2641 u99 99) u116 116) u119 119)⟩,Z3415⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨Z1182,(R (R Z4880 u8 8) u72 72),Z1182,Z1182⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z5882,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,⟨(R (R Z2910 u116 116) u119 119),Z7132,(R (R Z2910 u116 116) u119 119),(R (R Z2910 u116 116) u119 119)⟩⟩,⟨⟨Z506,Z4130,Z506,Z506⟩,⟨(R u91 Z1380 91),(R Z5173 u51 51),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2266 108),Z6196,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3138 121),Z7359,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u6 Z691 6),Z4574,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1518,(R Z5449 u51 51),Z1518,Z1518⟩,⟨Z2430,Z6515,Z2430,Z2430⟩,⟨Z3283,Z7836,Z3283,Z3283⟩⟩,⟨⟨(R u82 Z927 82),(R (R Z4791 u8 8) u72 72),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5668,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 (R Z2670 u51 51) 52),Z6769,(R u52 (R Z2670 u51 51) 52),(R u52 (R Z2670 u51 51) 52)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3602,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z989,(R (R Z4812 u8 8) u72 72),Z989,Z989⟩,⟨Z1818,Z5749,Z1818,Z1818⟩,⟨Z2794,Z6842,Z2794,Z2794⟩⟩,⟨⟨(R u6 Z264 6),Z3854,(R u6 Z264 6),(R u6 Z264 6)⟩,⟨(R Z1227 u8 8),(R (R Z4900 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u121 Z2096 121),Z5988,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2943 121),Z7227,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4286,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1402 27),Z5317,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2311 101),Z6254,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3196,Z7649,Z3196,Z3196⟩⟩,⟨⟨(R u80 Z751 80),Z4684,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1549,Z5505,Z1549,Z1549⟩,⟨(R u80 Z2470 80),Z6605,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R Z4839 u8 8) u72 72),(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u53 53),Z5783,(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u53 53),(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u53 53)⟩,⟨Z2859,Z7043,Z2859,Z2859⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z3974 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5078,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2155 108),Z6102,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2975 121),Z7254,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z618,Z4438,Z618,Z618⟩,⟨Z1463,(R Z5377 u51 51),Z1463,Z1463⟩,⟨(R Z2353 u38 38),Z6450,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u55 Z3219 55),Z7696,(R u55 Z3219 55),(R u55 Z3219 55)⟩⟩,⟨⟨(R u80 Z809 80),(R (R Z4755 u8 8) u72 72),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u91 Z1586 91),Z5568,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,Z6672,Z2541,Z2541⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1136,(R (R Z4861 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u101 Z1932 101),(R Z5853 u51 51),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2875,Z7112,Z2875,Z2875⟩⟩,⟨⟨Z472,(R (R Z4034 u8 8) u72 72),Z472,Z472⟩,⟨(R u82 Z1350 82),Z5117,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u108 Z2252 108),Z6150,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3075 u44 44),Z7338,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z669,Z4518,Z669,Z669⟩,⟨Z1506,Z5414,Z1506,Z1506⟩,⟨Z2386,Z6490,Z2386,Z2386⟩,⟨Z3271,Z7756,Z3271,Z3271⟩⟩,⟨⟨(R u82 Z910 82),(R (R Z4776 u8 8) u72 72),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1641,Z5610,Z1641,Z1641⟩,⟨(R (R Z2646 u99 99) u119 119),Z6747,(R (R Z2646 u99 99) u119 119),(R (R Z2646 u99 99) u119 119)⟩,Z3437⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3799,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1198 u85 85) u119 119),(R (R (R Z4884 u8 8) u51 51) u72 72),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2042,Z5910,Z2042,Z2042⟩,⟨(R u57 Z2924 57),Z7147,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z510,Z4168,Z510,Z510⟩,⟨(R u91 Z1384 91),Z5179,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2270 108),Z6209,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3149 121),Z7374,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 Z701 80),Z4594,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1525,(R Z5459 u51 51),Z1525,Z1525⟩,⟨Z2434,Z6524,Z2434,Z2434⟩,Z3292⟩,⟨⟨(R u82 Z932 82),(R (R Z4795 u8 8) u72 72),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1726,Z5695,Z1726,Z1726⟩,⟨Z2753,Z6776,Z2753,Z2753⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z1016 82),(R (R (R Z4821 u8 8) u51 51) u72 72),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u52 (R u35 Z1824 35) 52),(R Z5756 u51 51),(R u52 (R u35 Z1824 35) 52),(R u52 (R u35 Z1824 35) 52)⟩,⟨Z2799,Z6857,Z2799,Z2799⟩⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z3863,(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨Z1236,Z4917,Z1236,Z1236⟩,⟨Z2112,Z5998,Z2112,Z2112⟩,⟨(R u57 Z2947 57),Z7233,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z593,Z4342,Z593,Z593⟩,⟨(R u91 Z1422 91),Z5337,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),Z6264,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3200,Z7664,Z3200,Z3200⟩⟩,⟨⟨(R u80 Z755 80),(R Z4706 u51 51),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1553,Z5515,Z1553,Z1553⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6609,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1097 21),(R (R (R Z4844 u8 8) u51 51) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1892 101),(R Z5828 u51 51),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u55 Z2863 55),Z7050,(R u55 Z2863 55),(R u55 Z2863 55)⟩⟩,⟨⟨Z429,(R (R Z3990 u8 8) u72 72),Z429,Z429⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5085,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2159 108),Z6121,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2979 121),Z7269,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z634,Z4458,Z634,Z634⟩,⟨Z1483,(R Z5392 u51 51),Z1483,Z1483⟩,⟨Z2367,Z6456,Z2367,Z2367⟩,⟨(R Z3258 u119 119),Z7711,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u80 Z816 80),(R (R Z4759 u8 8) u72 72),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u91 Z1596 91),(R Z5577 u51 51),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2573,Z6688,Z2573,Z2573⟩,Z3378⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3747,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u21 Z1150 21),(R (R Z4866 u8 8) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1937 101),(R Z5863 u51 51),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2879,Z7118,Z2879,Z2879⟩⟩,⟨⟨Z481,Z4070,Z481,Z481⟩,⟨(R u27 Z1363 27),Z5144,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2257 108),Z6166,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R Z3100 u116 116),Z7345,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z677,(R Z4534 u51 51),Z677,Z677⟩,⟨Z1510,Z5430,Z1510,Z1510⟩,⟨Z2394,Z6496,Z2394,Z2394⟩,⟨Z3275,Z7767,Z3275,Z3275⟩⟩,⟨⟨(R u82 Z918 82),(R (R Z4781 u8 8) u72 72),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u80 Z1646 80),Z5636,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u52 Z2661 52),Z6754,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3445⟩⟩,⟨⟨⟨Z175,Z3816,Z175,Z175⟩,⟨Z1202,(R (R Z4888 u8 8) u72 72),Z1202,Z1202⟩,⟨Z2054,Z5958,Z2054,Z2054⟩,⟨(R u121 Z2931 121),Z7160,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4186,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1389 91),Z5187,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2275 108),Z6221,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3172,Z7387,Z3172,Z3172⟩⟩,⟨⟨(R u80 Z709 80),Z4614,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1535,Z5463,Z1535,Z1535⟩,⟨Z2443,Z6532,Z2443,Z2443⟩,Z3300⟩,⟨⟨Z936,(R (R Z4799 u8 8) u72 72),Z936,Z936⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z5712 u51 51),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R (R Z2776 u38 38) u53 53),Z6821,(R (R Z2776 u38 38) u53 53),(R (R Z2776 u38 38) u53 53)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z1027 82),(R (R Z4826 u8 8) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1831,Z5772,Z1831,Z1831⟩,⟨Z2803,Z6869,Z2803,Z2803⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3874,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R Z1248 u72 72),Z5014,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2140 u44 44),Z6008,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2951 57),Z7240,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 Z603 80),Z4390,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1426 91),Z5354,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2336,Z6273,Z2336,Z2336⟩,⟨Z3204,Z7677,Z3204,Z3204⟩⟩,⟨⟨Z761,Z4722,Z761,Z761⟩,⟨(R u27 Z1560 27),Z5535,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2478 108),Z6620,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1104 21),(R (R Z4848 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1896 101),(R Z5845 u51 51),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u55 Z2867 55),Z7058,(R u55 Z2867 55),(R u55 Z2867 55)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4002 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1323,Z5091,Z1323,Z1323⟩,⟨Z2163,Z6128,Z2163,Z2163⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7282,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4478,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1498 u85 85),Z5402,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2376,Z6469,Z2376,Z2376⟩,⟨(R Z3263 u119 119),Z7724,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),(R (R Z4764 u8 8) u72 72),(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1621,Z5587,Z1621,Z1621⟩,⟨(R u82 Z2585 82),Z6732,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3754,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u55 Z1158 55),(R (R Z4872 u8 8) u72 72),(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u101 Z1999 101),Z5870,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2905,Z7125,Z2905,Z2905⟩⟩,⟨⟨Z497,(R Z4102 u51 51),Z497,Z497⟩,⟨(R u27 Z1372 27),Z5161,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2262 108),Z6189,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3118 57),Z7352,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z681,Z4550,Z681,Z681⟩,⟨Z1514,(R Z5438 u51 51),Z1514,Z1514⟩,⟨(R Z2406 u39 39),Z6510,(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3279,Z7809,Z3279,Z3279⟩⟩,⟨⟨(R u82 Z923 82),(R (R Z4785 u8 8) u72 72),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1650,(R Z5658 u51 51),Z1650,Z1650⟩,⟨(R u52 Z2665 52),Z6761,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3456⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3821,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1208,(R (R Z4892 u8 8) u72 72),Z1208,Z1208⟩,⟨(R Z2061 u72 72),Z5963,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u121 Z2935 121),Z7171,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4218,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1394,Z5191,Z1394,Z1394⟩,⟨(R u37 Z2285 37),Z6229,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3179,Z7635,Z3179,Z3179⟩⟩,⟨⟨(R Z722 u70 70),Z4642,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1539,Z5490,Z1539,Z1539⟩,⟨(R u108 Z2462 108),Z6548,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3304⟩,⟨⟨(R u91 Z970 91),(R (R Z4803 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1761,Z5736,Z1761,Z1761⟩,⟨Z2780,Z6828,Z2780,Z2780⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z980 91),(R (R Z4809 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R u35 (R Z1788 u33 33) 35) u39 39) u51 51),(R Z5745 u51 51),(R (R (R u35 (R Z1788 u33 33) 35) u39 39) u51 51),(R (R (R u35 (R Z1788 u33 33) 35) u39 39) u51 51)⟩,⟨Z2790,Z6836,Z2790,Z2790⟩⟩,⟨⟨(R Z193 u72 72),Z3833,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1219,(R (R (R Z4897 u8 8) u51 51) u72 72),Z1219,Z1219⟩,⟨(R u57 Z2074 57),Z5984,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2940 121),Z7183,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z565,Z4266,Z565,Z565⟩,⟨(R u27 Z1399 27),Z5314,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2304 101),Z6249,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3192,Z7644,Z3192,Z3192⟩⟩,⟨⟨Z742,Z4662,Z742,Z742⟩,⟨Z1546,(R Z5500 u51 51),Z1546,Z1546⟩,⟨(R u108 Z2467 108),Z6559,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1044 21),(R (R Z4834 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u108 Z1859 108),(R Z5779 u51 51),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u55 (R (R Z2830 u39 39) u53 53) 55),Z6882,(R u55 (R (R Z2830 u39 39) u53 53) 55),(R u55 (R (R Z2830 u39 39) u53 53) 55)⟩⟩,⟨⟨(R Z347 u72 72),Z3881,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1253 u72 72),Z5066,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2150,Z6026,Z2150,Z2150⟩,⟨(R u57 Z2956 57),Z7249,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4418,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1447,Z5372,Z1447,Z1447⟩,⟨Z2348,Z6289,Z2348,Z2348⟩,⟨Z3209,Z7691,Z3209,Z3209⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4751 u8 8) u72 72),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u91 Z1580 91),(R Z5546 u51 51),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2519 121),Z6664,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u6 Z1115 6),(R (R Z4857 u8 8) u72 72),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u101 Z1902 101),Z5850,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u52 Z2872 52),Z7107,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z460,(R (R Z4026 u8 8) u72 72),Z460,Z460⟩,⟨(R u82 Z1344 82),Z5111,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 Z2197 108),Z6145,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7333,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z665,Z4506,Z665,Z665⟩,⟨Z1503,(R Z5409 u51 51),Z1503,Z1503⟩,⟨Z2381,Z6476,Z2381,Z2381⟩,⟨Z3268,Z7745,Z3268,Z3268⟩⟩,⟨⟨Z830,(R (R Z4769 u8 8) u72 72),Z830,Z830⟩,⟨Z1634,(R Z5603 u51 51),Z1634,Z1634⟩,⟨(R (R Z2642 u116 116) u119 119),Z6742,(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,Z3417⟩⟩,⟨⟨⟨Z161,Z3763,Z161,Z161⟩,⟨(R Z1195 u85 85),(R (R Z4881 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u39 39),Z5883,(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R Z2034 u8 8) u38 38) u39 39)⟩,⟨(R Z2911 u116 116),Z7134,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z507,Z4132,Z507,Z507⟩,⟨(R u91 Z1381 91),Z5174,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2267 108),Z6201,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3142 121),Z7361,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z694 u16 16),Z4582,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1519,Z5450,Z1519,Z1519⟩,⟨Z2431,Z6516,Z2431,Z2431⟩,⟨Z3284,Z7841,Z3284,Z3284⟩⟩,⟨⟨(R u82 Z929 82),(R (R Z4792 u8 8) u72 72),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5674,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2732 101),Z6771,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3603,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 Z999 52),(R (R Z4815 u8 8) u72 72),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u35 Z1819 35),Z5750,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2796,Z6843,Z2796,Z2796⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3859,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨Z1231,(R (R Z4901 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u121 Z2100 121),Z5990,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2944 121),Z7228,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4306,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1403 27),(R Z5322 u51 51),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2313 101),Z6256,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3197,Z7651,Z3197,Z3197⟩⟩,⟨⟨(R u80 Z752 80),Z4686,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1550,Z5506,Z1550,Z1550⟩,⟨(R u80 Z2471 80),Z6606,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R Z4841 u8 8) u72 72),(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨(R u101 Z1889 101),Z5784,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u55 (R u52 Z2860 52) 55),Z7045,(R u55 (R u52 Z2860 52) 55),(R u55 (R u52 Z2860 52) 55)⟩⟩,⟨⟨Z352,(R (R Z3978 u8 8) u72 72),Z352,Z352⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5082,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2156 108),Z6105,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2976 121),Z7256,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z621,Z4442,Z621,Z621⟩,⟨Z1470,Z5378,Z1470,Z1470⟩,⟨(R Z2354 u38 38),Z6451,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3234,Z7706,Z3234,Z3234⟩⟩,⟨⟨(R u80 Z810 80),(R (R Z4756 u8 8) u72 72),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u91 Z1590 91),(R Z5572 u51 51),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2544 52),Z6678,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3373⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3742,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u82 Z1139 82),(R (R (R Z4863 u8 8) u51 51) u72 72),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1933 101),(R Z5854 u51 51),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u52 Z2876 52),Z7113,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z474,(R (R Z4038 u8 8) u72 72),Z474,Z474⟩,⟨Z1352,Z5123,Z1352,Z1352⟩,⟨(R u108 Z2253 108),Z6158,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u108 Z3090 108),Z7340,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z670,Z4522,Z670,Z670⟩,⟨Z1507,Z5420,Z1507,Z1507⟩,⟨Z2388,Z6491,Z2388,Z2388⟩,⟨Z3272,Z7758,Z3272,Z3272⟩⟩,⟨⟨(R u82 Z911 82),(R (R Z4777 u8 8) u72 72),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u80 Z1642 80),(R Z5612 u51 51),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u52 Z2658 52),Z6748,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3439⟩⟩,⟨⟨⟨Z165,Z3810,Z165,Z165⟩,⟨(R Z1199 u119 119),(R (R Z4885 u8 8) u72 72),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2045,Z5922,Z2045,Z2045⟩,⟨(R u57 Z2925 57),Z7149,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z511,Z4174,Z511,Z511⟩,⟨(R u91 Z1385 91),Z5180,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2271 108),Z6210,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3150 121),Z7376,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z703,(R Z4602 u51 51),Z703,Z703⟩,⟨Z1527,Z5460,Z1527,Z1527⟩,⟨Z2435,Z6529,Z2435,Z2435⟩,Z3294⟩,⟨⟨(R u82 Z933 82),(R (R Z4796 u8 8) u72 72),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R (R Z1734 u33 33) u38 38),(R Z5698 u51 51),(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨Z2766,Z6778,Z2766,Z2766⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z1018 82),(R (R Z4822 u8 8) u72 72),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u35 Z1825 35),(R Z5769 u51 51),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2800,Z6858,Z2800,Z2800⟩⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨Z1240,Z4962,Z1240,Z1240⟩,⟨Z2117,Z6000,Z2117,Z2117⟩,⟨(R u57 Z2948 57),Z7235,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z596 80),Z4358,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1423 91),Z5339,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),Z6269,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3201,Z7666,Z3201,Z3201⟩⟩,⟨⟨(R u80 Z758 80),Z4710,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u27 Z1554 27),(R Z5516 u51 51),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2475,Z6610,Z2475,Z2475⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3666,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R u6 Z1098 6) 21),(R (R Z4845 u8 8) u72 72),(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R u101 Z1893 101),Z5841,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u55 (R u52 Z2864 52) 55),Z7052,(R u55 (R u52 Z2864 52) 55),(R u55 (R u52 Z2864 52) 55)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3994 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5088,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2160,Z6122,Z2160,Z2160⟩,⟨(R u121 Z2980 121),Z7271,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4462,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1494 u85 85),(R Z5398 u51 51),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2369,Z6461,Z2369,Z2369⟩,⟨(R Z3259 u119 119),Z7718,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4760 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u91 Z1597 91),(R Z5578 u51 51),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u82 Z2574 82),Z6706,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3380⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3749,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u21 Z1151 21),(R (R Z4867 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1939 101),(R Z5864 u51 51),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2899,Z7120,Z2899,Z2899⟩⟩,⟨⟨Z484,Z4078,Z484,Z484⟩,⟨(R u27 Z1365 27),(R Z5152 u51 51),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2258 108),Z6185,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3106 57),Z7347,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z678,Z4538,Z678,Z678⟩,⟨Z1511,Z5431,Z1511,Z1511⟩,⟨Z2395,Z6502,Z2395,Z2395⟩,⟨Z3276,Z7803,Z3276,Z3276⟩⟩,⟨⟨(R u82 Z920 82),(R (R Z4782 u8 8) u72 72),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1647,(R Z5643 u51 51),Z1647,Z1647⟩,⟨(R u52 Z2662 52),Z6756,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3446⟩⟩,⟨⟨⟨Z177,Z3817,Z177,Z177⟩,⟨Z1203,(R (R (R Z4889 u8 8) u51 51) u72 72),Z1203,Z1203⟩,⟨Z2058,Z5960,Z2058,Z2058⟩,⟨(R u121 Z2932 121),Z7162,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4190,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1390 91),Z5188,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2276,Z6222,Z2276,Z2276⟩,⟨Z3173,Z7391,Z3173,Z3173⟩⟩,⟨⟨(R u80 Z710 80),Z4618,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1536,Z5466,Z1536,Z1536⟩,⟨Z2449,Z6538,Z2449,Z2449⟩,Z3301⟩,⟨⟨(R u27 Z941 27),(R (R Z4800 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1752,Z5713,Z1752,Z1752⟩,⟨(R (R Z2777 u38 38) u53 53),Z6823,(R (R Z2777 u38 38) u53 53),(R (R Z2777 u38 38) u53 53)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1029 82),(R (R Z4827 u8 8) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u52 Z1834 52),Z5773,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2804,Z6871,Z2804,Z2804⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3875,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1249,(R Z5047 u51 51),Z1249,Z1249⟩,⟨(R u108 Z2144 108),Z6010,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2952 57),Z7242,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4394,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u91 Z1427 91),Z5363,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2339,Z6274,Z2339,Z2339⟩,⟨Z3205,Z7679,Z3205,Z3205⟩⟩,⟨⟨Z764,Z4726,Z764,Z764⟩,⟨(R u27 Z1565 27),Z5536,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6625,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R u6 Z1105 6) 21),(R (R Z4849 u8 8) u72 72),(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u101 Z1897 101),(R Z5846 u51 51),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u55 Z2868 55),Z7060,(R u55 Z2868 55),(R u55 Z2868 55)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4006 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1328 u18 18),Z5095,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2168,Z6130,Z2168,Z2168⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7284,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4480,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1499 u85 85),(R Z5403 u51 51),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2377,Z6470,Z2377,Z2377⟩,⟨Z3264,Z7726,Z3264,Z3264⟩⟩,⟨⟨(R u80 Z826 80),(R (R Z4765 u8 8) u72 72),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R Z1627 u16 16),(R Z5593 u51 51),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u82 Z2586 82),Z6736,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1160 21),(R (R Z4874 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2009 u99 99) u119 119),Z5871,(R (R Z2009 u99 99) u119 119),(R (R Z2009 u99 99) u119 119)⟩,⟨(R (R Z2906 u116 116) u119 119),Z7127,(R (R Z2906 u116 116) u119 119),(R (R Z2906 u116 116) u119 119)⟩⟩,⟨⟨Z499,Z4106,Z499,Z499⟩,⟨(R u27 Z1377 27),Z5165,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2263 108),Z6190,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3132 121),Z7354,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u6 Z688 6),Z4558,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1515,Z5439,Z1515,Z1515⟩,⟨Z2417,Z6512,Z2417,Z2417⟩,⟨Z3280,Z7811,Z3280,Z3280⟩⟩,⟨⟨(R u82 Z924 82),(R (R Z4787 u8 8) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u80 Z1651 80),Z5659,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u52 Z2666 52),Z6763,(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3462⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3822,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1210,(R (R Z4893 u8 8) u72 72),Z1210,Z1210⟩,⟨(R Z2062 u72 72),Z5964,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u121 Z2936 121),Z7177,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4242,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1395 27),Z5192,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2290 37),Z6230,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3180,Z7637,Z3180,Z3180⟩⟩,⟨⟨Z724,Z4646,Z724,Z724⟩,⟨Z1541,Z5492,Z1541,Z1541⟩,⟨Z2463,Z6550,Z2463,Z2463⟩,Z3305⟩,⟨⟨(R u91 Z971 91),(R (R Z4804 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1762,Z5737,Z1762,Z1762⟩,⟨Z2781,Z6829,Z2781,Z2781⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z982 91),(R (R Z4810 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u35 (R Z1789 u33 33) 35) u51 51),Z5747,(R (R u35 (R Z1789 u33 33) 35) u51 51),(R (R u35 (R Z1789 u33 33) 35) u51 51)⟩,⟨Z2791,Z6838,Z2791,Z2791⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3837,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1224 u8 8),(R (R Z4898 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u57 Z2076 57),Z5985,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2941 121),Z7185,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4270,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1400 27),Z5315,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2307 101),Z6250,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3193,Z7646,Z3193,Z3193⟩⟩,⟨⟨(R Z747 u16 16),Z4666,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1547,Z5503,Z1547,Z1547⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6560,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1047 21),(R (R Z4836 u8 8) u72 72),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u108 Z1862 108),(R Z5780 u51 51),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u55 (R (R Z2831 u39 39) u51 51) 55),Z7041,(R u55 (R (R Z2831 u39 39) u51 51) 55),(R u55 (R (R Z2831 u39 39) u51 51) 55)⟩⟩,⟨⟨(R Z348 u72 72),Z3883,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1254,Z5069,Z1254,Z1254⟩,⟨Z2152,Z6028,Z2152,Z2152⟩,⟨(R u121 Z2973 121),Z7251,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4426,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u21 Z1455 21),Z5375,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2350 u38 38),Z6292,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3210,Z7692,Z3210,Z3210⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4752 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u91 Z1584 91),Z5566,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2529 121),Z6669,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3353⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3713,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1132 82),(R (R Z4858 u8 8) u72 72),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1903 101),Z5851,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2873,Z7108,Z2873,Z2873⟩⟩,⟨⟨Z466,(R (R (R Z4030 u8 8) u51 51) u72 72),Z466,Z466⟩,⟨Z1345,Z5115,Z1345,Z1345⟩,⟨(R Z2222 u99 99),Z6146,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7335,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z666,Z4510,Z666,Z666⟩,⟨Z1504,(R Z5411 u51 51),Z1504,Z1504⟩,⟨Z2382,Z6482,Z2382,Z2382⟩,⟨Z3269,Z7747,Z3269,Z3269⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R Z4772 u8 8) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u80 Z1635 80),Z5604,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2644 u99 99) u116 116),Z6743,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3432⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3764,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1196 u85 85) u119 119),(R (R Z4882 u8 8) u72 72),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z5890,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨(R u57 Z2915 57),Z7136,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z508,Z4150,Z508,Z508⟩,⟨(R u91 Z1382 91),Z5177,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2268 108),Z6202,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3143 121),Z7371,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z698 80),Z4586,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1520,Z5452,Z1520,Z1520⟩,⟨Z2432,Z6522,Z2432,Z2432⟩,⟨Z3288,Z7847,Z3288,Z3288⟩⟩,⟨⟨(R u82 Z930 82),(R (R Z4793 u8 8) u72 72),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5675 u51 51),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2734 101),Z6773,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3613,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u52 Z1008 52),(R (R Z4816 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u52 (R u35 Z1821 35) 52),Z5751,(R u52 (R u35 Z1821 35) 52),(R u52 (R u35 Z1821 35) 52)⟩,⟨Z2797,Z6845,Z2797,Z2797⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z3860,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨Z1232,(R (R Z4902 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u121 Z2106 121),Z5992,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2945 121),Z7230,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4310,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1404 27),Z5333,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2316 101),Z6261,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3198,Z7661,Z3198,Z3198⟩⟩,⟨⟨(R u80 Z753 80),Z4690,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1551,Z5507,Z1551,Z1551⟩,⟨(R u108 Z2472 108),Z6607,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3319⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R Z4842 u8 8) u72 72),(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R u101 Z1890 101),Z5785,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u55 Z2861 55),Z7047,(R u55 Z2861 55),(R u55 Z2861 55)⟩⟩,⟨⟨Z406,(R (R Z3982 u8 8) u72 72),Z406,Z406⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5083 u51 51),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2157 108),Z6106,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2977 121),Z7266,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z622,Z4446,Z622,Z622⟩,⟨Z1476,Z5379,Z1476,Z1476⟩,⟨(R Z2355 u38 38),Z6452,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3240,Z7707,Z3240,Z3240⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4757 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u91 Z1591 91),Z5575,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2553 52),Z6680,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3743,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1145 u70 70) u85 85),(R (R Z4864 u8 8) u72 72),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1934 101),Z5857,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u52 Z2877 52),Z7115,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z475,(R (R Z4042 u8 8) u72 72),Z475,Z475⟩,⟨(R u82 Z1353 82),Z5127,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u108 Z2254 108),Z6160,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u108 Z3094 108),Z7342,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z671,Z4526,Z671,Z671⟩,⟨Z1508,(R Z5426 u51 51),Z1508,Z1508⟩,⟨Z2389,Z6492,Z2389,Z2389⟩,⟨Z3273,Z7760,Z3273,Z3273⟩⟩,⟨⟨(R u82 Z913 82),(R (R Z4778 u8 8) u72 72),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1643,Z5613,Z1643,Z1643⟩,⟨(R u52 Z2659 52),Z6752,(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3441⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3811,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1200 u85 85) u119 119),(R (R Z4886 u8 8) u72 72),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2048,Z5950,Z2048,Z2048⟩,⟨(R u57 Z2929 57),Z7151,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z515 27),Z4178,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1387 91),(R Z5183 u51 51),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2272 108),Z6212,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3155,Z7383,Z3155,Z3155⟩⟩,⟨⟨Z704,Z4606,Z704,Z704⟩,⟨Z1530,Z5461,Z1530,Z1530⟩,⟨Z2437,Z6530,Z2437,Z2437⟩,Z3295⟩,⟨⟨(R u82 Z934 82),(R (R Z4797 u8 8) u72 72),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R (R Z1735 u33 33) u38 38),(R Z5700 u51 51),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨Z2771,Z6818,Z2771,Z2771⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1021,(R (R Z4823 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u52 (R u35 Z1828 35) 52),Z5770,(R u52 (R u35 Z1828 35) 52),(R u52 (R u35 Z1828 35) 52)⟩,⟨Z2801,Z6860,Z2801,Z2801⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3868,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1242,Z4975,Z1242,Z1242⟩,⟨Z2135,Z6005,Z2135,Z2135⟩,⟨(R u57 Z2949 57),Z7237,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4362,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1424 91),Z5342,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2325,Z6270,Z2325,Z2325⟩,⟨Z3202,Z7673,Z3202,Z3202⟩⟩,⟨⟨(R u80 Z759 80),Z4714,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u27 Z1558 27),Z5519,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u80 Z2476 80),Z6612,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3327⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3668,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u21 Z1099 21),(R (R Z4846 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1894 101),(R Z5843 u51 51),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u55 (R u52 Z2865 52) 55),Z7056,(R u55 (R u52 Z2865 52) 55),(R u55 (R u52 Z2865 52) 55)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z3998 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5089,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2161,Z6125,Z2161,Z2161⟩,⟨(R u121 Z2981 121),Z7278,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4466,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1495 u85 85),Z5399,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2371,Z6462,Z2371,Z2371⟩,⟨Z3260,Z7720,Z3260,Z3260⟩⟩,⟨⟨(R u80 Z822 80),(R (R Z4761 u8 8) u72 72),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u91 Z1598 91),(R Z5579 u51 51),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u82 Z2577 82),Z6708,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3750,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u55 (R u21 Z1152 21) 55),(R (R Z4869 u8 8) u72 72),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u101 Z1986 101),(R Z5865 u51 51),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2900,Z7122,Z2900,Z2900⟩⟩,⟨⟨Z485,Z4090,Z485,Z485⟩,⟨(R u27 Z1367 27),Z5153,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2260 108),Z6186,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3112 57),Z7348,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u6 Z679 6),Z4542,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1512,Z5432,Z1512,Z1512⟩,⟨Z2398,Z6504,Z2398,Z2398⟩,⟨Z3277,Z7805,Z3277,Z3277⟩⟩,⟨⟨(R u82 Z921 82),(R (R Z4783 u8 8) u72 72),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u80 Z1648 80),Z5647,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u52 Z2663 52),Z6758,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3447⟩⟩,⟨⟨⟨Z181,Z3818,Z181,Z181⟩,⟨Z1205,(R (R Z4890 u8 8) u72 72),Z1205,Z1205⟩,⟨(R Z2059 u72 72),Z5961,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z2933 121),Z7164,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4202,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1391 91),Z5189,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2278 37),Z6223,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3174,Z7396,Z3174,Z3174⟩⟩,⟨⟨(R u80 Z713 80),Z4622,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1537,(R Z5468 u51 51),Z1537,Z1537⟩,⟨(R (R Z2458 u16 16) u44 44),Z6540,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3302⟩,⟨⟨(R u91 Z964 91),(R (R Z4801 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1759,Z5734,Z1759,Z1759⟩,⟨(R (R Z2778 u38 38) u53 53),Z6824,(R (R Z2778 u38 38) u53 53),(R (R Z2778 u38 38) u53 53)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,(R (R Z4828 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u52 Z1837 52),(R Z5774 u51 51),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2805,Z6873,Z2805,Z2805⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3876,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R Z1250 u72 72),Z5052,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2145 108),Z6012,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2953 57),Z7243,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z605,(R Z4402 u51 51),Z605,Z605⟩,⟨(R u91 Z1428 91),Z5366,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2341,Z6276,Z2341,Z2341⟩,⟨Z3206,Z7681,Z3206,Z3206⟩⟩,⟨⟨Z765,Z4730,Z765,Z765⟩,⟨(R u27 Z1566 27),(R Z5537 u51 51),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z6626,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3339⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3691,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u6 Z1109 6),(R (R Z4852 u8 8) u72 72),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u101 Z1898 101),Z5847,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u55 Z2869 55),Z7062,(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4010 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1329 u18 18),Z5098,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2170,Z6137,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7286,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z647,Z4482,Z647,Z647⟩,⟨Z1500,Z5404,Z1500,Z1500⟩,⟨Z2378,Z6472,Z2378,Z2378⟩,⟨Z3265,Z7731,Z3265,Z3265⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4766 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1628,Z5594,Z1628,Z1628⟩,⟨(R u82 Z2587 82),Z6737,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3757,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u55 (R u21 Z1164 21) 55),(R (R Z4876 u8 8) u72 72),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z2011,Z5872,Z2011,Z2011⟩,⟨(R (R Z2907 u116 116) u119 119),Z7129,(R (R Z2907 u116 116) u119 119),(R (R Z2907 u116 116) u119 119)⟩⟩,⟨⟨Z501,Z4114,Z501,Z501⟩,⟨(R u91 Z1378 91),Z5168,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2264 108),Z6192,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3136 121),Z7356,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u6 Z689 6),Z4562,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1516,Z5441,Z1516,Z1516⟩,⟨Z2427,Z6513,Z2427,Z2427⟩,⟨Z3281,Z7816,Z3281,Z3281⟩⟩,⟨⟨(R u82 Z925 82),(R (R Z4788 u8 8) u72 72),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u80 Z1652 80),Z5661,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u52 Z2667 52),Z6767,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3463⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3823,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1212,(R (R (R Z4894 u8 8) u51 51) u72 72),Z1212,Z1212⟩,⟨(R Z2063 u72 72),Z5966,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u121 Z2937 121),Z7178,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4246,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1396 27),Z5199,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2291 37),Z6245,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3181,Z7638,Z3181,Z3181⟩⟩,⟨⟨Z735,Z4650,Z735,Z735⟩,⟨Z1542,Z5493,Z1542,Z1542⟩,⟨Z2464,Z6552,Z2464,Z2464⟩,Z3307⟩,⟨⟨(R u91 Z973 91),(R (R Z4805 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1763,Z5741,Z1763,Z1763⟩,⟨Z2784,Z6831,Z2784,Z2784⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z985,(R (R Z4811 u8 8) u72 72),Z985,Z985⟩,⟨(R (R (R u35 (R Z1791 u33 33) 35) u39 39) u51 51),Z5748,(R (R (R u35 (R Z1791 u33 33) 35) u39 39) u51 51),(R (R (R u35 (R Z1791 u33 33) 35) u39 39) u51 51)⟩,⟨Z2792,Z6840,Z2792,Z2792⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3840,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1225 u8 8),(R (R Z4899 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u121 Z2093 121),Z5986,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2942 121),Z7187,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4278,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1401 27),Z5316,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2310 101),Z6252,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3194,Z7647,Z3194,Z3194⟩⟩,⟨⟨(R Z749 u16 16),Z4670,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1548,Z5504,Z1548,Z1548⟩,⟨Z2469,Z6566,Z2469,Z2469⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R Z4838 u8 8) u72 72),(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5782 u51 51),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u55 (R (R (R Z2832 u39 39) u51 51) u53 53) 55),Z7042,(R u55 (R (R (R Z2832 u39 39) u51 51) u53 53) 55),(R u55 (R (R (R Z2832 u39 39) u51 51) u53 53) 55)⟩⟩,⟨⟨(R Z349 u72 72),Z3888,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5072,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2154 108),Z6101,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2974 121),Z7252,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4430,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u21 Z1461 21),Z5376,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2351 u38 38),Z6449,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3211,Z7694,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4753 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u91 Z1585 91),(R Z5567 u51 51),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2537,Z6670,Z2537,Z2537⟩,Z3359⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨(R u82 Z1134 82),(R (R Z4860 u8 8) u72 72),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1904 101),Z5852,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2874,Z7110,Z2874,Z2874⟩⟩,⟨⟨Z471,(R (R (R Z4032 u8 8) u51 51) u72 72),Z471,Z471⟩,⟨(R u82 Z1347 82),Z5116,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u108 Z2251 108),Z6149,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3052,Z7337,Z3052,Z3052⟩⟩,⟨⟨Z668,Z4514,Z668,Z668⟩,⟨Z1505,Z5412,Z1505,Z1505⟩,⟨Z2385,Z6489,Z2385,Z2385⟩,⟨Z3270,Z7754,Z3270,Z3270⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R Z4774 u8 8) u72 72),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u80 Z1640 80),Z5606,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R (R Z2645 u99 99) u116 116) u119 119),Z6745,(R (R (R Z2645 u99 99) u116 116) u119 119),(R (R (R Z2645 u99 99) u116 116) u119 119)⟩,Z3433⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3795,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1197 u85 85) u119 119),(R (R Z4883 u8 8) u72 72),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R (R Z2037 u8 8) u38 38),Z5906,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u57 Z2918 57),Z7146,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z509,Z4152,Z509,Z509⟩,⟨(R u91 Z1383 91),(R Z5178 u51 51),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2269 108),Z6204,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3144 121),Z7372,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4590,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1521,Z5457,Z1521,Z1521⟩,⟨Z2433,Z6523,Z2433,Z2433⟩,Z3291⟩,⟨⟨(R u82 Z931 82),(R (R (R Z4794 u8 8) u51 51) u72 72),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1712,Z5677,Z1712,Z1712⟩,⟨(R (R Z2748 u85 85) u119 119),Z6774,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 Z1009 52),(R (R Z4819 u8 8) u72 72),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u35 Z1822 35),Z5752,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2798,Z6847,Z2798,Z2798⟩⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3861,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨Z1234,Z4911,Z1234,Z1234⟩,⟨(R u121 Z2109 121),Z5997,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2946,Z7232,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z592 80),Z4326,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1421 91),(R Z5335 u51 51),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),Z6262,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3199,Z7662,Z3199,Z3199⟩⟩,⟨⟨(R u80 Z754 80),(R Z4702 u51 51),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1552,Z5508,Z1552,Z1552⟩,⟨(R u108 Z2473 108),Z6608,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3661,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1095,(R (R Z4843 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u101 Z1891 101),(R Z5807 u51 51),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u55 Z2862 55),Z7048,(R u55 Z2862 55),(R u55 Z2862 55)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z3986 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5084,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2158 108),Z6108,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2978 121),Z7267,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z628,(R Z4450 u51 51),Z628,Z628⟩,⟨Z1477,Z5381,Z1477,Z1477⟩,⟨Z2358,Z6454,Z2358,Z2358⟩,⟨Z3247,Z7709,Z3247,Z3247⟩⟩,⟨⟨(R u80 Z815 80),(R (R Z4758 u8 8) u72 72),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u91 Z1592 91),Z5576,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2555 52),Z6686,(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3746,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,(R (R Z4865 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u101 Z1936 101),Z5860,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u52 Z2878 52),Z7117,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z478,(R (R Z4046 u8 8) u72 72),Z478,Z478⟩,⟨Z1356,Z5135,Z1356,Z1356⟩,⟨(R u108 Z2255 108),Z6165,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u108 Z3097 108),Z7343,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u6 Z676 6),Z4530,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1509,Z5428,Z1509,Z1509⟩,⟨Z2392,Z6494,Z2392,Z2392⟩,⟨Z3274,Z7762,Z3274,Z3274⟩⟩,⟨⟨(R u82 Z914 82),(R (R Z4780 u8 8) u72 72),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u80 Z1644 80),Z5634,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u52 Z2660 52),Z6753,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3443⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3813,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1201,(R (R Z4887 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2049,Z5957,Z2049,Z2049⟩,⟨(R u121 Z2930 121),Z7158,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4180,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1388 91),(R Z5184 u51 51),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2274 108),Z6213,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3158,Z7385,Z3158,Z3158⟩⟩,⟨⟨Z707,Z4610,Z707,Z707⟩,⟨Z1533,Z5462,Z1533,Z1533⟩,⟨Z2438,Z6531,Z2438,Z2438⟩,Z3299⟩,⟨⟨(R u82 Z935 82),(R (R Z4798 u8 8) u72 72),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R Z1736 u33 33),Z5710,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R (R Z2774 u38 38) u53 53),Z6819,(R (R Z2774 u38 38) u53 53),(R (R Z2774 u38 38) u53 53)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z1026 82),(R (R Z4825 u8 8) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u52 Z1830 52),Z5771,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2802,Z6862,Z2802,Z2802⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3873,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1245,Z4981,Z1245,Z1245⟩,⟨Z2137,Z6006,Z2137,Z2137⟩,⟨(R u57 Z2950 57),Z7238,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 Z602 80),Z4366,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1425 91),(R Z5347 u51 51),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2329,Z6272,Z2329,Z2329⟩,⟨Z3203,Z7675,Z3203,Z3203⟩⟩,⟨⟨(R u80 Z760 80),Z4718,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u27 Z1559 27),Z5530,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u80 Z2477 80),Z6618,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3328⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3670,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u21 (R u6 Z1103 6) 21),(R (R Z4847 u8 8) u72 72),(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R u101 Z1895 101),(R Z5844 u51 51),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u55 (R u52 Z2866 52) 55),Z7057,(R u55 (R u52 Z2866 52) 55),(R u55 (R u52 Z2866 52) 55)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4000 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,Z5090,Z1307,Z1307⟩,⟨Z2162,Z6126,Z2162,Z2162⟩,⟨(R u121 Z2982 121),Z7280,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4470,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1496,Z5401,Z1496,Z1496⟩,⟨Z2374,Z6464,Z2374,Z2374⟩,⟨(R Z3262 u119 119),Z7722,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R (R Z4762 u8 8) u72 72),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1606,(R Z5580 u51 51),Z1606,Z1606⟩,⟨Z2584,Z6731,Z2584,Z2584⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3752,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1154,(R (R (R Z4871 u8 8) u51 51) u72 72),Z1154,Z1154⟩,⟨(R u101 Z1988 101),Z5869,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2901,Z7123,Z2901,Z2901⟩⟩,⟨⟨Z488,Z4094,Z488,Z488⟩,⟨(R u27 Z1369 27),Z5154,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2261 108),Z6188,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3117 57),Z7350,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u6 Z680 6),Z4546,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1513,Z5436,Z1513,Z1513⟩,⟨Z2401,Z6509,Z2401,Z2401⟩,⟨Z3278,Z7807,Z3278,Z3278⟩⟩,⟨⟨(R u82 Z922 82),(R (R Z4784 u8 8) u72 72),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u80 Z1649 80),Z5648,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u52 Z2664 52),Z6759,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3449⟩⟩,⟨⟨⟨Z187,Z3820,Z187,Z187⟩,⟨Z1206,(R (R Z4891 u8 8) u72 72),Z1206,Z1206⟩,⟨(R Z2060 u72 72),Z5962,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u121 Z2934 121),Z7166,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4214,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1393 91),Z5190,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2281 37),Z6224,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3178,Z7633,Z3178,Z3178⟩⟩,⟨⟨Z716,(R Z4630 u51 51),Z716,Z716⟩,⟨Z1538,Z5469,Z1538,Z1538⟩,⟨(R (R Z2460 u16 16) u44 44),Z6546,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3303⟩,⟨⟨(R u91 Z967 91),(R (R Z4802 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1760,Z5735,Z1760,Z1760⟩,⟨(R Z2779 u38 38),Z6826,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1040 u116 116),(R (R Z4831 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 Z1855 108),Z5775,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u55 (R (R (R Z2827 u39 39) u51 51) u53 53) 55),Z6875,(R u55 (R (R (R Z2827 u39 39) u51 51) u53 53) 55),(R u55 (R (R (R Z2827 u39 39) u51 51) u53 53) 55)⟩⟩,⟨⟨Z343,Z3879,Z343,Z343⟩,⟨(R Z1251 u72 72),Z5058,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2147 108),Z6018,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2954 57),Z7245,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4404 u51 51),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1429 91),(R Z5368 u51 51),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2342,Z6282,Z2342,Z2342⟩,⟨Z3207,Z7686,Z3207,Z3207⟩⟩,⟨⟨Z768,(R (R (R Z4746 u8 8) u51 51) u72 72),Z768,Z768⟩,⟨(R u27 Z1570 27),Z5538,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u80 Z2481 80),Z6628,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3694,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1110,(R (R Z4855 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u101 Z1899 101),Z5848,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u52 Z2870 52),Z7065,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z455,(R (R Z4014 u8 8) u72 72),Z455,Z455⟩,⟨Z1330,Z5099,Z1330,Z1330⟩,⟨(R u35 Z2188 35),Z6138,(R u35 Z2188 35),(R u35 Z2188 35)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7291,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z657,Z4486,Z657,Z657⟩,⟨Z1501,Z5405,Z1501,Z1501⟩,⟨Z2379,Z6473,Z2379,Z2379⟩,⟨Z3266,Z7742,Z3266,Z3266⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R Z4767 u8 8) u72 72),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R Z1629 u16 16),Z5596,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2588 u116 116),Z6738,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3401⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3758,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1180,(R (R Z4879 u8 8) u72 72),Z1180,Z1180⟩,⟨(R (R Z2032 u38 38) u39 39),Z5874,(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,⟨(R (R Z2908 u116 116) u119 119),Z7131,(R (R Z2908 u116 116) u119 119),(R (R Z2908 u116 116) u119 119)⟩⟩,⟨⟨Z504,Z4118,Z504,Z504⟩,⟨(R u91 Z1379 91),Z5171,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2265 108),Z6194,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3137 121),Z7357,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z690,(R Z4570 u51 51),Z690,Z690⟩,⟨Z1517,Z5443,Z1517,Z1517⟩,⟨Z2429,Z6514,Z2429,Z2429⟩,⟨Z3282,Z7834,Z3282,Z3282⟩⟩,⟨⟨(R u82 Z926 82),(R (R Z4789 u8 8) u72 72),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1654,(R Z5667 u51 51),Z1654,Z1654⟩,⟨(R u52 (R Z2668 u51 51) 52),Z6768,(R u52 (R Z2668 u51 51) 52),(R u52 (R Z2668 u51 51) 52)⟩,Z3517⟩⟩,⟨⟨⟨Z191,Z3824,Z191,Z191⟩,⟨Z1214,(R (R (R Z4895 u8 8) u51 51) u72 72),Z1214,Z1214⟩,⟨(R u57 Z2067 57),Z5968,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2938 121),Z7180,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4250,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1397 27),Z5282,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2294 37),Z6246,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3186,Z7640,Z3186,Z3186⟩⟩,⟨⟨Z738,(R Z4654 u51 51),Z738,Z738⟩,⟨Z1544,(R Z5494 u51 51),Z1544,Z1544⟩,⟨(R u80 Z2465 80),Z6557,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3308⟩,⟨⟨(R u91 Z977 91),(R (R Z4806 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R u35 (R Z1786 u33 33) 35) u39 39) u51 51),(R Z5743 u51 51),(R (R (R u35 (R Z1786 u33 33) 35) u39 39) u51 51),(R (R (R u35 (R Z1786 u33 33) 35) u39 39) u51 51)⟩,⟨Z2786,Z6833,Z2786,Z2786⟩,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37216 ok37216)
