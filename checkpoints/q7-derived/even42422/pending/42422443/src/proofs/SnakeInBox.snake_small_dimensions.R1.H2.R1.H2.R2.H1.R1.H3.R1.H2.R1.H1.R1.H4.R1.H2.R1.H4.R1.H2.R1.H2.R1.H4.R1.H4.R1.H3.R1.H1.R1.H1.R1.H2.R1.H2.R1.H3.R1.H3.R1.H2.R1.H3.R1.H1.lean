import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s41524 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162395) (lf 8781713103371979554824) (lf 57349)) (node (lf 4362313753) (lf 878300894926897196) (lf 8781713137456840015942) (lf 4362313753)) (node (lf 139100906021045) (lf 9150548914451132366872) (lf 139100906021045) (lf 139100906021045)) (node (lf 134706081079493) (lf 1071955126732570632) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1122313) (lf 3195211) (lf 8781650055176219508748) (lf 1122313)) (node (lf 92919941079177) (lf 1008908580441292858) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940559313576148996) (lf 9298185919634883772444) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1957999) (lf 96766955773972) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 3375485) (lf 7231862348601457147924) (lf 14161240211)) (node (lf 1071953480082833550) (lf 1144031962425442390) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430150867) (lf 9298185928430976794668) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 130853695840366) (lf 16443416757) (lf 16443416757))) (node (node (lf 120409073901723) (lf 878297595318222876) (lf 8707709969688055742500) (lf 120409073901723)) (node (lf 9076653869361316282518) (lf 94567664582700) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8389402653) (lf 1144030862041055304) (lf 8389402653) (lf 8389402653)) (node (lf 70927023841401) (lf 8707493781512778776584) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1204359) (lf 3457321) (lf 792714907673067532) (lf 1204359)) (node (lf 1351717) (lf 1144008872681259052) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401632412) (lf 711654510547943452) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131407143297191) (lf 96766419460108) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155211) (lf 3277149) (lf 6936669404126758780942) (lf 1155211)) (node (lf 7181131821) (lf 1008911878976176192) (lf 7181131821) (lf 7181131821)) (node (lf 126458200121538) (lf 1116979577060130846) (lf 126458200121538) (lf 126458200121538)) (node (lf 140203773452463) (lf 1071938083161489428) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136348821) (lf 107215269789760) (lf 7305793440084505690132) (lf 117110136348821)) (node (lf 864788446912544912) (lf 1144039659006836836) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1761367) (lf 9371954891426951331886) (lf 1761367) (lf 1761367)) (node (lf 16712114361) (lf 103362683920444) (lf 16712114361) (lf 16712114361))) (node (node (lf 1946329101) (lf 1035913685531148316) (lf 882808892869345340) (lf 1946329101)) (node (lf 12953526425) (lf 125353990062152) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424395685918) (lf 9298167936022699835476) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926621089889) (lf 6936642379230459625480) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 693631317019148300) (lf 2483134469)) (node (lf 125906229469349) (lf 1116988374428614702) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325103) (lf 6641611578635998052380) (lf 12819325103) (lf 12819325103)) (node (lf 7449960547) (lf 666610813599121422) (lf 7449960547) (lf 7449960547))) (node (node (lf 43433863667727) (lf 3539303) (lf 999895883829723150) (lf 43433863667727)) (node (lf 59927477723149) (lf 117660831105096) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794253) (lf 1008898683024703528) (lf 1794253) (lf 1794253)) (node (lf 2007267) (lf 846766893926080548) (lf 2007267) (lf 2007267))) (node (node (lf 10671562903) (lf 878287699444989976) (lf 7231862351899992031258) (lf 10671562903)) (node (lf 93091568025198314593337364) (lf 1144050654123114616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711950551) (lf 9298167918430513791028) (lf 16711950551) (lf 16711950551)) (node (lf 16846119099) (lf 1062958371697426502) (lf 16846119099) (lf 16846119099))) (node (node (lf 103364630364300) (lf 878307491057238046) (lf 1071978768916922462) (lf 103364630364300)) (node (lf 1126003273486450842) (lf 1135032460087623780) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1843423) (lf 135799215906830) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 6936714436824497684488) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 7231970430594467725324) (lf 1006706695)) (node (lf 15503532199) (lf 1026919680415924276) (lf 15503532199) (lf 15503532199)) (node (lf 106115624304816) (lf 9297996768450533867548) (lf 106115624304816) (lf 106115624304816)) (node (lf 68727060930605) (lf 999897533097164814) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11879456911) (lf 3539313) (lf 8707754993589701623822) (lf 11879456911)) (node (lf 1433647) (lf 1035944471856726100) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 7084387488397454164012) (lf 7449731143) (lf 7449731143)) (node (lf 8121131061) (lf 103366106939452) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893333) (lf 83572212760600) (lf 8781541976481743814682) (lf 10268893333)) (node (lf 417815) (lf 85771571560476) (lf 417815) (lf 417815)) (node (lf 1007707) (lf 954868681635692608) (lf 1007707) (lf 1007707)) (node (lf 1139548161054703804) (lf 1071986465699643500) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 122606218076303) (lf 92368305455144) (lf 8781713131959281877052) (lf 122606218076303)) (node (lf 35738221912093) (lf 9297915701458217795608) (lf 35738221912093) (lf 35738221912093)) (node (lf 59930162274341) (lf 98418102960136) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326223) (lf 8191201120230085984264) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286727) (lf 3326235) (lf 5682236762817187397644) (lf 286727)) (node (lf 1297089471254331416) (lf 94567328710700) (lf 1062971566440939614) (lf 1297089471254331416)) (node (lf 106115557138589) (lf 9150593950447406153752) (lf 106115557138589) (lf 106115557138589)) (node (lf 9003074083391570215076) (lf 74775381598216) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9740061028098481635332) (lf 3342667) (lf 1071933685718958092) (lf 9740061028098481635332)) (node (lf 101716705222821) (lf 1116994971498381370) (lf 101716705222821) (lf 101716705222821)) (node (lf 1026932878448541828) (lf 9298275991627431346204) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856700463) (lf 846775146168942612) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 29139004497941) (lf 3441023) (lf 846773496901500948) (lf 29139004497941)) (node (lf 97318524526761) (lf 123158389456992) (lf 97318524526761) (lf 97318524526761)) (node (lf 1744981) (lf 9372062976718496792620) (lf 1744981) (lf 1744981)) (node (lf 974951) (lf 11812208759) (lf 974951) (lf 974951))) (node (node (lf 8043618171440365453450) (lf 878304192388087836) (lf 8707745998485074772004) (lf 8043618171440365453450)) (node (lf 3825639449) (lf 95667175882798) (lf 3825639449) (lf 3825639449)) (node (lf 1567320846489042972) (lf 1135030259721961544) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 70927023808625) (lf 5682236760618164142088) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1335435) (lf 3195179) (lf 8191020978444014092300) (lf 1335435)) (node (lf 55528357437477) (lf 864786795295408174) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592315) (lf 756690506821730332) (lf 4362592315) (lf 4362592315)) (node (lf 16711999657) (lf 1112496869495832588) (lf 16711999657) (lf 16711999657))) (node (node (lf 147336437276676) (lf 3211615) (lf 693632416530776078) (lf 147336437276676)) (node (lf 1342130966965370924) (lf 1035933476740448320) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1035945575395639430) (lf 1144001175227334686) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139654017630382) (lf 98418103107610) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7822230220957885309074) (lf 123154967126112) (lf 882786899415564308) (lf 7822230220957885309074)) (node (lf 434227) (lf 1117019160754192486) (lf 434227) (lf 434227)) (node (lf 12618104422856248672278) (lf 7084387492795500675124) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615723) (lf 999906881429028932) (lf 8389615723) (lf 8389615723))) (node (node (lf 237581) (lf 1116999920441557020) (lf 1071960077219250236) (lf 237581)) (node (lf 16711622809) (lf 139647641436232) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862815) (lf 9298185957018279116896) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162371) (lf 8707529810309797806088) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3506487) (lf 7305649320498383061004) (lf 4630814725)) (node (lf 125906229436549) (lf 1144009972192886830) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325167) (lf 8412499009715336232988) (lf 17114325167) (lf 17114325167)) (node (lf 1007723) (lf 806229005224329230) (lf 1007723) (lf 1007723))) (node (node (lf 1216014783430770703) (lf 3260781) (lf 7231970431693979353102) (lf 1216014783430770703)) (node (lf 103915728511117) (lf 9329049672) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925315) (lf 1134999473396514856) (lf 1925315) (lf 1925315)) (node (lf 2023651) (lf 891811143516471332) (lf 2023651) (lf 2023651))) (node (node (lf 10671546503) (lf 783709907374686232) (lf 891809493577941018) (lf 10671546503)) (node (lf 134702859493557) (lf 774702708455473176) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101239449) (lf 864793390553235514) (lf 15101239449) (lf 15101239449)) (node (lf 8389615725) (lf 135802974634054) (lf 8389615725) (lf 8389615725))) (node (node (lf 2080595983) (lf 1116979578335592478) (lf 130853695914094) (lf 2080595983)) (node (lf 35738222026797) (lf 139647641436272) (lf 35738222026797) (lf 35738222026797)) (node (lf 106993846205060452603936802) (lf 806222407751811080) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3326217) (lf 8707601867903835865096) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 8781496932788888633356) (lf 4764852231)) (node (lf 15503581351) (lf 107214464221236) (lf 15503581351) (lf 15503581351)) (node (lf 565315) (lf 8412580074508629049372) (lf 565315) (lf 565315)) (node (lf 13429788193594314407980) (lf 1062947927880466446) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11879456905) (lf 3473779) (lf 8781650056275731136526) (lf 11879456905)) (node (lf 7449468943) (lf 1117009265149542484) (lf 7449468943) (lf 7449468943)) (node (lf 7449731087) (lf 9298023798844391161900) (lf 7449731087) (lf 7449731087)) (node (lf 7852564565) (lf 107763951657028) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393365) (lf 1134990678310223896) (lf 999883788262293530) (lf 12416393365)) (node (lf 1515687) (lf 86871082860574) (lf 1515687) (lf 1515687)) (node (lf 14967070931) (lf 9298167925027583557696) (lf 14967070931) (lf 14967070931)) (node (lf 69826438225983) (lf 130850474541107) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 855771350710796430) (lf 963862688562855976) (lf 8707755023276515573828) (lf 855771350710796430)) (node (lf 68723570810909) (lf 783709902878392344) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906676963) (lf 882803942382665736) (lf 15906676963) (lf 15906676963)) (node (lf 3522835) (lf 7305793433487435923464) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 548899) (lf 3326241) (lf 7231763265011608305676) (lf 548899)) (node (lf 1297089473536032792) (lf 1008913530458210348) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 139101174472861) (lf 1134990677303492632) (lf 139101174472861) (lf 139101174472861)) (node (lf 13208400242012120989734) (lf 1112467182681440268) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 9740205152083657170948) (lf 3359063) (lf 6936642382528994508814) (lf 9740205152083657170948)) (node (lf 12416524453) (lf 1144016569262653498) (lf 12416524453) (lf 12416524453)) (node (lf 56630687899719) (lf 7084324430306089467934) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438094895) (lf 999880487445356564) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 83417800140907063963435012) (lf 85771571781660) (lf 1062946279015677972) (lf 83417800140907063963435012)) (node (lf 97318524493969) (lf 1144037459983581280) (lf 97318524493969) (lf 97318524493969)) (node (lf 7852433429) (lf 9150449847353957941294) (lf 7852433429) (lf 7852433429)) (node (lf 2023655) (lf 999902483382517820) (lf 2023655) (lf 2023655))) (node (node (lf 1946378253) (lf 107212853280796) (lf 8707755005684329529380) (lf 1946378253)) (node (lf 3825541145) (lf 105562780532800) (lf 3825541145) (lf 3825541145)) (node (lf 53332690001951) (lf 1144040757645852744) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023743041) (lf 7231763262812585050120) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1597603) (lf 3326251) (lf 6051225687487578062860) (lf 1597603)) (node (lf 88255274414894044227608610) (lf 954858787842981934) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228341791) (lf 7084324429206577840156) (lf 4228341791) (lf 4228341791)) (node (lf 15436906664) (lf 1112511163147206668) (lf 15436906664) (lf 15436906664))) (node (node (lf 86321394720901) (lf 3514795) (lf 7305649321597894688782) (lf 86321394720901)) (node (lf 3020201997) (lf 1116998270033264704) (lf 3020201997) (lf 3020201997)) (node (lf 180324806459400) (lf 9297996775047603634216) (lf 180324806459400) (lf 180324806459400)) (node (lf 202318730371180) (lf 999897533902471194) (lf 202318730371180) (lf 202318730371180))) (node (node (lf 1237015) (lf 9664815216) (lf 891794098670321684) (lf 1237015)) (node (lf 1482931) (lf 136348770959472) (lf 1482931) (lf 1482931)) (node (lf 14430134471) (lf 8265006135112823734324) (lf 14430134471) (lf 14430134471)) (node (lf 17114833147) (lf 1071964470836232243) (lf 17114833147) (lf 17114833147))) (node (node (lf 4093878293) (lf 1144000076588236828) (lf 1062957276011003972) (lf 4093878293)) (node (lf 4094124059) (lf 1144030863249358932) (lf 4094124059) (lf 4094124059)) (node (lf 1008928926708973726) (lf 9298276029010826690656) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227907) (lf 6936669400828223897608) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3277117) (lf 738667313292935180) (lf 13221568645)) (node (lf 8412526037914533249156) (lf 878307492533633076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8657575997) (lf 7084360458003596869660) (lf 8657575997) (lf 8657575997)) (node (lf 16040943843) (lf 96766553120782) (lf 16040943843) (lf 16040943843))) (node (node (lf 783705509597364358) (lf 3211631) (lf 8781496933888400261134) (lf 783705509597364358)) (node (lf 130304812884133) (lf 138551552344136) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053962173263921290) (lf 9372080988917983051816) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 2056371) (lf 1062939679999754276) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 83572212432920) (lf 96767359057946) (lf 1253401)) (node (lf 134702859460757) (lf 1134990678645768216) (lf 134702859460757) (lf 134702859460757)) (node (lf 123159665344664) (lf 1144016568389795898) (lf 123159665344664) (lf 123159665344664)) (node (lf 8389500989) (lf 1071978769118249054) (lf 8389500989) (lf 8389500989))) (node (node (lf 4228112399) (lf 878296496611885096) (lf 882808889648119868) (lf 4228112399)) (node (lf 33539064504349) (lf 6346382606463792283672) (lf 33539064504349) (lf 33539064504349)) (node (lf 15772475619) (lf 666607519627640840) (lf 15772475619) (lf 15772475619)) (node (lf 3260685) (lf 882802293115224072) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 8707745985290935238668) (lf 11208302727)) (node (lf 22542605918217) (lf 1135014320561684532) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 1008892084880998428) (lf 1614019) (lf 1614019)) (node (lf 139104127590605) (lf 1071955127135223822) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1812111379) (lf 3375481) (lf 1071934785230585870) (lf 1812111379)) (node (lf 131403519221927) (lf 1144030862913814612) (lf 131403519221927) (lf 131403519221927)) (node (lf 1671312) (lf 94565516771372) (lf 1671312) (lf 1671312)) (node (lf 16712114405) (lf 135802975027270) (lf 16712114405) (lf 16712114405))) (node (node (lf 32437673631771) (lf 711654512359882780) (lf 891809494249029668) (lf 32437673631771)) (node (lf 1466535) (lf 1026913083681701928) (lf 1466535) (lf 1466535)) (node (lf 16846119067) (lf 9371972915721065496640) (lf 16846119067) (lf 16846119067)) (node (lf 140204578824383) (lf 5460866824533992112136) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 999903581552427150) (lf 92368305782824) (lf 8781650085962545086532) (lf 999903581552427150)) (node (lf 95509714816837451367415836) (lf 9150449835259330035736) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 130307497681061) (lf 891787500996575240) (lf 130307497681061) (lf 130307497681061)) (node (lf 3277077) (lf 882780302345797640) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 8781289767206029213708) (lf 1204357)) (node (lf 811043) (lf 1116987274916986924) (lf 811043) (lf 811043)) (node (lf 139100905906333) (lf 9372080980121890029592) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040911047) (lf 1112473779751305228) (lf 16040911047) (lf 16040911047))) (node (node (lf 756683911430455428) (lf 3539287) (lf 8707529813608332689422) (lf 756683911430455428)) (node (lf 12416524425) (lf 954868683447631936) (lf 12416524425) (lf 12416524425)) (node (lf 98531217785703672605851654) (lf 864777997390446622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110621361574202983892762670) (lf 1062930883906732052) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 83418980840616371656237060) (lf 94567664803884) (lf 7305757411287486660628) (lf 83418980840616371656237060)) (node (lf 106114751766673) (lf 125357412712548) (lf 106114751766673) (lf 106114751766673)) (node (lf 16443416773) (lf 1144009971320029230) (lf 16443416773) (lf 16443416773)) (node (lf 13872528070710259515448) (lf 1062952874139287612) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1946378261) (lf 1008892087766876188) (lf 8781650068370359042084) (lf 1946378261)) (node (lf 12416622761) (lf 1135012668878323776) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664186958) (lf 1135043453861691464) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889590849) (lf 639585922467348488) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1409359877) (lf 3391797) (lf 7305604284502109274124) (lf 1409359877)) (node (lf 88255274414894044227608580) (lf 1035923581135798318) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575611) (lf 774704905331245084) (lf 12953575611) (lf 12953575611)) (node (lf 1925227) (lf 1071955127001006092) (lf 1925227) (lf 1925227))) (node (node (lf 7527046280383705464964) (lf 3457381) (lf 738668412804562958) (lf 7527046280383705464964)) (node (lf 7315234829) (lf 1144019867797536832) (lf 7315234829) (lf 7315234829)) (node (lf 876611) (lf 9298023796645367906344) (lf 876611) (lf 876611)) (node (lf 679987) (lf 98416626499610) (lf 679987) (lf 679987))) (node (node (lf 5838659603) (lf 138551552508028) (lf 8781713109969049321492) (lf 5838659603)) (node (lf 1482805) (lf 139647305891952) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 9371810779537410097204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114816747) (lf 107764153057348) (lf 17114816747) (lf 17114816747))) (node (node (lf 103914386186381) (lf 810734803673841694) (lf 1062958375522631750) (lf 103914386186381)) (node (lf 105016045559963) (lf 1135030261064368224) (lf 105016045559963) (lf 105016045559963)) (node (lf 8657838175) (lf 1135043453861691504) (lf 8657838175) (lf 8657838175)) (node (lf 3416479) (lf 8707556831907562078216) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 999895883695505420) (lf 11074183301)) (node (lf 3154452519) (lf 954870335466537012) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171377) (lf 9297969746852769595420) (lf 106115557171377) (lf 106115557171377)) (node (lf 68727060930667) (lf 1112492471583473678) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 97316511015053) (lf 3408241) (lf 8707745986390446866446) (lf 97316511015053)) (node (lf 1062946280693858444) (lf 963886881576763476) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15906480325) (lf 9297942734051098345516) (lf 15906480325) (lf 15906480325)) (node (lf 2007157) (lf 90168543830052) (lf 2007157) (lf 2007157))) (node (node (lf 3825410069) (lf 1008889888743620632) (lf 8707745992987516633114) (lf 3825410069)) (node (lf 9002839869819446395028) (lf 85771571232796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136354475966616) (lf 1008911876090298432) (lf 136354475966616) (lf 136354475966616)) (node (lf 139105000128748) (lf 122057804218462) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 52228882915343) (lf 878300894658461736) (lf 891816088902877244) (lf 52228882915343)) (node (lf 68723570860061) (lf 8264843990133075312664) (lf 68723570860061) (lf 68723570860061)) (node (lf 59930162520133) (lf 738665109102297096) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211535) (lf 1071953477465128968) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355835527) (lf 3457353) (lf 8707754992490189996044) (lf 13355835527)) (node (lf 10920724715757726105608) (lf 878307492936286266) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1613893) (lf 1144000075715379228) (lf 1613893) (lf 1613893)) (node (lf 1067481769849749676) (lf 78073916481550) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 82814444134824463330082835) (lf 3473785) (lf 8191048004439824875540) (lf 82814444134824463330082835)) (node (lf 131403384938639) (lf 117660831318102) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 1008900882047959084) (lf 5839167571) (lf 5839167571)) (node (lf 16980549845) (lf 129754386006124) (lf 16980549845) (lf 16980549845))) (node (node (lf 10404369013426501156891) (lf 878294296783290396) (lf 96768030146596) (lf 10404369013426501156891)) (node (lf 2023615) (lf 1144006673993547816) (lf 2023615) (lf 2023615)) (node (lf 8389353557) (lf 9298276011418640646208) (lf 8389353557) (lf 8389353557)) (node (lf 1148555360443678910) (lf 6936606350433440595976) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6509813789) (lf 1134999474403246120) (lf 1071964472044535876) (lf 6509813789)) (node (lf 106115557187741) (lf 1143997876692123672) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906676901) (lf 1062924286098300936) (lf 15906676901) (lf 15906676901)) (node (lf 3375385) (lf 891787501600555016) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155653) (lf 3195163) (lf 1062924287440945160) (lf 155653)) (node (lf 6509797401) (lf 878304193461829676) (lf 1062958372301406278) (lf 6509797401)) (node (lf 103916399599773) (lf 9298122867041077215256) (lf 103916399599773) (lf 103916399599773)) (node (lf 134706081079461) (lf 1112519958971924488) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 40134925950983) (lf 3244363) (lf 999876091680899084) (lf 40134925950983)) (node (lf 11342766245) (lf 1008913531397734458) (lf 11342766245) (lf 11342766245)) (node (lf 11953940565910645915652) (lf 1116978477548830748) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 69826572574823) (lf 98418103058452) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1220629) (lf 3416479) (lf 7305649324896429572116) (lf 1220629)) (node (lf 1071961176731410574) (lf 1144031966183538774) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14698602707) (lf 1116987273641852972) (lf 14698602707) (lf 14698602707)) (node (lf 9298276040562678857908) (lf 135805659381870) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6862900449933387776138) (lf 810733704162213916) (lf 8781496945983028166692) (lf 6862900449933387776138)) (node (lf 1515577) (lf 1116987275252531244) (lf 1515577) (lf 1515577)) (node (lf 8389304349) (lf 1144031961552699464) (lf 8389304349) (lf 8389304349)) (node (lf 70927023841393) (lf 8781280757807751200776) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1335431) (lf 3506473) (lf 6936642381429482881036) (lf 1335431)) (node (lf 29139809902627) (lf 1144021519279570988) (lf 29139809902627) (lf 29139809902627)) (node (lf 9298010295745849426076) (lf 9297870667660967264284) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076870067985174806694) (lf 135801498337292) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1171595) (lf 3293533) (lf 7231817309306648477710) (lf 1171595)) (node (lf 7181131823) (lf 1008913531800387648) (lf 7181131823) (lf 7181131823)) (node (lf 117661100425350) (lf 1144001175227007006) (lf 117661100425350) (lf 117661100425350)) (node (lf 139654017663206) (lf 1112519959777230868) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 117110136283269) (lf 9664266307) (lf 8191237155624174780436) (lf 117110136283269)) (node (lf 864788446912512144) (lf 1144039662764933220) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 52232641470535) (lf 9150620984139798331438) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039993) (lf 891820483057057843) (lf 2039993) (lf 2039993))) (node (node (lf 4093878293) (lf 85771236016156) (lf 891816092124102716) (lf 4093878293)) (node (lf 16711688377) (lf 9664593992) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862875) (lf 9298185950421209350228) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926621089857) (lf 7231790284410349322248) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 4630618117) (lf 3408183) (lf 792723703766220812) (lf 4630618117)) (node (lf 99517413499013) (lf 1116999921649516590) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819325087) (lf 783712101901647900) (lf 12819325087) (lf 12819325087)) (node (lf 8255299691) (lf 806225706689396750) (lf 8255299691) (lf 8255299691))) (node (node (lf 1215997190170861574) (lf 3178861) (lf 1062946278613024782) (lf 1215997190170861574)) (node (lf 103915728511141) (lf 123158389325896) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925325) (lf 9150593959243499175976) (lf 1925325) (lf 1925325)) (node (lf 2007251) (lf 846775147242684452) (lf 2007251) (lf 2007251))) (node (node (lf 10268893319) (lf 711652313336627224) (lf 8191093043734633545754) (lf 10268893319)) (node (lf 93091568007182266614972436) (lf 1144050657881211000) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101255833) (lf 9298185932829023305780) (lf 15101255833) (lf 15101255833)) (node (lf 9372081034554964132026) (lf 1112519963132674118) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 846763051944411276) (lf 963857191004717086) (lf 122057602891870) (lf 846763051944411276)) (node (lf 1126004372998078618) (lf 1144039659342381156) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6913040483) (lf 12013928567) (lf 6913040483) (lf 6913040483)) (node (lf 3211529) (lf 7231862342004387381256) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 7305757406889440149516) (lf 4764803079)) (node (lf 11745419427) (lf 1026927929504596020) (lf 11745419427) (lf 11745419427)) (node (lf 106115624272048) (lf 864776895194464284) (lf 106115624272048) (lf 106115624272048)) (node (lf 68726792429613) (lf 999877190588547086) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 97316510998665) (lf 3359091) (lf 8781541969884674048014) (lf 97316510998665)) (node (lf 3154436111) (lf 1035944475614822484) (lf 3154436111) (lf 3154436111)) (node (lf 5302181903) (lf 9297996777246626889772) (lf 5302181903) (lf 5302181903)) (node (lf 8389566565) (lf 135802303938620) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893321) (lf 107212585173016) (lf 891797397205205018) (lf 10268893321)) (node (lf 93696104730989123072213014) (lf 1116978479159509020) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 745499) (lf 9371900858127027437632) (lf 745499) (lf 745499)) (node (lf 139104597409980) (lf 1112519965682810988) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 122608365592731) (lf 107213658587176) (lf 1062952874743267388) (lf 122608365592731)) (node (lf 68723839311917) (lf 9371702677753190219800) (lf 68723839311917) (lf 68723839311917)) (node (lf 64328208785445) (lf 135801498304520) (lf 64328208785445) (lf 64328208785445)) (node (lf 3391763) (lf 8707709954294892953608) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 548871) (lf 3178785) (lf 6051171644292049518604) (lf 548871)) (node (lf 10625756967207314882584) (lf 107213927022636) (lf 1071978765695696990) (lf 10625756967207314882584)) (node (lf 139101174472885) (lf 9298167903037351002136) (lf 139101174472885) (lf 139101174472885)) (node (lf 1892455) (lf 135798813884424) (lf 1892455) (lf 1892455))) (node (node (lf 9740205143286557491204) (lf 3375445) (lf 5682263785514463297550) (lf 9740205143286557491204)) (node (lf 97318121808009) (lf 1116999922454822970) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670172895966150788) (lf 9372062967922403770396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438324327) (lf 1112492471986126868) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46731190542357) (lf 3473791) (lf 882802293920530452) (lf 46731190542357)) (node (lf 106114751783085) (lf 1117015865977405536) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933445) (lf 864786790799114286) (lf 5704933445) (lf 5704933445)) (node (lf 974935) (lf 16577331328) (lf 974935) (lf 974935))) (node (node (lf 8043618172539877081226) (lf 864776899690758172) (lf 8781532974780047196196) (lf 8043618172539877081226)) (node (lf 8120639541) (lf 1026916382216585262) (lf 8120639541) (lf 8120639541)) (node (lf 1567320846086340636) (lf 1144037459110920264) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 70927023808609) (lf 6051171642093026263048) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1597579) (lf 3244331) (lf 8707529812508821061644) (lf 1597579)) (node (lf 55528894308389) (lf 878307492130979886) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592303) (lf 6420241642551826022428) (lf 4362592303) (lf 4362592303)) (node (lf 16711983273) (lf 891811141905858572) (lf 16711983273) (lf 16711983273))) (node (node (lf 147337511018500) (lf 3277151) (lf 792723703900438542) (lf 147337511018500)) (node (lf 1342130966965354530) (lf 1035935129564659776) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 40136939708425) (lf 8264925063722461151272) (lf 40136939708425) (lf 40136939708425)) (node (lf 70926084202605) (lf 846775146571595802) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7822230218758660702340) (lf 123158389719136) (lf 8191246162823429537812) (lf 7822230218758660702340)) (node (lf 483379) (lf 1135033563021803622) (lf 483379) (lf 483379)) (node (lf 12618104419007622332438) (lf 8264979113515059462196) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389615675) (lf 999906877402497092) (lf 8389615675) (lf 8389615675))) (node (node (lf 499741) (lf 1134992877333479452) (lf 103365905219644) (lf 499741)) (node (lf 9150449853405299277976) (lf 1008922874427998292) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699612319) (lf 1117015860944175200) (lf 140202699612319) (lf 140202699612319)) (node (lf 3187075) (lf 8781316786604770230280) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3522871) (lf 8191093036038052151308) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 1144021519413788718) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325151) (lf 9150368772665060474908) (lf 17114325151) (lf 17114325151)) (node (lf 16040960235) (lf 738668407637180430) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593105864873598982) (lf 3309933) (lf 7305757407988951777294) (lf 9961593105864873598982)) (node (lf 130304812916909) (lf 13087146056) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925339) (lf 1144006672785473576) (lf 1925339) (lf 1925339)) (node (lf 2023603) (lf 999897534573559844) (lf 2023603) (lf 2023603))) (node (node (lf 14429708439) (lf 810731505138958360) (lf 999895884635029530) (lf 14429708439)) (node (lf 101716973625493) (lf 783709907710230552) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711852185) (lf 9150449853951027707962) (lf 16711852185) (lf 16711852185)) (node (lf 8658067565) (lf 1062971569863491678) (lf 8658067565) (lf 8658067565))) (node (node (lf 6375596059) (lf 1134993976845107230) (lf 7305793462074738245692) (lf 6375596059)) (node (lf 35738222026781) (lf 1135043455203901560) (lf 35738222026781) (lf 35738222026781)) (node (lf 15504023779) (lf 1112467182413004808) (lf 15504023779) (lf 15504023779)) (node (lf 3178765) (lf 8781388844198808289288) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764917767) (lf 3342661) (lf 846753704350023692) (lf 4764917767)) (node (lf 15503515783) (lf 1116991672963498036) (lf 15503515783) (lf 15503515783)) (node (lf 581699) (lf 864776897878818844) (lf 581699) (lf 581699)) (node (lf 13429788191944845590572) (lf 1062927585371848718) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 792713258540826760) (lf 3506547) (lf 999877191192526862) (lf 792713258540826760)) (node (lf 61026049777679) (lf 1117009268907638868) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101173905) (lf 9371810775139363586092) (lf 15101173905) (lf 15101173905)) (node (lf 7852564533) (lf 135802840809540) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393353) (lf 1135014318682636312) (lf 1071941382300352538) (lf 12416393353)) (node (lf 1515671) (lf 774711504548495400) (lf 1515671) (lf 1515671)) (node (lf 16846151899) (lf 9371954901322555981888) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711704186634747966) (lf 130853897240686) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 999886538786652302) (lf 1008898684836642856) (lf 8781541999571487998020) (lf 999886538786652302)) (node (lf 68723570745373) (lf 8265006119719660945432) (lf 68723570745373) (lf 68723570745373)) (node (lf 15369789637) (lf 1112496869227397128) (lf 15369789637) (lf 15369789637)) (node (lf 3178773) (lf 8191237149027105013768) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 9518817198302440767492) (lf 3178789) (lf 7305550241306580729868) (lf 9518817198302440767492)) (node (lf 1335331) (lf 1026927928967725100) (lf 1335331) (lf 1335331)) (node (lf 103915996946589) (lf 1143997876692451352) (lf 103915996946589) (lf 103915996946589)) (node (lf 16040911075) (lf 806225706555179020) (lf 16040911075) (lf 16040911075))) (node (node (lf 92918464454791) (lf 3408215) (lf 7231790287708884205582) (lf 92918464454791)) (node (lf 11342749833) (lf 1144021520219095098) (lf 11342749833) (lf 11342749833)) (node (lf 47833655336967) (lf 8412490003615593103390) (lf 47833655336967) (lf 47833655336967)) (node (lf 110621361578709332567834702) (lf 999897533499818004) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 83418980732527781374738436) (lf 107212853870620) (lf 1071953478270435348) (lf 83418980732527781374738436)) (node (lf 106114751783057) (lf 1144037463741677664) (lf 106114751783057) (lf 106114751783057)) (node (lf 12544308434414017740820) (lf 9298023799943902789678) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023639) (lf 1112511166368432188) (lf 2023639) (lf 2023639))) (node (node (lf 4093878299) (lf 954848892238331932) (lf 8781541981979301953572) (lf 4093878299)) (node (lf 8120639529) (lf 1008911879311720512) (lf 8120639529) (lf 8120639529)) (node (lf 69825364451415) (lf 136347495825480) (lf 69825364451415) (lf 69825364451415)) (node (lf 70927023611969) (lf 8190993954647226564616) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 792718206208000012) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 954870335063883822) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341883) (lf 774704902646890524) (lf 8523341883) (lf 8523341883)) (node (lf 136354878750888) (lf 1062947927746248716) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 95118293082253) (lf 3228003) (lf 8191093037137563779086) (lf 95118293082253)) (node (lf 7315234853) (lf 1116999922857476160) (lf 7315234853) (lf 7315234853)) (node (lf 745551) (lf 864783492264230952) (lf 745551) (lf 745551)) (node (lf 958547) (lf 1062947928685772826) (lf 958547) (lf 958547))) (node (node (lf 1677910035) (lf 13087408240) (lf 8707863083279293595668) (lf 1677910035)) (node (lf 1532083) (lf 136352529055856) (lf 1532083) (lf 1532083)) (node (lf 14967038151) (lf 864790092018352180) (lf 14967038151) (lf 14967038151)) (node (lf 16980599019) (lf 1071964475467087940) (lf 16980599019) (lf 16980599019))) (node (node (lf 4093878285) (lf 1144021518205829148) (lf 1071964475265761348) (lf 4093878285)) (node (lf 8254890043) (lf 1026938372449140822) (lf 8254890043) (lf 8254890043)) (node (lf 1144037465621479582) (lf 9372063005305799114848) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3252619) (lf 7231817306008113594376) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 3309885) (lf 846773496364630028) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 98965375221812) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8657575993) (lf 8264952078723155656732) (lf 8657575993) (lf 8657575993)) (node (lf 16846282987) (lf 98418103009294) (lf 16846282987) (lf 16846282987))) (node (node (lf 783713206245908618) (lf 3260783) (lf 846754803861651470) (lf 783713206245908618)) (node (lf 130303739076749) (lf 139647305891912) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679557) (lf 7084333445201925619756) (lf 1679557) (lf 1679557)) (node (lf 1859763) (lf 1071946878650048548) (lf 1859763) (lf 1859763))) (node (node (lf 1677910037) (lf 107212584845336) (lf 7231970438291049119770) (lf 1677910037)) (node (lf 134702322458773) (lf 1143997877900525592) (lf 134702322458773) (lf 134702322458773)) (node (lf 1117015867253227672) (lf 9298167921729048674362) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 114852675792889672658419772) (lf 1071978765091717214) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6375596047) (lf 783718703467708456) (lf 8191246184813662093372) (lf 6375596047)) (node (lf 68723570860085) (lf 6641530511643681980440) (lf 68723570860085) (lf 68723570860085)) (node (lf 15504007331) (lf 1112470480947937288) (lf 15504007331) (lf 15504007331)) (node (lf 3293453) (lf 891809492369981448) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 8781532961585907662860) (lf 13355786375)) (node (lf 31338833158153) (lf 1144013270727770164) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630403) (lf 85769423749148) (lf 1630403) (lf 1630403)) (node (lf 139104127590573) (lf 1112519959374577678) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5570207763) (lf 3408249) (lf 792718206744870932) (lf 5570207763)) (node (lf 105015240155279) (lf 1144030866671910996) (lf 105015240155279) (lf 105015240155279)) (node (lf 15034056848) (lf 1116987273641525292) (lf 15034056848) (lf 15034056848)) (node (lf 16712114389) (lf 122057602613299) (lf 16712114389) (lf 16712114389))) (node (node (lf 50031738707987) (lf 711654507528044572) (lf 999895885306118180) (lf 50031738707987)) (node (lf 1466519) (lf 92368641327144) (lf 1466519) (lf 1466519)) (node (lf 1126021967331868826) (lf 1116998268758130752) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 140204578693311) (lf 5682227753418909384712) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 8191210140077751713934) (lf 107213658914856) (lf 999906878006476868) (lf 8191210140077751713934)) (node (lf 95509714830349899516968988) (lf 9298023787849274884120) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 125909316706469) (lf 999873890375589896) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293461) (lf 8191246156226359771144) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 639588121490604044) (lf 1335429)) (node (lf 11208532131) (lf 1116999921515298860) (lf 11208532131) (lf 11208532131)) (node (lf 7084401006900703232156) (lf 6641539521041959993372) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16040911015) (lf 806234502648332300) (lf 16040911015) (lf 16040911015))) (node (node (lf 756688309476966532) (lf 3178845) (lf 8781316789903305113614) (lf 756688309476966532)) (node (lf 6789194545579406164104) (lf 954870336271843392) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 98531217821732469624815622) (lf 9298023791147809767454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203773485287) (lf 1112518860265586708) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 99516339658901) (lf 107213927612460) (lf 8191201126827155750932) (lf 99516339658901)) (node (lf 106114751733905) (lf 1117018061242564708) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295802005) (lf 1008901981559586862) (lf 14295802005) (lf 14295802005)) (node (lf 1693419988264583224) (lf 1112518862949941308) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 33537051025421) (lf 1008913529384468508) (lf 999889285820432420) (lf 33537051025421)) (node (lf 12416622745) (lf 1144019868133081152) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 1144050653250650184) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889525345) (lf 5682263782215928414216) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 2483101701) (lf 3424565) (lf 8191048000041778364428) (lf 2483101701)) (node (lf 99517413499043) (lf 1035935128356700206) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575599) (lf 9150359765465805717532) (lf 12953575599) (lf 12953575599)) (node (lf 7449976939) (lf 1112519959240359948) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046286980976582794) (lf 3359079) (lf 846773496498847758) (lf 7527046286980976582794)) (node (lf 33538124849165) (lf 1144021520621748288) (lf 33538124849165) (lf 33538124849165)) (node (lf 876635) (lf 9371810772940340330536) (lf 876635) (lf 876635)) (node (lf 111830139851395718072385586) (lf 135800021843994) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838725143) (lf 139647641436227) (lf 1071938083765469204) (lf 5838725143)) (node (lf 33538661720085) (lf 139651063988336) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101255893) (lf 1008905279020531764) (lf 15101255893) (lf 15101255893)) (node (lf 17114816731) (lf 135802840416324) (lf 17114816731) (lf 17114816731))) (node (node (lf 103914386137229) (lf 878300893987373086) (lf 1071965574777389126) (lf 103914386137229)) (node (lf 138001394393243) (lf 1144037460319125600) (lf 138001394393243) (lf 138001394393243)) (node (lf 794719) (lf 1144050653250650224) (lf 794719) (lf 794719)) (node (lf 3482023) (lf 8781343808202534502408) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 1062946278478807052) (lf 13221666949)) (node (lf 6912548903) (lf 963869285632622644) (lf 6912548903) (lf 6912548903)) (node (lf 869299194305118384) (lf 9371756723147742019612) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 68726792478821) (lf 882803942785318926) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 9731956877) (lf 3441009) (lf 8781532962685419290638) (lf 9731956877)) (node (lf 1062952877965025420) (lf 1008922877850550356) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 13758931085) (lf 6862999537914772619308) (lf 13758931085) (lf 13758931085)) (node (lf 8389599349) (lf 98417297588260) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825410057) (lf 1008913529116033048) (lf 8781532969282489057306) (lf 3825410057)) (node (lf 9002857884217955877012) (lf 954848892573876252) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 105560633049152) (lf 1794139) (lf 1794139)) (node (lf 1139548161054703804) (lf 122054381592670) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 87421577519247) (lf 837761898996252712) (lf 8707863105269526151228) (lf 87421577519247)) (node (lf 35738221977645) (lf 702645112269930520) (lf 35738221977645) (lf 35738221977645)) (node (lf 59930162520101) (lf 806234502379896840) (lf 59930162520101) (lf 59930162520101)) (node (lf 3244303) (lf 96766151098376) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355901063) (lf 3490121) (lf 8781541968785162420236) (lf 13355901063)) (node (lf 1333096278779019272) (lf 107214866546746) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 55531042054213) (lf 954848890426392604) (lf 55531042054213) (lf 55531042054213)) (node (lf 1135037413930401964) (lf 135799216537614) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10134659219) (lf 3506553) (lf 8781343814799604269076) (lf 10134659219)) (node (lf 131404458745999) (lf 1117010364661170262) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107603027) (lf 9150593961442522431532) (lf 6107603027) (lf 6107603027)) (node (lf 16980549813) (lf 135805525164140) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404369013426366930962) (lf 774704907143184412) (lf 7231970443788607258660) (lf 10404369013426366930962)) (node (lf 1368215) (lf 864785696119324716) (lf 1368215) (lf 1368215)) (node (lf 6107602973) (lf 9372062987713613070400) (lf 6107602973) (lf 6107602973)) (node (lf 1148555360443547838) (lf 7231754255613330292744) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 4362330137) (lf 1135014319756378152) (lf 8707863110767084290118) (lf 4362330137)) (node (lf 139101174472891) (lf 954846691403137048) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443547845) (lf 1062947927477813256) (lf 16443547845) (lf 16443547845)) (node (lf 3408153) (lf 8707863076682223829000) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 1071931486695702536) (lf 286725)) (node (lf 6510092313) (lf 864785695783780396) (lf 1071965571556163654) (lf 6510092313)) (node (lf 139100906021037) (lf 9371909843336049639448) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307497435301) (lf 74775381041160) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 40133852209157) (lf 3260747) (lf 8781713105571002810380) (lf 40133852209157)) (node (lf 11879653543) (lf 102263910432826) (lf 11879653543) (lf 11879653543)) (node (lf 1026937276964839618) (lf 1134992876326748188) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129856897071) (lf 96766956331028) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46730922074131) (lf 3359103) (lf 8707601874500905631764) (lf 46730922074131)) (node (lf 8781505959783715618958) (lf 1026943873429831776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 1135001672419770412) (lf 14430134419) (lf 14430134419)) (node (lf 991351) (lf 11812208691) (lf 991351) (lf 991351))) (node (node (lf 8043492070650799079562) (lf 810733699330375708) (lf 7305793448880598712356) (lf 8043492070650799079562)) (node (lf 4362543157) (lf 1135001673762045996) (lf 4362543157) (lf 4362543157)) (node (lf 1567320846489043028) (lf 123152819290184) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 70927023841377) (lf 630578723212591112) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1597575) (lf 3522857) (lf 7231790286609372577804) (lf 1597575)) (node (lf 55528088969251) (lf 810743599766863918) (lf 55528088969251) (lf 55528088969251)) (node (lf 9298023808193998979228) (lf 7084306414808068325404) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16711999717) (lf 846775145632071692) (lf 16711999717) (lf 16711999717))) (node (node (lf 1269899) (lf 3342685) (lf 8191048001141289992206) (lf 1269899)) (node (lf 1342104577880981538) (lf 1026926277485690944) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 126457193447558) (lf 1116979577060458526) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407344877742) (lf 98416223846420) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 6641530511650192507012) (lf 13087408200) (lf 8707745989688981749780) (lf 6641530511650192507012)) (node (lf 864788446778294416) (lf 126453166243942) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 52232641372183) (lf 9371981913024715604014) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056315) (lf 891820490371940420) (lf 2056315) (lf 2056315))) (node (node (lf 237589) (lf 107212853608476) (lf 999902483181191228) (lf 237589)) (node (lf 12416524441) (lf 136349106503752) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862871) (lf 1135023662652325972) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926620958785) (lf 7305577260705321746440) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 6936714439023520940044) (lf 2483200005)) (node (lf 125906229502117) (lf 1135002772938129454) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325179) (lf 7822203199355556839452) (lf 17114325179) (lf 17114325179)) (node (lf 909419) (lf 1112470481350590478) (lf 909419) (lf 909419))) (node (node (lf 1216014782356905990) (lf 3195245) (lf 1071953477867782158) (lf 1216014782356905990)) (node (lf 97318390243469) (lf 125357412614216) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679499) (lf 9298167911833444024360) (lf 1679499) (lf 1679499)) (node (lf 2007219) (lf 882803944261713956) (lf 2007219) (lf 2007219))) (node (node (lf 10671546515) (lf 756688309610414104) (lf 846773497304154138) (lf 10671546515)) (node (lf 103916265447589) (lf 1144052853146370172) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711868569) (lf 1116991671688364084) (lf 16711868569) (lf 16711868569)) (node (lf 2072701) (lf 108863664685126) (lf 2072701) (lf 2072701))) (node (node (lf 103364630315148) (lf 1008893187278503966) (lf 1071986465498316908) (lf 103364630315148)) (node (lf 1548349) (lf 136349106503792) (lf 1548349) (lf 1548349)) (node (lf 7181475939) (lf 806221308240166920) (lf 7181475939) (lf 7181475939)) (node (lf 3227913) (lf 7305649318299359805448) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543626759) (lf 3227973) (lf 8191201122429109239820) (lf 1543626759)) (node (lf 15503515811) (lf 1035926879670681652) (lf 15503515811) (lf 15503515811)) (node (lf 106115490054320) (lf 7822284264148849655836) (lf 106115490054320) (lf 106115490054320)) (node (lf 13429788193594314408036) (lf 1112511163281424398) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731940489) (lf 3391859) (lf 891790800135438350) (lf 9731940489)) (node (lf 4228243471) (lf 116557561593940) (lf 4228243471) (lf 4228243471)) (node (lf 7449862223) (lf 864785693971841068) (lf 7449862223) (lf 7449862223)) (node (lf 8389566549) (lf 107763951239219) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715094446217) (lf 1116976279800709144) (lf 8707863086577828479002) (lf 101715094446217)) (node (lf 1515699) (lf 1134992877669023772) (lf 1515699) (lf 1515699)) (node (lf 8255168603) (lf 1008911877164236864) (lf 8255168603) (lf 8255168603)) (node (lf 2089087) (lf 129754385612908) (lf 2089087) (lf 2089087))) (node (node (lf 122606218043535) (lf 954855489308098600) (lf 1071960073998024764) (lf 122606218043535)) (node (lf 33538661785629) (lf 6420241640352802766872) (lf 33538661785629) (lf 33538661785629)) (node (lf 13134604257418382426180) (lf 846751500763291656) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3473683) (lf 8781496930589865377800) (lf 3473683) (lf 3473683))))) (node (node (node (node (lf 286739) (lf 3211553) (lf 792711609138135052) (lf 286739)) (node (lf 1297089473536049180) (lf 954870334929666092) (lf 1071986462277091436) (lf 1297089473536049180)) (node (lf 106115557073053) (lf 9371954879332323426328) (lf 106115557073053) (lf 106115557073053)) (node (lf 61029808136231) (lf 806222408020246540) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9740205152082650513412) (lf 3391829) (lf 6051198666989325418510) (lf 9740205152082650513412)) (node (lf 11879653541) (lf 1135009370007896122) (lf 11879653541) (lf 11879653541)) (node (lf 1630279) (lf 9372080982320913285148) (lf 1630279) (lf 1630279)) (node (lf 69826438324271) (lf 882803943187972116) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46732801155093) (lf 3506559) (lf 891809493175287828) (lf 46732801155093)) (node (lf 97318524526737) (lf 1135030260728823904) (lf 97318524526737) (lf 97318524526737)) (node (lf 7852433477) (lf 8265006131814288850990) (lf 7852433477) (lf 7852433477)) (node (lf 2040055) (lf 882808893070671932) (lf 2040055) (lf 2040055))) (node (node (lf 1286173) (lf 878307490923020316) (lf 882795695508586532) (lf 1286173)) (node (lf 4362543145) (lf 98965710766132) (lf 4362543145) (lf 4362543145)) (node (lf 1567320846488993820) (lf 1135032458745249864) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 70927023808577) (lf 792711608869699592) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1335443) (lf 3260715) (lf 8781316788803793485836) (lf 1335443)) (node (lf 55528894341157) (lf 95666840338478) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523358271) (lf 6641602571436743295004) (lf 8523358271) (lf 8523358271)) (node (lf 16644882660) (lf 999876089398845452) (lf 16644882660) (lf 16644882660))) (node (node (lf 147337511141389) (lf 3318163) (lf 6936714440123032567822) (lf 147337511141389)) (node (lf 1417261) (lf 105562445316160) (lf 1417261) (lf 1417261)) (node (lf 180324806475844) (lf 6862999535715749363752) (lf 180324806475844) (lf 180324806475844)) (node (lf 202317723713644) (lf 882803943590625306) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 7822230220957683957892) (lf 125357412974692) (lf 8707754996888236507156) (lf 7822230220957683957892)) (node (lf 417827) (lf 1144040758518464614) (lf 417827) (lf 417827)) (node (lf 12618104422856248573974) (lf 9297996781644673400884) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8523833451) (lf 1112511166905303108) (lf 8523833451) (lf 8523833451))) (node (node (lf 33537050976269) (lf 1134992876326379548) (lf 891820490170613828) (lf 33537050976269)) (node (lf 1531963) (lf 116557897138260) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 1135030259722092640) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195139) (lf 666607520231620616) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 8707601870102859120652) (lf 10000343173)) (node (lf 8412526040113757855906) (lf 878304193998700596) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 9371729701549977747484) (lf 1581121) (lf 1581121)) (node (lf 15906726115) (lf 806234502782550030) (lf 15906726115) (lf 15906726115))) (node (node (lf 96217938927759) (lf 3342701) (lf 8191201123528620867598) (lf 96217938927759)) (node (lf 130304007577741) (lf 136348770959432) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794187) (lf 9298275998224501112872) (lf 1794187) (lf 1794187)) (node (lf 2056419) (lf 1062939679261089828) (lf 2056419) (lf 2056419))) (node (node (lf 14429642887) (lf 864774700667502616) (lf 1062946279418331162) (lf 14429642887)) (node (lf 103915996881045) (lf 83572547977240) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950489) (lf 9298023806540972556346) (lf 16711950489) (lf 16711950489)) (node (lf 70926889492541) (lf 1062971565836959838) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 2080563215) (lf 1135014319085289502) (lf 8191237177614407335996) (lf 2080563215)) (node (lf 68723839311931) (lf 1144050654458658936) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772459235) (lf 666607515064238088) (lf 15772459235) (lf 15772459235)) (node (lf 3195149) (lf 738665114269679624) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 7305793435686459179020) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 1116999922052169780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 680003) (lf 9150449837458353291292) (lf 680003) (lf 680003)) (node (lf 139104127639781) (lf 1112518859862933518) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1204243) (lf 3539315) (lf 8781713106670514438158) (lf 1204243)) (node (lf 11142328850567594819598) (lf 1135023663659057236) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1835212) (lf 963864884029227052) (lf 1835212) (lf 1835212)) (node (lf 7852433461) (lf 108863462883379) (lf 7852433461) (lf 7852433461))) (node (node (lf 828746454143238280) (lf 1143997877564981272) (lf 846773497975242788) (lf 828746454143238280)) (node (lf 2023609) (lf 92368640999464) (lf 2023609) (lf 2023609)) (node (lf 14967070875) (lf 1026926275673751616) (lf 14967070875) (lf 14967070875)) (node (lf 115457138711704186634616894) (lf 130850474614894) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 999903581552459926) (lf 1008913530189774888) (lf 891820486949388356) (lf 999903581552459926)) (node (lf 95509714830349899919687708) (lf 8412580072309605793816) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 15369789605) (lf 891787497708085256) (lf 15369789605) (lf 15369789605)) (node (lf 3195157) (lf 8707745983091911983112) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 8190993956846249820172) (lf 1106053)) (node (lf 303139) (lf 94567329038380) (lf 303139) (lf 303139)) (node (lf 139100905971885) (lf 9298275989428408090648) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504007367) (lf 1112470481216372748) (lf 15504007367) (lf 15504007367))) (node (node (lf 92919001391241) (lf 3473751) (lf 7305577264003856629774) (lf 92919001391241)) (node (lf 12416589993) (lf 105562444988480) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821735768226848834) (lf 810734799177547806) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 110620845065368920025317422) (lf 1062930883168067604) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 83418980840616371656237074) (lf 86871083409438) (lf 96766956404756) (lf 83418980840616371656237074)) (node (lf 106114751766697) (lf 1035953267949748324) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295916741) (lf 95665028399150) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 1062952873400696883) (lf 2039929) (lf 2039929))) (node (node (lf 237595) (lf 954870333855924252) (lf 891802894763343908) (lf 237595)) (node (lf 8120639513) (lf 105562780860480) (lf 8120639513) (lf 8120639513)) (node (lf 69825364418639) (lf 138546787516488) (lf 69825364418639) (lf 69825364418639)) (node (lf 70926889590897) (lf 8707502788712033533960) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1089541) (lf 3440943) (lf 6936669403027247153164) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 1008913530592428078) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228243487) (lf 8264916049926136627228) (lf 4228243487) (lf 4228243487)) (node (lf 16644882600) (lf 1112518859728715788) (lf 16644882600) (lf 16644882600))) (node (node (lf 6346382602072256233604) (lf 3375461) (lf 8707601871202370748430) (lf 6346382602072256233604)) (node (lf 4094009357) (lf 1135012668542779456) (lf 4094009357) (lf 4094009357)) (node (lf 876623) (lf 8265006128515753967656) (lf 876623) (lf 876623)) (node (lf 958515) (lf 1062934182441615386) (lf 958515) (lf 958515))) (node (node (lf 2080579607) (lf 136352529252472) (lf 8781650059574266019860) (lf 2080579607)) (node (lf 1466531) (lf 138547794247792) (lf 1466531) (lf 1466531)) (node (lf 14967038103) (lf 9150449850652492824628) (lf 14967038103) (lf 14967038103)) (node (lf 16980599003) (lf 1071964471440556100) (lf 16980599003) (lf 16980599003))) (node (node (lf 86322065875085) (lf 756691608145297438) (lf 107763951730756) (lf 86322065875085)) (node (lf 4228341787) (lf 117657408766038) (lf 4228341787) (lf 4228341787)) (node (lf 1144036915530088606) (lf 9372081019704308629600) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3318163) (lf 7305604282303086018568) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 882802293383659532) (lf 11074117765)) (node (lf 8412526040113757855876) (lf 107214463893556) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11806492703664705601592) (lf 8412526031313100505116) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1126030764565946594) (lf 846754799298174990) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 783713206178758790) (lf 3285391) (lf 7305793436785970806798) (lf 783713206178758790)) (node (lf 130304812884109) (lf 139651063988296) (lf 130304812884109) (lf 130304812884109)) (node (lf 1941709) (lf 783720897994670124) (lf 1941709) (lf 1941709)) (node (lf 1728691) (lf 1071955128611618852) (lf 1728691) (lf 1728691))) (node (node (lf 1677910025) (lf 954846693215076376) (lf 8191201130125690634266) (lf 1677910025)) (node (lf 9002857885867424759972) (lf 711654512695427100) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136353804877976) (lf 9298185936127558189114) (lf 136353804877976) (lf 136353804877976)) (node (lf 139105067180221) (lf 1112519964743286878) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6375858207) (lf 878297596123529256) (lf 8707755018878469062716) (lf 6375858207)) (node (lf 33539064438813) (lf 7084252369413516525592) (lf 33539064438813) (lf 33539064438813)) (node (lf 8634112179769926238370) (lf 693629112828510216) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326221) (lf 999895883427069960) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134610055) (lf 3342663) (lf 882782501369053196) (lf 10134610055)) (node (lf 1333096278779019300) (lf 1144021519816441908) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1728707) (lf 1116978477548503068) (lf 1728707) (lf 1728707)) (node (lf 1135037413930598604) (lf 78073915924494) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1812127763) (lf 3424633) (lf 6936669407425293664276) (lf 1812127763)) (node (lf 131404458762415) (lf 1026938372113596502) (lf 131404458762415) (lf 131404458762415)) (node (lf 1835152) (lf 1135001672419442732) (lf 1835152) (lf 1835152)) (node (lf 16712114357) (lf 122057804611678) (lf 16712114357) (lf 16712114357))) (node (node (lf 10404224882845128286226) (lf 878288799225069596) (lf 1062946280089419812) (lf 10404224882845128286226)) (node (lf 1564839) (lf 1116985076229275688) (lf 1564839) (lf 1564839)) (node (lf 6510305365) (lf 1135012667536048192) (lf 6510305365) (lf 6510305365)) (node (lf 140203773386943) (lf 6051162634893771505672) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2080612377) (lf 1116985075893731368) (lf 8781713136357328388164) (lf 2080612377)) (node (lf 106115557187765) (lf 9371810764144247308312) (lf 106115557187765) (lf 106115557187765)) (node (lf 16443613413) (lf 999897532694511624) (lf 16443613413) (lf 16443613413)) (node (lf 3326229) (lf 8707754990291166740488) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3375401) (lf 5682263784414951669772) (lf 1597573)) (node (lf 15235063971) (lf 1135001673426501676) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401697964) (lf 7084261378811794538524) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15503777959) (lf 96766418903052) (lf 15503777959) (lf 15503777959))) (node (node (lf 756688309946753158) (lf 3195229) (lf 666610818766503950) (lf 756688309946753158)) (node (lf 3959808045) (lf 963875882702389312) (lf 3959808045) (lf 3959808045)) (node (lf 98531217821735768159698950) (lf 1008893184392626206) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411994799) (lf 1071938082557026324) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117110136316053) (lf 95667176431662) (lf 8781496937186935144468) (lf 117110136316053)) (node (lf 864788446912544936) (lf 1117018065000661092) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16443416725) (lf 9150593962542034059310) (lf 16443416725) (lf 16443416725)) (node (lf 1693423836756623416) (lf 1071960072789655603) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1946378253) (lf 1026906486276390940) (lf 8781713118765142343716) (lf 1946378253)) (node (lf 16711622837) (lf 117657408553032) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664186910) (lf 1144052852273938504) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 70926889525313) (lf 6051198663690790535176) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 4630585349) (lf 3473717) (lf 8707556834106585333772) (lf 4630585349)) (node (lf 125906229436579) (lf 95666840666158) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575583) (lf 9297933718055750565916) (lf 12953575583) (lf 12953575583)) (node (lf 8255283307) (lf 98415686975500) (lf 8255283307) (lf 8255283307))) (node (node (lf 7527046286980775231620) (lf 3408231) (lf 882802293517877262) (lf 7527046286980775231620)) (node (lf 59927477723173) (lf 116557561364552) (lf 59927477723173) (lf 59927477723173)) (node (lf 1486246157188972610) (lf 1134999473396187176) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 2023669) (lf 96768029515812) (lf 2023669) (lf 2023669))) (node (node (lf 84023517438318590189256710) (lf 139651064135806) (lf 792723704705744922) (lf 84023517438318590189256710)) (node (lf 93089501971846011145191444) (lf 1135043454868357240) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16711868629) (lf 1144013269854912564) (lf 16711868629) (lf 16711868629)) (node (lf 17114816699) (lf 999907980940656710) (lf 17114816699) (lf 17114816699))) (node (node (lf 86321998758028) (lf 878304192522305566) (lf 108863463358534) (lf 86321998758028)) (node (lf 855787295844221082) (lf 1035953268285292644) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8657838175) (lf 1144052852273938544) (lf 8657838175) (lf 8657838175)) (node (lf 3514795) (lf 693629117995892744) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 1071953477733564428) (lf 13221798021)) (node (lf 6912598055) (lf 1008905281906409524) (lf 6912598055) (lf 6912598055)) (node (lf 869299194305118384) (lf 7084387479601361141788) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 68727060930661) (lf 1112496869630050318) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 97316511015049) (lf 3457393) (lf 882783600880680974) (lf 97316511015049)) (node (lf 1062952877763625100) (lf 1026937272601968724) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906480269) (lf 7084360466799689891884) (lf 15906480269) (lf 15906480269)) (node (lf 8121131109) (lf 90168544387108) (lf 8121131109) (lf 8121131109))) (node (node (lf 10330428896601853558792) (lf 1026904287253135384) (lf 882790197950447642) (lf 10330428896601853558792)) (node (lf 466995) (lf 1008892088102420508) (lf 466995) (lf 466995)) (node (lf 778331) (lf 1135012667535720512) (lf 778331) (lf 778331)) (node (lf 139105000128700) (lf 135804585246814) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 122606218076311) (lf 864783496760524840) (lf 8781650081564498575420) (lf 122606218076311)) (node (lf 35738221977629) (lf 7822176175558769311768) (lf 35738221977629) (lf 35738221977629)) (node (lf 55531981545509) (lf 1112479277041090568) (lf 55531981545509) (lf 55531981545509)) (node (lf 3260687) (lf 7231970428395444469768) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13356032135) (lf 3539273) (lf 891789700623810572) (lf 13356032135)) (node (lf 1333096278779002888) (lf 954870335869190202) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 11953940565910847266882) (lf 9298167905236374257692) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 9298226494919463764140) (lf 806234503185203220) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10403094675) (lf 3187075) (lf 693635715065659412) (lf 10403094675)) (node (lf 855780697969049742) (lf 1135024763170685014) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5704933395) (lf 9298167914032467279916) (lf 5704933395) (lf 5704933395)) (node (lf 16443547861) (lf 130853695766579) (lf 16443547861) (lf 16443547861))) (node (node (lf 102815008792731) (lf 878296495806578716) (lf 7305757420083579682852) (lf 102815008792731)) (node (lf 2023591) (lf 94567664255020) (lf 2023591) (lf 2023591)) (node (lf 8389402709) (lf 9372081002112122585152) (lf 8389402709) (lf 8389402709)) (node (lf 1148553160883421374) (lf 7305541231908302716936) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6509813785) (lf 1144006673658003496) (lf 8781650087062056714310) (lf 6509813785)) (node (lf 103916399665325) (lf 9298113859841822457880) (lf 103916399665325) (lf 103916399665325)) (node (lf 16443547813) (lf 1112518859460280328) (lf 16443547813) (lf 16443547813)) (node (lf 3473689) (lf 8781650052977196253192) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 155655) (lf 3293467) (lf 5460875833932270125068) (lf 155655)) (node (lf 1297071879068287000) (lf 878307491996762156) (lf 8781713150650979549278) (lf 1297071879068287000)) (node (lf 106115557138605) (lf 1008889886931681304) (lf 106115557138605) (lf 106115557138605)) (node (lf 134705543946405) (lf 98415418540040) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 40134926082057) (lf 3293515) (lf 1062926486464200716) (lf 40134926082057)) (node (lf 11342766217) (lf 107214866874426) (lf 11342766217) (lf 11342766217)) (node (lf 954875284410613892) (lf 1144000075715706908) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826572574767) (lf 135801498402836) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46731190509587) (lf 3383707) (lf 8781388850795878055956) (lf 46731190509587)) (node (lf 1071961176664227982) (lf 123154631360608) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 1144008871808729132) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1040503) (lf 12013928576) (lf 1040503) (lf 1040503))) (node (node (lf 8043618172539944263818) (lf 878300893853155356) (lf 8191237164420267802660) (lf 8043618172539944263818)) (node (lf 3825639465) (lf 1144008873016803372) (lf 3825639465) (lf 3825639465)) (node (lf 1567305452923551772) (lf 1117015860944044104) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 70927023841345) (lf 5460875831733246869512) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1204363) (lf 3162411) (lf 7305577262904345001996) (lf 1204363)) (node (lf 29140078370853) (lf 878304193596047406) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 756690504137375772) (lf 1564735) (lf 1564735)) (node (lf 15504023721) (lf 882803942651101196) (lf 15504023721) (lf 15504023721))) (node (node (lf 1155085) (lf 3162463) (lf 8707556835206096961550) (lf 1155085)) (node (lf 1342130966160048162) (lf 1026927930309902400) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1035945575395639430) (lf 1134993975838375966) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139654017663150) (lf 96767358427162) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 7822122132367603810436) (lf 116561319952468) (lf 8781532965983954173972) (lf 7822122132367603810436)) (node (lf 1466419) (lf 126456924340326) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 1135002771931398190) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8523849851) (lf 891820486345408580) (lf 8523849851) (lf 8523849851))) (node (node (lf 4093878285) (lf 1116978478823964700) (lf 1062952877964492860) (lf 4093878285)) (node (lf 16711622825) (lf 138548129792072) (lf 16711622825) (lf 16711622825)) (node (lf 123710025162911) (lf 1026943867859796064) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926084087873) (lf 8191020976244990836744) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 4630683653) (lf 3473719) (lf 7231862344203410636812) (lf 4630683653)) (node (lf 125905692565637) (lf 1135014320159031342) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819226783) (lf 8264925057125391384604) (lf 12819226783) (lf 12819226783)) (node (lf 876643) (lf 693632411363393550) (lf 876643) (lf 876643))) (node (node (lf 1216014783430647814) (lf 3244397) (lf 96766553751566) (lf 1216014783430647814)) (node (lf 130304007577765) (lf 126456924258376) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794243) (lf 9371954888128416448552) (lf 1794243) (lf 1794243)) (node (lf 2056439) (lf 1112496871106445348) (lf 2056439) (lf 2056439))) (node (node (lf 14429642899) (lf 878294296514854936) (lf 882802294323183642) (lf 14429642899)) (node (lf 103916265447573) (lf 1144052856904466556) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711950549) (lf 8265006138411358617658) (lf 16711950549) (lf 16711950549)) (node (lf 8658067579) (lf 108860242059334) (lf 8658067579) (lf 8658067579))) (node (node (lf 1302559) (lf 86870747643934) (lf 129754184286316) (lf 1302559)) (node (lf 35738222026805) (lf 138548129792112) (lf 35738222026805) (lf 35738222026805)) (node (lf 7181492323) (lf 1112466082901360648) (lf 7181492323) (lf 7181492323)) (node (lf 3260681) (lf 8191093033839028895752) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617368583) (lf 3260741) (lf 8707709956493916209164) (lf 2617368583)) (node (lf 11745419399) (lf 98965375549492) (lf 11745419399) (lf 11745419399)) (node (lf 1597507) (lf 8265006121918684200988) (lf 1597507) (lf 1597507)) (node (lf 13429734148749317144620) (lf 1062927584633184270) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11879456909) (lf 3424627) (lf 8707863079980758712334) (lf 11879456909)) (node (lf 7449600047) (lf 116561319690324) (lf 7449600047) (lf 7449600047)) (node (lf 6375989263) (lf 9150449846254446313516) (lf 6375989263) (lf 6375989263)) (node (lf 8389566517) (lf 107764153450564) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268876937) (lf 1116999920173121560) (lf 8781650062872800903194) (lf 10268876937)) (node (lf 1564857) (lf 1144000076923781148) (lf 1564857) (lf 1564857)) (node (lf 6376087579) (lf 9150593972437638709312) (lf 6376087579) (lf 6376087579)) (node (lf 70927023726687) (lf 135805524770924) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 122608365592719) (lf 954870334661230632) (lf 8191246189211708604484) (lf 122608365592719)) (node (lf 68723570810925) (lf 7822194189957278826520) (lf 68723570810925) (lf 68723570810925)) (node (lf 13134604257418382426148) (lf 846775145363636232) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3490067) (lf 846751505326768136) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 548883) (lf 3277089) (lf 6936615359831718608908) (lf 548883)) (node (lf 1297089473536049176) (lf 1008900883859898412) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 139101174472877) (lf 1116976278525575192) (lf 139101174472877) (lf 139101174472877)) (node (lf 13208400242012121219110) (lf 639588120886624268) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9740205152083657170950) (lf 3490133) (lf 792714907807285262) (lf 9740205152083657170950)) (node (lf 101716168319113) (lf 1135014320964337722) (lf 101716168319113) (lf 101716168319113)) (node (lf 47834058006599) (lf 7084306415907579953182) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826438291503) (lf 891794094777851924) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801187861) (lf 83572548526104) (lf 999895884232376340) (lf 46732801187861)) (node (lf 106114751783081) (lf 1135030264486920288) (lf 106114751783081) (lf 106114751783081)) (node (lf 5704818709) (lf 8486367060699206123566) (lf 5704818709) (lf 5704818709)) (node (lf 2089207) (lf 1112496872717058108) (lf 2089207) (lf 2089207))) (node (node (lf 1946378261) (lf 85771235688476) (lf 8191246171619522560036) (lf 1946378261)) (node (lf 4362543129) (lf 1116991673299042356) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 1144039658134208584) (lf 1826911) (lf 1826911)) (node (lf 70927023743073) (lf 6936615357632695353352) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1597587) (lf 3309867) (lf 666609719254876172) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 107214061240366) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341807) (lf 6862963500321660567580) (lf 4228341807) (lf 4228341807)) (node (lf 136354878750888) (lf 999897532962947084) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 1206988891270258692) (lf 3342687) (lf 7231862345302922264590) (lf 1206988891270258692)) (node (lf 4094009381) (lf 107215269527616) (lf 4094009381) (lf 4094009381)) (node (lf 180324806475784) (lf 9297969753449839362088) (lf 180324806475784) (lf 180324806475784)) (node (lf 202318730371182) (lf 891811142845382682) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 7822230220957885309060) (lf 126456924602470) (lf 8781541973183208931348) (lf 7822230220957885309060)) (node (lf 417811) (lf 1144040762276560998) (lf 417811) (lf 417811)) (node (lf 14967038163) (lf 864790089333997620) (lf 14967038163) (lf 14967038163)) (node (lf 8523833403) (lf 1062957276212330564) (lf 8523833403) (lf 8523833403))) (node (node (lf 1946329101) (lf 1135014318951071772) (lf 999906881227702340) (lf 1946329101)) (node (lf 4228358203) (lf 1135023663994601556) (lf 4228358203) (lf 4228358203)) (node (lf 1144037465621479638) (lf 1144037459111051360) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3219847) (lf 792718205939564552) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3178813) (lf 8781388846397831544844) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 864790093830291508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575929) (lf 6862999529118679597084) (lf 4362575929) (lf 4362575929)) (node (lf 16846266603) (lf 738668412200583182) (lf 16846266603) (lf 16846266603))) (node (node (lf 711647915559436422) (lf 3162479) (lf 8707709957593427836942) (lf 711647915559436422)) (node (lf 103915460010125) (lf 136352529055816) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925259) (lf 9372062974519473537064) (lf 1925259) (lf 1925259)) (node (lf 2056403) (lf 1062947929356861476) (lf 2056403) (lf 2056403))) (node (node (lf 7895918115861830975622) (lf 878307490654584856) (lf 1071953478673088538) (lf 7895918115861830975622)) (node (lf 134702859460773) (lf 83572548304920) (lf 134702859460773) (lf 134702859460773)) (node (lf 136354475983060) (lf 9371810782835944980538) (lf 136354475983060) (lf 136354475983060)) (node (lf 8658067517) (lf 1112518865231642718) (lf 8658067517) (lf 8658067517))) (node (node (lf 6375596055) (lf 1144001176099864606) (lf 8707746011679214305340) (lf 6375596055)) (node (lf 33539064504365) (lf 1144052853481914492) (lf 33539064504365) (lf 33539064504365)) (node (lf 15369789603) (lf 806225706286743560) (lf 15369789603) (lf 15369789603)) (node (lf 3244301) (lf 846773496096194568) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 8191237151226128269324) (lf 10134560903)) (node (lf 1384489) (lf 1135006071473012788) (lf 1384489) (lf 1384489)) (node (lf 811075) (lf 9298023790048298139676) (lf 811075) (lf 811075)) (node (lf 139104127639725) (lf 1071934784022142990) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1543675923) (lf 3252619) (lf 1062927585975828494) (lf 1543675923)) (node (lf 97318524477583) (lf 1135023667417153620) (lf 97318524477583) (lf 97318524477583)) (node (lf 15034056848) (lf 1008900880974020652) (lf 15034056848) (lf 15034056848)) (node (lf 16980582645) (lf 108863665078342) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269787) (lf 1144021517937393688) (lf 882802294994272292) (lf 1269787)) (node (lf 1564851) (lf 954855489643642920) (lf 1564851) (lf 1564851)) (node (lf 14698569883) (lf 9150611986836148224064) (lf 14698569883) (lf 14698569883)) (node (lf 140204578824415) (lf 5239505895649074839560) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 999903581552459918) (lf 1026927928699289640) (lf 8707863109667572662340) (lf 999903581552459918)) (node (lf 95509714830349899919622172) (lf 864774698855563288) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 130307497681093) (lf 891811141637423112) (lf 130307497681093) (lf 130307497681093)) (node (lf 3227925) (lf 8781532959386884407304) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 8707502790911056789516) (lf 1138821)) (node (lf 319523) (lf 107213927350316) (lf 319523) (lf 319523)) (node (lf 139100905971869) (lf 9372062965723380514840) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504007335) (lf 806229005090111500) (lf 15504007335) (lf 15504007335))) (node (node (lf 684626317392527492) (lf 3490135) (lf 8191020979543525720078) (lf 684626317392527492)) (node (lf 11879653513) (lf 107215269199936) (lf 11879653513) (lf 11879653513)) (node (lf 98530627489893313900199942) (lf 864777994706092062) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110621361578709332567638062) (lf 1062947928283119636) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 83418980840616371454885892) (lf 92368641548328) (lf 7231970434992514236436) (lf 83418980840616371454885892)) (node (lf 97318390276241) (lf 125353654616164) (lf 97318390276241) (lf 97318390276241)) (node (lf 14295916693) (lf 1135002771931070510) (lf 14295916693) (lf 14295916693)) (node (lf 1693423836756623476) (lf 1062952878165819452) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 15944730714125) (lf 963856091493089308) (lf 8707863092075386617892) (lf 15944730714125)) (node (lf 12953526453) (lf 1116998270368809024) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 139646433361992) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889590881) (lf 8781289765007005958152) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 872488965) (lf 3375413) (lf 7231817308207136849932) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 1026927929101942830) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 8412490002516081475612) (lf 8523341871) (lf 8523341871)) (node (lf 16644866216) (lf 1071933684510515212) (lf 16644866216) (lf 16644866216))) (node (node (lf 7526974222789667537028) (lf 3391845) (lf 8781388847497343172622) (lf 7526974222789667537028)) (node (lf 7315365933) (lf 1135014321366990912) (lf 7315365933) (lf 7315365933)) (node (lf 745539) (lf 864783494948585512) (lf 745539) (lf 745539)) (node (lf 811091) (lf 1071955127940530202) (lf 811091) (lf 811091))) (node (node (lf 5838675991) (lf 138548129915004) (lf 999880489727410196) (lf 5838675991)) (node (lf 1466515) (lf 138551552344176) (lf 1466515) (lf 1466515)) (node (lf 14430036119) (lf 9298023803242437673012) (lf 14430036119) (lf 14430036119)) (node (lf 16980598971) (lf 1112519962998456388) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186389) (lf 774706006654812190) (lf 999907980739330118) (lf 103914386186389)) (node (lf 94905178124558541550665754) (lf 1026943870007279712) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 1117018059967430756) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 8191047997842755108872) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 891809492638416908) (lf 13221601413)) (node (lf 1368103) (lf 954862086377865268) (lf 1368103) (lf 1368103)) (node (lf 106115691421873) (lf 810733702350274588) (lf 106115691421873) (lf 106115691421873)) (node (lf 1941613) (lf 846775145766289422) (lf 1941613) (lf 1941613))) (node (node (lf 79724190736521) (lf 3309935) (lf 8191237152325639897102) (lf 79724190736521)) (node (lf 846773498580074636) (lf 963886877818667092) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679501) (lf 8264925065921484406828) (lf 1679501) (lf 1679501)) (node (lf 9224480056518695862450) (lf 1071946879254511652) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1677893641) (lf 963853892469833752) (lf 8191237158922709663770) (lf 1677893641)) (node (lf 9002857885867424759956) (lf 864776900026302492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136354475983000) (lf 1116994970223247418) (lf 136354475983000) (lf 136354475983000)) (node (lf 139104664527037) (lf 122054381387827) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 17044242358287) (lf 810740301231980584) (lf 8781541995173441486908) (lf 17044242358287)) (node (lf 68723570860077) (lf 7822122132363240767512) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 806229004821676040) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 1062946278210371592) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208351879) (lf 3375433) (lf 8191246158425383026700) (lf 11208351879)) (node (lf 1333088032240467976) (lf 864793392365174842) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1859779) (lf 1134992876326420508) (lf 1859779) (lf 1859779)) (node (lf 1135037413930598572) (lf 98415821193230) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5570256915) (lf 3449251) (lf 7231817312605183361044) (lf 5570256915)) (node (lf 131403519221903) (lf 117657073221718) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 1144008871808401452) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 135804585640030) (lf 16980549861) (lf 16980549861))) (node (node (lf 10404368998033204142098) (lf 756690508633669660) (lf 1071953479344177188) (lf 10404368998033204142098)) (node (lf 1564823) (lf 1134999474738790440) (lf 1564823) (lf 1564823)) (node (lf 8389402715) (lf 1144019866925006912) (lf 8389402715) (lf 8389402715)) (node (lf 1148555360443678942) (lf 792710509358055432) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 4362330141) (lf 1116999921246863400) (lf 1062957272789778500) (lf 4362330141)) (node (lf 106115557187757) (lf 83570400493592) (lf 106115557187757) (lf 106115557187757)) (node (lf 15906676933) (lf 1112511162878771208) (lf 15906676933) (lf 15906676933)) (node (lf 3227927) (lf 8781541966586139164680) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1138823) (lf 3408169) (lf 6051198665889813790732) (lf 1138823)) (node (lf 1017911383462019235) (lf 1135014320024813612) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298023808194401697948) (lf 711654507863588892) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 131407143526599) (lf 98418102992908) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 756688309946753156) (lf 3244381) (lf 792718206342217742) (lf 756688309946753156)) (node (lf 3959791651) (lf 963877535526600768) (lf 3959791651) (lf 3959791651)) (node (lf 127008023044231) (lf 86868935376926) (lf 127008023044231) (lf 127008023044231)) (node (lf 140203773485231) (lf 1071955127537877012) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525670533) (lf 102264246198330) (lf 846758102396534804) (lf 117108525670533)) (node (lf 797232803100295312) (lf 1135032463510175844) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1098995421161226388) (lf 9298167915131978907694) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2040053) (lf 103362683437107) (lf 2040053) (lf 2040053))) (node (node (lf 4093878299) (lf 1026927927893983260) (lf 1071946879858491428) (lf 4093878299)) (node (lf 12953526441) (lf 123154966773832) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664121374) (lf 1008922872280514644) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889394241) (lf 792714907404632072) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1409392645) (lf 3506485) (lf 8781343810401557757964) (lf 1409392645)) (node (lf 99517413531813) (lf 107214061568046) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114341567) (lf 9371720694350722990108) (lf 17114341567) (lf 17114341567)) (node (lf 893035) (lf 135799082319884) (lf 893035) (lf 893035))) (node (node (lf 1171471) (lf 3457383) (lf 891809492772634638) (lf 1171471)) (node (lf 59926403915789) (lf 116561319460936) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679555) (lf 1144006672785145896) (lf 1679555) (lf 1679555)) (node (lf 2056437) (lf 98418103189540) (lf 2056437) (lf 2056437))) (node (node (lf 10268893331) (lf 702645114081869848) (lf 6936714446720102334490) (lf 10268893331)) (node (lf 93091568025198314593337380) (lf 1135043458626453624) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150809) (lf 9150548929844295155764) (lf 14430150809) (lf 14430150809)) (node (lf 16846250171) (lf 1062958375723958342) (lf 16846250171) (lf 16846250171))) (node (node (lf 103364630364308) (lf 864777999202385950) (lf 1062971569662165086) (lf 103364630364308)) (node (lf 1126004373065261234) (lf 125353990160484) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1056865) (lf 9372081032898448162936) (lf 1056865) (lf 1056865)) (node (lf 3383707) (lf 792723703497785352) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3547567) (lf 96766419533836) (lf 1105927)) (node (lf 11745435815) (lf 1008913530995081268) (lf 11745435815) (lf 11745435815)) (node (lf 106115624304824) (lf 8412553052910864777244) (lf 106115624304824) (lf 106115624304824)) (node (lf 62129722662957) (lf 891811142040076302) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9731956873) (lf 3482023) (lf 8191246159524894654478) (lf 9731956873)) (node (lf 8707709976289488437388) (lf 1026937276360065108) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 9297969755648862617644) (lf 6375989319) (lf 6375989319)) (node (lf 8121131093) (lf 103365904662579) (lf 8121131093) (lf 8121131093))) (node (node (lf 84122774184073) (lf 1035911486507892760) (lf 8191246166121964421146) (lf 84122774184073)) (node (lf 466983) (lf 1026906486611935260) (lf 466983) (lf 466983)) (node (lf 745555) (lf 1144019866924679232) (lf 745555) (lf 745555)) (node (lf 139105000063164) (lf 1071986461069115443) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 105014032031887) (lf 878307491728326696) (lf 999902479959965756) (lf 105014032031887)) (node (lf 68723839311925) (lf 7895963151853741735960) (lf 68723839311925) (lf 68723839311925)) (node (lf 64328745918533) (lf 96766150467592) (lf 64328745918533) (lf 64328745918533)) (node (lf 3293455) (lf 7305757404690416893960) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7305658333200028598407) (lf 3162443) (lf 8707863078881247084556) (lf 7305658333200028598407)) (node (lf 97318121824421) (lf 963872584167505978) (lf 97318121824421) (lf 97318121824421)) (node (lf 11953868501719538221060) (lf 9371954881531346681884) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1135037413527748780) (lf 738671710735466516) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14161191059) (lf 3219847) (lf 792723704303091732) (lf 14161191059)) (node (lf 1071961176731410598) (lf 1135024766928781398) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5839151123) (lf 9371954890327439704108) (lf 5839151123) (lf 5839151123)) (node (lf 16443547829) (lf 130853897633902) (lf 16443547829) (lf 16443547829))) (node (node (lf 120407194837147) (lf 783712106397941788) (lf 8191201135623248773156) (lf 120407194837147)) (node (lf 2023575) (lf 1026915282704957484) (lf 2023575) (lf 2023575)) (node (lf 6510256157) (lf 116555749425224) (lf 6510256157) (lf 6510256157)) (node (lf 9408965512754617893054) (lf 8190984947447971807240) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6510092319) (lf 1144021519011135528) (lf 999907977518104646) (lf 6510092319)) (node (lf 103916399665309) (lf 9371900836136794882072) (lf 103916399665309) (lf 103916399665309)) (node (lf 15369543845) (lf 1071931485487259656) (lf 15369543845) (lf 15369543845)) (node (lf 3490073) (lf 999873892657643528) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p41524 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c63d584c509e213b42e084b10c6a18dc3888949145a2ac43ce8b3d0e621bdc3bb87590ef61a84339844514824a4c50c4a2d8c6a1c4405180a1003e005c21f928d0efa1cf43508a89148228c404d8a2d01d528c61d08463145b0c6414e8a1892931eac25886350c6e172c38884c509da13c426784cd0056009c00f801716821e443c18ab1167a25242a485430742121c28384a3145a118c1ba843b0d4e188a516c6f70b961c442678029002e0c4c18c86a70c460dc41ba86d708be1d542058955849618224a4cb41159a18dc26780a30142007c00b809b12ca03ac0438313063229043538a190d0e3e0c15c82b1200217e47e544b1898a13b42e084f1014a028c0508027003e005c38687230e3e15342a38541013603ac2588313145a25244aa812b024e0cc40e0841712fe28c43ce8783157128c655a8791168925fe05280a3004e007c224877d03de0bc40a7838092ab029405081bd12fe25524a4c94d0f3a1e444b4894912d928b654c879d0f222bb44a48af092ff4ab40438201152925564c5879d0f2226ac4d889498e6211243bd44b18142028c00b801f013603ac052893f037a25542588a2d129228c44bf80872559255638680a5014600a4013801f002e0e1c1c6839112962534198835906ae0c6422b824f03de18940a7826d070124fe05280a1004e005c09581270382104c204831c8963007c01584a3002e131424380a5014206f42588951157a263c3fec10b0f7706540d4901c8963096405280a10962264c4aa8ad7010e04dc13d88210f761ff40ae818f03423dca258c259099e24fc258827b04ea021c110895706b2252c115810f12ba1894352895f0d0a1846248912e8963096405280a1103a207c3df87b911762234258808712ae13e4308895f0c4a2574374847b0a26208e0d78199206d1846385868509221842258c8230f7a21ec25784b108f64ab44ae89570c4a12444af52ad814a02840858f9b03223dc249fc93f132e021c385813709f209ec40e88230f7e1ef4448887b0a5612c4248847b134218944ce47ab898a029405087ab09da2b244f88b31147a15342a3854104b225845728af70722021c09b827b10421eec3fe815d0206042c0de89a2a5571ef43ff52a9967a0f0454441f38b5a07ca953c3330e1e1cf436b52a586620d521acc33106b14a8e3988758a5431d2c8d84af595ea11ec56b529f803e005c94ec16701354a6e15882b320b54a4e14e8a88a2eb45d415c90428f571eac949529989223fa2949c4c5003e005c59892931052026a949c0a3014203ac49847aba52613144f88b310f562b2404389611053153427647ab8f562b223d7c8bb120e20723d5c9f10d021eac3128b250e12096c4988313155a0e3413d881d0f7e22ec308849115ee15042a28b07040a25823d5c71f0e460bc417a801f002e18c435086190c262ce43d5809b013215341898b070f262ab23d5cb3905c21eac583879325311eae58b84c5002e00ac244870d099e133405180a1004e007c2a685470a822b9457b850708f63fa47bd8de91f22124c24783810dae053c0e380cb0fae1f643d587af118620a494d87450cea1d0c7f683ad057218fc154529b814a3ecc0508f7b166a1cdc54283b11fba1d547f69297857218fc3345293899a1314051802b003e005c56492970e2209a4183843b0892111c4f88b31155a2ce44e386252526122458b8b070a9a151c2a0809b12c22b9457b85b5010e11ec2cb8feaa5332ab41898930a52f028c18089f116622c9412d870d0e1224c41898aad071a4a4c583854d0a8e15044b08ae515ee021c09b849109f209ec295881d252b241c44852938f3e1e4c59a8b3908920c0e398877886030c041ba83028fe3086c136476391aa1fc23afc7630d7e1d7a1e0c3330e6e0f025f6c3330779215e5f78bed0cba2fca232c3632492215a230c46506ce1182948cd6b1b5e1e8c6d9528f9ae636e43c38dbaa51b10fc3bd528b8142014c05b52898a66128a943c0a105a6137402a80b8a50b231c432c8ef10c914b6385852ca43b015c90e483585da0d8c41a88f71089129623984a4a507028402b84db01711a6e388801d002e1a6c268873b0b461dea940c2c5017149fe0a0813f0b621334019527d8146034293dc5a703d948a60509228a4f323f441347b381561f3c3d98865090149de1cb845ea4eb1624939c7d124e32354450526f88d21784240526d88d217840248480a4d7099413186a4905f1bdc36b47b58f6a20ba934c64b09a1499e0248469090208dc932c869103322b440c52638e6a1d72930c64b0cf1497e47f8828a4bb031c916d22d1051496e2b684d0a44f010491380aaa4b31d4433552578046006c92ac2970131494e2bc866aa4a30e9c14d524f8742118a926c5290d76224c925c90311c921b647e886ca493241c420524788760c1a922c28b0131490e0ab8208a483209c47e87caa47f01a4063523d8526026291dc4d509e148e62258731244148de25a82a6a46b1f2c919c8fd0fad48c647e8800a45f200c916c8ff0fb148ae46588ad0fa548a626b80b8a44f08cc912c7cf102f23bc40b522389f214a2910c70f0b521dea90fc71104c20e0290ec4db0911486e38786a1243309a431152178b86179a90ac0b30389484e1c28329045a0f6c19f4285852a0a141c05211870a0f1c22a520f8b86183a38bc7050e2d) (ReplayFast.packedGroup 6 0x1e8c4d146b3814a028c0f581410b5207a44d8843d0f1a262a293c0a5014614ac293813b0b1e07ac4b841f3896206949694131896207cc09886b3168a1e5459c46b3896204c40f7c7890f022cd2098c1f3096204c44b6878912c104c609881f30962277404389c2826312c41ca89451332009c00b86b30ff204c40818125024e057420583970a76117c21e8a5c8263251425883950d661fe405280a315921ffc0ae8131026a1eec0f789708fff251425887f903e61ffc49f843d08be0f1420788bb034a25ec4c147ff8ffe26c43c489a28fff04240fa89b88d6712c41ca87050ffe1ef447d86b30dbe1c6a359c9450d661fe40138017024e264c564913f14ad2b26198840b072e1bec1ab46b38ffe1ef447d84b1072a25140f989990e2a1c1437c86b30f121c6c370863714e60cc4205839706aa17e43af46b3967214ec35947f9814a028495846b38ffe1ef447d87f90f7e22441ca8705014a028c57b871b026e1acc294858f0b2e07ac4e349dd83e612c44fe878913e1270e56987891591070e05280a10216270c0e1898a9387042c08689c2928b07cc4cc84b1128a040c93b89dd0f461e3459c49dd9572253458b89dca4ef02940508027002e049c095841703812c5e1ca8705014a028c29d8a95153a021c09b815d0ff21ffc3df87bd112223ec38d86b30a52163c2cb81eb137d251605280a3128a253453b89bf14ff17040f54945814202940de878d12da08044d848bb928a009c00b8411081649da0f9c4b1133207cc2e088ba94ef029405081bd03ea262a4bdd2c712f522ee398870f251a1dec21384450896112435b8a29117625343d18960945327743d189f0917704d41ca88bb0dee1d643398a290f462a149738a3c945329dc514829d1409270e4c58417149d22ee38289c30f4629dc51488bb1549270e3828a85147a2c5c45dc32b04b21b7496046b7937e1e8c4e3460f8e0a096c38d88f10f7e210444888bb06c6183c35b852914fe10c44e152e1920e23c20f9c1f325c14b9e14e8a14a5c312c496bd2d70f321e5455652d7966a1e8c55a52d583f62a044e5493187261c1496a482191be20820f9c4b103e624c450e8795142924c621f84b125ae2c444984aed95da1e545724b119622028c18992d988c60da417e52d7887e29bc258829d25bd247e14e891e9503029405185a903d529be05283330e7a0f0a0f9c4b11502005c01381f3080e103409284b114de44fc969c9ab0f2a268a537ca6f0f2a299a960c36310821efc478871aa4ef04944eb8977227f04243dd41f389622a040f989f993f21e544f84a8192d21e544b041f3896210fc89f927703e5297609b8135138507ce588825914ba04dc09a8a810f2a2bdc0f989c6a27f028c18582fd06d21172588ca3d0f2a291252ec39325661c1405280a125be0cac217836310821efc41b88f10382297459a8a6713461b6c1e98109068129761c987050f2a29bc370871a926324dc3ca8930933312c44cc8a5d25ca283c57e873116222c1e55087a3160d2c46207875f0eba1bec96b92d295fb2c443c48b0694bb12c43d0878b13e22ce42588a5d25c92a0609b813515fa07cc4e54a5da5ce12c43d08999014a028401480170e62285420792b30ebe4b843ae81c3150a19cc37d89a304a22c5c53383d1045644fa4ccc4b115024b644cc8ab90f4a2c424ccc4b115024b0439892e713d6256455092e914ba1bec3ae84170402266247ac8f711e94ba61ed92c6a5cf4b3c2584a8189622a04972d2e5160e1e5c59a52e58f2a1e8458652df951a1e545424a8189622a041e2840b25be4b8e9638a5d0f42299a96fc4b113d61e844f84a81855a2a043d087970f164b7a89fc0a5014244fc0ce9044a5c3009c00b87310eba1be437d812aa5bf133c2628b39166a1d7c398867925bb1bdc3ae4a81a5662a044f580a5014207044cc83d5160e1e243ca8b11161a4b1c39892b714b94b6e0fe89be86b70cc41ad52d98f161e3455052b3814a0ccc95952d7863224a296ac27b0e3623e641088df11f14b4e0508029002e0b5c3398250a5a30cc41cb8356a59f1e843d28aaca59b20e4965c7b911e61c6a964ca5d258f0e4c38283290dc2089c962c71b067e4b0e4bf88f2a5834b04586879915414b063cb87a515694afe22581e883df10f40f441eb83d60ddc0f747bb814a02843dd52bd84124aee3e692b991fe2032954c6cd0eb143d63ae851d025507ce22581f287d3269c53580a521ea0fa41e892a8a1eb269c53580a50142009c00b8965024a0424811819d21e94ade37d875ca56b10fc23152b388720ef20f9c0a50146052c0f950fb912a22fe46f88be93eb240c3fd48e38f7e238c35d49e5a52a1fe24e9c97f0ff5216642c897f920620e249fc36b06ce029405181e8922f1cf43bd47fd8f7e21041b147ab920e22ea258c7ab096227d43fe891691bb237c46e47fd93a61c8c26280a50146028427685c10a9a151c2a0894525262794075897f127e06f43fe897693a7133c05280a3014227f43c7879113d627742a68547128a4a4c4f2891701d60c4c35389d3127e06f4343897702162a460ca90fa94432924510829d15214ac620881c0a55f1b441c052ad8e621b5a949c01f002e026a520c61b070128c637f8358945b252418e870f08921dec3be86d105e20e024bfc4490e1e1dec368897e92931cc43ac82cb0eb9)) (q (ReplayFast.packedGroup 6 0x9c35184f70f72049c5648611149225b45398af116422cb4342810d0db212a2308c7f9004e005c3dc81271592007c3df84a9094a18b42a088910682298458a8add12ba04343084891804e005c093802b098a122c4ab899715ae2bd408591268f7f1a1c3418a388f73153431644a98ff2009c00b81271592009c00b8127014a294c55e898f12a2043454843418056007c29084a9098a005c24587f9004e18b42a6812715921ee4248868306811ee651c8a6515c2257c343810d0db311ec89344f7861e0c021a0c0a5014241ec8f59161225e11ec0cb899283870d044cc8131099e1314015801f002e070c4df923915721e2455886290a8e15043158a950946121c55486a315322a7455284910d0611ec8f541c38682266409884cf099a1314051802b0052009c00f8017038e070c55886290a8e15043158a950946121c5548a99153a1efc5528491157216d423d859723cd070e1a0899902621e2455c870f0e62070c29d8a9d003e00ac2518a950a92253437c87590eba133c2628027002e29dc28b84f712ca19e420a812489ef189c33985f90bd22aa450286d709221b620e1c7310e1e133c26684c50056009c54c81c3153a141c09d84f70b1e21041c58a4f0df61d743ac84150cf20cc4293c5e90dad13de54c81c3153a13e40158027099a141c36f8705014a028429388910c4e1bec5528a95149e11ec1c5871b11e61ee444685130206043c0de898a83871b7c398870f0e0a150c2d28a95129a1dec3ff8527072a0ddc30c86270e3614e455288f309ee11ec3dc888d0a26040c0e145e5827613e42954341933204c43d183410bc91ef605280a124ee1ef24b2c4cf098a029405081c10eb223c620c867886831cc438784cd014a02840158027003e0d0437b862b0c4e2b3459484a50a4e16943ac8afb0ce617e42f4849114321b6436b85070a2e1ef60f989b48db3028476482b11c55149e398870f099e23c21a0c4cf099a1314051802b0052009c00f87bf0c522b341a092890c321ffa1a0c52715120cac58d873112ca1b0c36c86f90df62ba4535847b078e0d0438785a50ef60ddc29c434195d202940508afb09f20d0441f87bd111e144c0d28103136b06f44d34341870a029405092130682286408789a7083207024b2c731099e13144da854912ca1d743ac8679083208044d349b58e62133c2628027002e1d743ac8679082a106409681f3134d2246398870f0ef61ffc1b788398c261b5a3dfc7310c5a1bbc2a385410a0e20e43ac45e58f221e8c4cc8131099e1314015801f002e2d04314854d0a8e1504315848915a612943518b2d12da2bc45808b210e12170c37484f9092204dc23d852b23d6224435587bf116a17924d0c25f061e0bf24ccc4c509d925de19486e112ed260e29985b092f710f423149778e0a0e2c9624945853624fe1ba8462926f19e43af48f18ef61ffc45dc4490d4920e638786290c56175433c86d706de0dc43bc86a506120bf2359c5f70911075e35286270cf104c62588131259e20e2098c4b110721e2c3d086b303ae04c41d089f1167210fc22f83c5081e102c9718a1490831c1436f92230e364b8444848398d66075c09884b113d620e457e83a1087e117c1e2840f08164b2450748398962075c583483384ea1eee1b1924910391ade539810f15e11ace25881d725c907ce0d287ba83af04c425880a50142075c0f981bc8a4f111453741f3814a028c2e081eb0a861524081811b03e61b7c3708a5683e707cc38286b313ae4b2c19480a50142149a359c1f3003e00ac25187050c1e26e452b8a5314b604ec27c871b11e223cc3df87b911222234911852b0a26165c255849108f629cc5328a610b96486c51282591261183e1948705014a028438d88f30f72149e41c8341078a0702176c705259907ce1c9838b13ad07be194834083af04c42a481d71326150c4cb84b10dbe25dc1c98705131e1c6c47887bf1122149c96941d783e604c42a185490962028c0508027002e075c0f787bb02c205a40b3812d0df60bb42e086b30d6e03ac5148393145a04ec382860f0dbe1c6c47887bf1122488c2cb8ab90f462ce23ffc70f0e621dda35bc4c509e11ace54e87a315ed0bb625885c105d9183e578878d15310bb605280a303d61ada0f7c1f303de1eea12bc0a50142095c814819121f1095e05280a303a6072c84541ef82620e840eb8549002e131401584870a86007c25184cd014a009c0b3812d08164acc22f843f087a16d40f789e113d2276c4fe89b502e2165c8ab915f09563eda0f7c027002e04c42a4812d06620e8437d840b06aa117c21d843d087e0de41ba8461256600ac2a1801f094612c41c984cf0ebe1d7416386cd14421a9c3c4862315ca28f44e38a8515ee2c9436f868f0276165c195860e83af07cc09885490962009c00b87bb025a2bb425881d70b062ad43c68257150207dc4e541d789621eec0eb81ef04af160c5a241d789621b7c098816102d20cc44fc83930e0a1c3c540843f14de0e0422f8257078a101c35985c116224a343be92df085e1c94340871b065623c43df8833108221341768363076e0a740eb89b68d67160c49b41f383e606944bb41f38262150c2a484b10e0a0e4c0f981a51326263c4cb86df0e3623c43df88910a4f13e438285270922268438886b312e204ec911858f0b2e26c4398928d1316) (q (ReplayFast.packedGroup 6 0x2864413445b8742116c0b6492181662482535c4b30e9e299e2df858894cb16fc6b44a61867204aa52ec36905fd296e2df920c94af17fc1284a538ea219a2527c0151459292628086d691cb239435d4a4582f600341554a3d80a606d407e812c9473008c1274a2d8046092a514c76f0dad1fb601284d0812323fc3f6408f81220004047445b86ee116a512c7d1101e0842510c0e509dd287608b87ef91de1fba400c801143323f44304a1584be0bfa1dfc333077d283e051806d01be033a502c80111fa202a408c855102127f632986510dad27e62388051091127d6128834b070122364fa888c93e300bc26849eb82a2049a4f4c737077d278623b86d693bb32c41e38cae93b7209c47e884e93af16e42c449cf873e11724e5c34b0255272693c88c2909b12cc42649c785c20a9a428c8d510a11f5642a87d4901f235440749c591fe22724e1c1ab0b1126fe07e856d030926e601b80aa936f1c4c38785b4936b13044d8c7130e1e16ba4d5c4c3134f186435249a3867209424d0c0370119267609384090255265e0c8895101e220ea402c8d51009264e11082d8931725840554971923e228a4b4c4bf098a259619b8335006525869158668919722b4465866892bb186425247bf80861efa4acc29902ca026a4a8c03f034202a24a6c25b241d252e01f80af2456199a48fc8ad1195247626d80bc922f132c2d8477b8e1e111448b43bd8e1e1dea1aac33307fa0d5c1aa83bd00b208ec07e803292330cc408d839b06ad244696b8ab1167a1e7459848c5842a489a3ebc08b0fae23f43e048898c3609b242cc7d50c7e21543e2c889097913361d1843f08b90f0647787c483e724641e081f3099e11844b28911256a1a9a1e0c0a303e60f041808a4508c225844d5840d07f2287414e8a8c83e70f040f984cd12322ad45868b450f2600aa2cbc8ff118913364ae891d005607cc26685b3129627144df8793139d12c642c81ee83e707cc540899883e712c40f983c10b2e246496a89688b2f00ac1e08596896312c4540891d878224644a889ca9233042c01544b180560f0448c84b10b2f042c55a44b18056028405185970f4a03ac04a84b0923300ac1e0810b1619241e0de89708783241c4cc41f387822a840f98958878324641e0894c9233081496d490792a2241a488c39f074225844c5891d122210341fc891f1231262e0508017003e028c04d80ea920f00ac4ae8907137e271c3c18795139e27244b6c43f0746118a4b2c0a308764b624b0c0a5014206540d49032876f0cac0b883b692bf0cac1db495d814a028c53f495786d60d9c0f4490780561e743c3890715022ce2483c02b0f3a25444e34905920e24124a8c5c112970294051894b22960724860494b814a028c0e581d3213d250e2b381d902ed24561bb8462805700ac4cc484d81e205da359c7bd015500ae05291510ac6028482f819d0146431c0e4891511fe1f640158001000e2132015c0a3218e00ac00f80c50186138c27382e1237a470c35985a5094524562b1819d0f9a200c054800302ed243e3ec886391fe218a448c7cb01512136054883b82ee1fe691887ca8f7f02a423f87bd8faa215443547b98816049238ec19d01511b6623584e300d2126406286b790e223bc3ed46b38146431c26784e90d4e4722308c4e300d202b4307d2350189165e052802b0052005c00f80a30b2e07ac2d6844b03d249fc4948205121d165e48a81ff125113de0b38096895323dc41d43e9920e21321e0c1ff128507ce0fd82051389075e382871c838704ec420410b933204c408581c3155a075c2a38549166225843c68b39247207ec4e341d7814a02840eb81bd03ae042c098899903862ab40818ae5014a02840e09277082e15345338b31070a1bb430741d7821604c44cc81c3155a133c26684c50056009c00b89a303e6049c096854d0a860cc437d8b310a0e1e3459c870f0e621d743ac86d7082a17a433c41c38ff2268c0e181d70ebe0e7c26784c5004e005c22f81f306de04b437d83e883af1fe44d18027002e102c09681f283871fe44d18027002e15242cb802b0a921be43fc84cf098a009c00b875d0ebe1b3c36883e9024a1acc28f410b933204c426784c50146009c00b81c30ff2042c2a386f90a92075c27b875d0ebe1b3c36883e9024a0f0421d89a087d30e7c2548355047e19e21e0c0a507821fe437c84c50056005c564851f07d212243c48673144113de3fc84f7004e005c2cbc40b024a07ca0ebc70f0e6210fc3ae875913420c0c20781d6821704c40e1839f0ff2009c00b810b087e117c231840b063604b40f989108217070c3fc8131004e005c085862b095204b43fc81f309ef269c3c489b089531bdc1cf8331081609041aa410b8262070c1cf89990ff213140158027002e122c085878913622bc459089c308f612a409683310df6102c1aa828d08c112a605280a115921adc1a0d02504af064487b410b8ff2133c26680a3004e005c25481c70b2e1a8c3dc84f7024e2b243de85410b6a095c0858add15e22af41a08ad684af133c35187f9133a263c4d88341132d042e12b810b021e252a2cbc02b098a005c24587f90c522ba458d89a7159a11ec3de8b41038e133405280a10a862bec2da859722ae064483744a9814a028c2548629139210f40f481410f7912a601584c5002e122c3fc84cf0146) (ReplayFast.packedGroup 6 0x72442680c4a6ab03c4089535383a603129a8c52f0a0d4d3e03484e303924d360c8934b818a4d2691a80a8a68f192c92dc0a524b54d16221885ea6870184045532da65a02a29a0c15701154cfe2dc8584a67b1864318533b89ba0b4c02a80bca6731ef458d53378ec61f4299ac61d094d4bf623492fca5e31364978533389ce07640645331824a1c04093532f81564cb63de8480a6571f643e680aaa653193c993c64d0dad4c9609281270e024a92991c6ff06b54c86125824f0c060d5a98fc499263b0b8498dc60b0d494c661588b358c8a085459a5317908e22a298ac47109b21342989c645108d4c46137808c8d6f136435b530f85c24c3632589a6a61714c4984c0ff0a0d4c1e016824ea60b13a44ac46b78c0a29fa097c4990d6e2bda094c12f003204a2981c56f0dad4c06220885ea5ff2a2405452fd835e143c3df52fb856226e497cc7cb246627a297bc50f02254bd691a8af6a5e71f3405748e78fa61f2c3da923311cd4bc62fb89f8a5df143c23f52ed8f524b92975c5f711a54ba61669282a5cf1d1433a52e58f9602ba971c05d0c0a122a293c5f50a4d4b8622487789167179c459887ea46f48dc4a649e989d227a23fbc8bf0fed4b7e92082a6a5b7205c3e780aea5b34ae496bc64f0c9a4b5628a85190dad4b4e2b1817aa59f15742c352cd90d64b2e3ea80a8a59317e433c52c58df21d72960c1510a12044a95cc4d90bee19e2400c80125614ace2f082150cd6272415352b181e206640bb528d870205140a48032a50348cc062527f900a1f74062524b8fb20312916c0cb245a0a9a924c6fd0a3d48fe32d858aa447228458d480190022c6a90ec215054d486630c84a0a42701cc01952118a661282907c7d9018d44fe31f8215199b1edc3e24cb18c7e211a657c4ab08fd2d065a082a6968b226c2c34b4190621f1259ec4db00ae02da2eac21d0ba92ce645688bc966b0ba41534b318a421272596c55d0f892ca62b18178964b06bc01f80ae9643186c3524607897616222f9c5f30c0e1b5a58dc50f09052c5e305849c962348c42b18b1102ed1fa63f48908962b15744214b11801e210a583c0fd03092c0601b80a895fb0a141914afb8c7e210a572c567032d17b603080c48bab17b430985d494d723743fb49e980c2256617480c6929b0184063490380f20352444c889070123fe149809a91fb16cc47bc73d088a0efa477c1d9128623b600380c491d701e406748e9a466031a473c0c700120a9a419c03710651ece02187b2832f00fc0cb48e588d22b9246fc1ab14d5233e02689588bcb1c2c2f248b98e12253245bc0a1250122c6384920e88ff11a423f448388d2120a23ec46908f9120623484808a531c2c29447198e16488a382c7050e311c6e382871a8a571c2c295476d8e0e1db23b5c7070ed51276235849c892b11ac24a449b88d6126a24cc46b09310cf6194833c867f0ca419f434386520d0a24bc46b092d2206214921090bf0ccc4f447e390be1f8a412c85f1049215647b88808fd323dc3f447b790aa1eda418c8551061206e42a881a9013215440447f590aa1fd23f0c8550fc1211e47f8846802723fc009481591fe20523f3c8b10fcd225e4588896911f22c4447487b916221ea459c8df117121e646f8878915b240c47247ad92061eb2453c903116d214e45688528b9323bc2e4413d91de04f23d8c8ef0f6121c64778870908723f442147a991fa1ea2443c8fd119d221647e88a68d7723b435d488391d61aea440c8e70d7521fe47486ba8b9322cc2e444bd910a12f2424c8830979211e44084bc908b221c25e484390fe12f21b1c84906c51fde42383628fd321141b147e590860d8a09ec7f7027903e63f280f88fcf1f9c07c47e38fd203e23d6c7e301f1004e3d680128f6f1edc00947b18f62004a3d4c7a900252bde271923e923b028448e43038e1e0c0a57ac70f2519061e0528186830702940c14189814a06220c5c0a50315128623984a081ab028c06a47778e1e1dda1e1c33307851dfe387877e8ef31c3c3bc4185814a0612283c4750a0d02ee05080ba817b028405e40b5814202d2243c471090d1df6387877c86af0cc41ab48d58e224862311c7110c45129e23984a6894711cc25145d588ee1752242c4710909122e238848a891311c4244421f866a087a069c0a301a5033e05180ce8173028405c40b7814202da29cc7130a71234e238921c91571a5c2cf88d3107723544554197832e03c441d80ae95e30a341274aed85de0e0246bc8ad11ad2ba62f585fb0dad252e31f82b91295088e111811095cb010c15f85e10f652b5e0378ad695c3175c1378add8c1618c256bc071070120ce4d0808b072220ca3d7c7af04e91f2642a87c895a714840a88550959b1f34054409f852e027604e8015013d2af63a885889573018c4d04ab586c61aec925884284ab0a441c0424d84aa006c12640d1814601dc17c80d09563076c1c04aad90160832554c9710cd52a9614c838090970d8c42f884a900723fc4014aa1805a04aa54ec51d0dad227695c889c953318dc31a85cb0c452a56027829304a92a4623884d3090d29ce051856d03c229ca546c1a9032a40d2544c7c30f9b23fc3e64a858b8213b253fc47100ba122253bc74b23a126fe05289be9143228446a886694e7061401080ce94df1cec1de4a19999a33143c58cd0904f)))) (q (q (ReplayFast.packedGroup 6 0x3376225877c87c30f841f283d51a51336e66d83cb185a0f1c61843cb99b60f2c1e88cdc99bf0184940808c99b730bc66d83dd19c132066408ce919be0f1c6714c81990233841e98cdc99030f341ef8cda823b0474640413f828604fc01954c1807a022aa5fc04301551f5e03087d7018d52f603080631cbd52ee72680611bb54cce01e803b1d8923be918923309ce23ba979c7bd015d250e99989430fb2000c97954b980c201a47be532d80864cb20a3c147006532063808358828b05140194c5f80c2030a065c06909c6032a62acc8118aa0f4c62f54b7987230dca5ac65d187924061f48900a967010c359847ea963132ca57c7110e1e1a8aa56c06900c23f4aa55c061011952a63e68b24a45f016409247b388d21eca4a1d333245e250aa53cad70135529623993e5251201e4075460f80c2183aa51c3f107de0e141a154a183c2283aa4fc1c70b6152764768176a93706bc4a89499a4e6161aa4bc0690931525622382fea927135c06d80b6a923135c278548f8292050404b548d808650baa45c0970132097c9d65489a4e216329e2c04b2789521e3b3859e92c32584057548580d2125aa41c057090d4ac62b192b0a90322842c5547f90122292a3ec47f1142161aa3dc03700c2253406289a1011610d409a8259106551e60b29477868e0492a3ac63f055551ce0318496a8e30674a37c043015148fe23480430a1e06bc05487cb0f9e1f44421886524e248fc24153b582ae063c07881130fd648cc91893b4a8db09bc4d0546b8cae0b629e2c4dd2789274e04d8545094519fe1a189d302b909e612d82788cef19dc261867e9263021c49854698b4a2bd2a33c56d030d098e019896504c60e02a32c7330e6a1342a31c4370ed5518600a802304a5517e370871a8e5f1cbc4af545d8812117aa2dc07924f95166393876aa8af01cc2518543012d515626989f8a8a7105c48c54518c9619eaa27c7310779513607380baa897135427649d78aba275aa05c1d90ace502c06247af8f9e1f34432926f0f5e1202a24c041288f0afc0555445800202a2a21d23527b951062839326a87f18e43a2867a922f141c99448b780aa22da2f3c9170b5e112c3bc4219842a085e10c82170bcd1ebe03187c310de022c046849907221eba59cc64b0ce922e659c88b8a87b0e1c115833f04ea229e410883c8887110c58345e784ea229c2f3543b899619e2a1cc2e115ed229e453881ea86f197c240534180724d02a1ac56d286706d45835431806e50be0d480a8a5034a043e0542d833a158c2c3542b897a49c42c254298e1a18ba993c67f0cf21ccc9935427851a0b1c19252ed8562085497654258f621f3aa11c5f724c1508617080d2802703c4009541f8392031240dc81b11991eb63d687e4a83b0ac4462541b80c64bfe01b92fe8c0b1814163848b25ae19e2119c215046550662b18846a82f139c0e980c8904f0124413926ea82b48cc9fa54138042026aa08c56d03e1268e2eb89a2a81f145c36b540d8c961a9aa05c7e10f89502601e84e3095617b44878480937f07844df53ef8dfe4fba9e5c4e92795501e9e9812ca80b1d1433e540382a204aa932d265046520d62178834a627138498954018f9202329ffc1e5019d4ff62e586d6a7f715ac2b485eea7f3014c26d9378a7ef01242f08482a7eb01a427180c4a7e714dc25149eb807a11fc045850913d54e3e471938ea727120c2849392a7e322bc3f09352a7df091495253ed8b36148425153eb8aba4fa657d889aa7cf18fc153534583124d140c253e580e64f529f1c07312b94f8628792ef11424b3a9efc74b0b7e16329eec2e915ed4f6e1bd82fea7b3219c43587630f924f6408953c7808e018c9e353d9800e022a9ebc07927ab11cc94453d38a1211fa9e8c0f127094f3e39e93cd888a1de29e5c1c70bd9110e2218188a793497459a53c789564d043e1886325df011c97753c581c64f0e16680b8a7830ba491653bf83a616ec9af53bd8ae215bc2f7c5ef0c021b5a9ddd27109794ee69679353276f1f8445253b580c22132925c1c90bd9004e23580690392004c92553b384ca174c10f53b1838e2c1a9d7c7d5015d2a961438aa4a75b05ac0b18380a75718fc33553a98ac64e142dd923116894e9e3ea8950a74b13944214aed819e2bb493e53a387360d5a3fac7f511494e8623d8aa685f30be417d8380a73f07940f3838095db111c576539d809e01b406e9244a59f16ec967539b81fa06229ccc4d103121cfc1df53978f861f345805395890e12242f592d4a72703b4006812d067208da9c8c22301114e3e4808752a71b0e049c5c7230c6d08f611e8032a71313942cd538786ce07b29c2c1cb0ace05da111c2230f514bfe0d092ff2681272e0b489caa7071914153538180ea01dc1c04ab183be2ac29bfd32909a11ebe12d87af11714df637a872325494dee02d937aa6ef0184046808b00c2138c06281cd02b64dda9bdc4d926f3146c2435377a6a6138c57b8497018a09640e881fd1096226429487190abe161a9bac25910954dce2b181c902ee281410453718ac6072493f8176a6df059456b536d804609429b5c215046d4da63fe881d04f54d9e4fe925aa6cb05a40b08380a6c718fc15c82ab248202b29b0c47324d14d7e9a9935d84124d6e40787dca6b348cc9a9529d809a4a729abc07d07014d4e2739352909b) (q (ReplayFast.packedGroup 6 0x12ac8ec84a10c3219148f248bf8aba139c234806126a61f64423872d0fb621c41e088632a5600f4a89847f0902022c286850b0b8a0554441887f112e22fc295849904b61a2c45855d589ae574e06d84f0aba3203caa455abab5646aa9e8c18f27a14e3e2c488430cb61714394938ea80b162431c9404ab9f477c9eb91d8a6ab063c9aa55cd81ce136c27855c7ab8e136c8d595cb81ce13c2ae4c0e12355571e8d594f301c256bc8695531a6a654c43ec55c58bfe5432ae1c53b0945570629d84a0ab7f11ac2ae84df108556f635286a90896194c91055bb8bae1212adcd2c50ce94ba607392e8ab6f13642fb8488ab6b13642fb8484ab6751943ae55b189ce4fb29bbd37721a54b8e26c92e2ab5f4ddc8355265a4ca1202ad6c0612a5552162559484aa57074c27385bb0aba54aaad5c4d701ce13ba9bbc06128621f2c3e7923307824d4c8ef937713d24792ad3c5330aa14dde9bb95a723a256a62698a84a6ef50c43e892710f9e21943e5886d246606a401b80611e3e3c84045815126ee17048ec853309da154426985092a024742ad3c4ab23b256962999218ab47014c05e5401a80221aaad0c55d2749567e03680dd2a6d4d7e0e9935eab3b0394a48548b80da283ca459522a6031014980559b89ba02f2accc0fd0305565e29a85b0ab2b1a7c26855938dd607baac7c6eb079e563a546c1ab151916462c894e2ab23097434288b08e0b0e4c382558f845a0cfaac6c54b0249562e92093e6ab130fa441b5587810e09eaac2c2b9234d560e12c8274ab031b9c0f7557f872e55f637d92a4aaf70fa44af55798516093aabbd08705664142abac4490ef955ce3c387278e4e1db2ab8c4150ebd2c0622086a68c1f183c58054478086511c3de93f6aadf02ac912d225046d55b6224944ea72f00dc0309397011955ae1cc86ff04820d62ab4c2a102ed559e21e845ea46f1f2c91987d30f6a48daab2c39d06ad4c7e271931e999b21443e842a18966031214fc29f05423332ab1c00b018d558615c80ae925721944244929925624a4019548b888e522aa90c0e52a41557e02684f6aa5754ac2cd555d8fc222baaadc3a5070155662068460aaaf06a40565555855a2cd2aa9c08703fa3562aa8c3b905fd553e0f786ed0dce162aaa6c07900650d161a282910495552e0da928aa8430154aa542cf80aa0b3c05c417b8ac60ec40bd800d2841552e16780bcaa9306949215547838e034aaa2c07911d6128c0e385210b35550e1bd829aaa8333440438c18aa7f0ab40c680acaa7b1324019553b85ee516a032c065039a0312a9cc1670139246637a8918aa6f0bdc93e5535a0e20ad48e75533889a0832a98c7cd2861168627481d30ece16849a94a39802a28e2a97c4e1093154b603984a4aa5722bc3f080c4aa530ac498c92411649549e2b181c902f1549615880aaaa4701b493e5521809648a22d0c7df0fba235c41d859f0b4212ec29086930c161282403c4b7001e12e40bd83b1100e1ed4155417b8762067c0bd551f852654761a6824aaa3701e44ae5519836e26fa301d273015917c630185f10dad22ae067927d038e0b84455543b898250eaa8bc32b0862212aa8ac40f0ebd544e0e98cdeaa2307442f649f1814a15c41dd89f0a9ef138ca7b550f89da169490c4ad38f9e0f043e5886d00c613840458ad3092d54362698a7eaa1717e426e82d324c14c7e034923310da4c7c06348458c7e0adc1d884bd108a20143da817b001a51d2937c04924de21a43da891f0bc20854159863f24ce51d43358339075a1d14211545789ba0b5405d48b789ae039c45b4a2180960394a2b8a20aa13158c0ca8176aa0f012ca705505835616ec2ae8abcaa07069c0575421a46249e40bc82a5038e5082a80c04308fd53e62698484a7db157444292330b764d4c0e9805f27d953de436923300d252140628521293d126603184989d473a8c89784e3213653dca7c54ff88fe22842c254fd90d2247c33254fb8b8213baa7ccea3225e137c89a913b8b8213d2751cea3226a139c84d913b29ef038488954f58bf219da89dd13b224e53ce26984f0a2773a8c89a84e7213623ac03c84a3038e13c426b902d0352148489a84b30b7652343e587d1110a203c938859d041a16243c3913a9443135c51052cb83524a262c492cb11493a8ea7791390b8253cc28484ed08e64a2401180150a664f947d585c11d3e3a8c26084d709a616c42d7902d224e112c02193570e46155c1d2839b28621f3c432848327ee175c1289106a9e711cc944807b0a6617049f294d30aa253c61d4816ca9df1704a2545078202141aa76c86508f953ae3fc80a8a9d311641448324a9cf06a4a72d499015920d641a82aaa9c704ec38c54c789ae531a99ac07d26694d5e03d9356a9c3136c24354df88a2469aa6ec44b0315025604a83a502d9273e18d89ce8917015c24554db82ce1562a6cc0630956022aa6bc28d04995356016801b02552a8602c8aa104a523e647c871aa9a714cc2a754cf868625fca6754d198c6530c61954cf91e6517aa66c43d29912f4e0ab833b17a5532e03c84a298cb318c632847b18d153261d0845e93e327c40c454c7809602daa62c01526d9530e18c8460a5030164095802d04a133a6028848a976f138ca424b5f857602ba5adcb5916b611ec5af4bab973e2eac23d8bb699c71be43ac4ce18b52) (ReplayFast.packedGroup 6 0x1c6aa69c5c129a5538601b9502a76b00e49da5479809a51e2a2ec39728b94b2616392c88b9311bc2e447e7865e1f9a07cc32f01f11f8e19787e29637011c58d537789ba4ddaa4bc42d2ae5517e2719496a89b135ca26472f8716517a219c4330e5d4d462b49350a917079c22480d4a90f037ca915477881655faa29c05729c1122e26d848a823b0e6c08e53e18df6514a2eac6510ba939be05d8e6ea5a70cac19692578c8a0aaa7afc32d06520ac4ab74eed979a2e6c3cc8bce9d2302ac92082aa9d1f01cc8e849d38c6218dc4e9862286c3010c15d8361015537e631c8df386560cb415a82aa9bdb10eca644de5828207c26ecc0e92475375621d83049b9b0e5c2314d3f8f6a51d21b0c7d3103224721aec35d06c221aa666c29301392d06461866a8d7315742cd468d81d2495a1aed2d3017613a4234868d16821ae41ae8167009a11a40d48f3100be025c0748ef296831ae41ae8167009a11a49f281a91e62017c034809701d23bb235cc85106ba11a435c8e9127ca3d7c74746b9a5a602ec27484690d1b1574a4685bb03a61f2c919888510860324346859e8d6b157423487c506c31f54a46435da5a602ec0218469065e0cb41ae80610f621f6c4f4435d86ba4f846f6435d8d720d841ae86b5091a2d04a8084af10ee21ec94a88fb0a561c6c6f988511b9a1fe46ea80fd065233349fb8de51bb206dc1a68059025a04942a5853f1a7d2d065a08df39bf213546f953638b72521a666c1b3058251bc666948a96834b4c05d863b09d211a4195832d26c60ae4174857b168137ce96980bb09d213b42e08df3291a4fb43e5542582ce027a969d2d327c2214423481a91e62017c9f18e8f009a3bb492ac0e924a94f862348f5ea78b0ef435352d388d24b4c7afc0691ebd4b4e23492d31bda01847af52d3a5a6257299cc16928ed474602791d0a5a711a402f8f5f83523cc23fcc19d28e21fe4197832b25a53cc6197832d00865094a3748bb91761a8a71bc04f2af137fe43084808a3717d436b40bb8a363cc423480bb1c6e010c197832d278a51bc3e587a900c237fc99c8f5f247603a477e53c5817606a471b533986560cb49b14e9d865e0ca401f81af022d146e74e8dff09a602ec28d8e369d3b02ec71b937926723a729bcc4d300b64de299cc03703420b143b187d112a14b6e15d92db12393da63e5948c90a3010c197832912a2143c4284ced80b2547250ec043267225424edc53319d924761968329008208da28dc051090e0cbc19485090a363a744a8803f10a306bc50e87ce897311a43df40bb81763bf2071c50f27ed02ee071952101ce135c6ff9229250602ec030803500a63cc474e8469097120ae19783290a1e045a25cc32f065a1ea43f584b8902f015c48e44b9831a0b16197832902ae0442071c32f06560cb419482ad1dfa038c6ff8061097238dc16282cd1da63d7c01d94751056205c3d8823708d2175c4698f3089730ab4197832b065a00dc05587d30f961ed43d484b90555038e77e80e31c6e276c76981a910a1276e156832b065a0b0c1638f1d1ebe51d44ed948a90a33bf40718e37055a0cac1948041015e1f4c42988511ebe0b2c78e83f10e9e3da2428c7b5055a0cac196947481c70ab4195832d06524f1416482c501c63d7c78e8ed328ea56bc415882d102e214411b80491e622cf40c693e0ab5f175c2f08f3109b627e2a45c32b065206cc9f0c75107e14e9e0d293e0a6ef0b5405c524581be522a911c5bb0aba526a8efd3a7114947460749244a357013c92244f7809a037c03684f6a23f3f9c8d5506b8c162cc42d84fe7917e3f9c9bb906b01d20a5c27a809d298e474402185c10a9a059c8ef8637223e06a42eb850f24464b3a3dec7bd1649531e0748297013a13d4028854915214eb69d6809aa713014492a5377917e56747f3525381ca531a8f2d3f724a6211a8f1c8171055476626a84f2a1a706a49964f1f80c24d4a45fc8bf20d6571c8e89389055a4764a5995db23c600f405593770bbe1f4493887cb23ca56bc869875f1e3e57245d351d9ab8e474445f906b007a4e2415680ab26ee1f4493884ab08f64764ad790d300f206a496793d523bd4ddeaed91e32b8e474445f906b007a4e2415680ab0f9e21943e9891f0faa479431d84690f6619ac24184ab23b256bc869857900f21f149ea9376a7134794aed91e30c76571c8e888bf20d600f415c80ab0fa61f2c3e7891f2466221443289e921a6573c3d9866b090646ac25580e123b213d447580790b6e17040e384a323be14842bc9388ab9f22fc83591e52bb6478cae391d1007a0ae405587cb246627a486987d124e21d7c0d495cf19e22e04255847b01c2476496794a523bd573e32e91ab01c22e12a5ad4b518714e3e07084f09e4315742c44f1fab8e474445f906b08d23c7c79081a90a1615e42be938f09ca1384ae7537789ca477a4f0c47513c147968f2937723c6576e91d95af2b92434aaecc7d528614ddeae391d1117e41ac01e82b901561f3c1e087cb10da18fc9bb87b32966175c28495af21a6546c8ec80631572022c13781510c62182c24d95bf0a42477caebc5c10aa156be45f95aea6ef22fc83595c723a212ac8ec951b26ed56ae26b84ec917f56ac2db95c723a211a478f8f210b82477c2ae95d521a60184a9584e703a64d4c29087d90fba211c41d859f117e))) (q (ReplayFast.packedGroup 6 0x1562b24c1a914cf1d2c5335403ac92072ca0156678a1e3eaab32c44d0421598e0269244acc3129c03c8473014601344b29244ab8f0d34ae3565f80da037c91e560b8e3e0d4c28e8702aa03010c24095010bae582ab2ec1910411596e26186a69e4316ec790565982ce23fab0bc0fb2c2d595e1fe8124acab1c8c1d55653835e59463a58960ac9f12ac55c5217a42e022a4e5c059139559363e78865163553ae0c894eb2c91087623b821d0065592e198812a8c8725443e892712af115963218565108559260c89384ac8f184c31a5645872e0e02b21c5d70f6548f6027923cac831c8c2ab48018bc2158c400563f80f21294a2d826929292a862728aa0ac7b2144430563b8e4618d2b1cc51d06a604aaa3fd63528fe4ac2495c63f125558de97788a12c6b158c28781990b0d24ae495926cac671c8c1c05631826e1c62b17c70d0aad58b6240962ba50a19aab14c63b2b41589e016922eac4b18ec2708842ac4718ec2708846a9c7225ca71524d8a1a142c92653d9807a055c977850f034a4f623bec43f0ef95886045808d02a209bc94056158a2e58520bdc19f02f55226977850f034a5224433561f8a5e1b5ab0ec7672c37072c2b3859eac33064c1d88178ac2f03f40f6561581fe4d42b09c18d02515846a8b8898ac0f581c8f0560f882a04a2b06d3d523b9582e2849280ac131924459560792ba4752334c63b0cd14e6e3b78742a42f04143d448b5836a4e6a3d5d21711621eac45a5403841203b4a014827904e4872afcc1652bf158162b393170b35580e209825091ff013c47f53db86ee4f6a932c5e124c94ace31f92b2ac030cc419a825082a7000ca84413d851e0a041c0406b81de01ac0a98525027957fe4fe86a6abfb06dc0c455fb82820e02afcc34b245d057e0af80fb029d487631f82b3243957de2b195ceabeb142423e55f388820bfaaedc04f051e576aaf8c02d049557be17d8902a5ef065401e815701e24bda1f6c1e107da062aaf6c63f2b7d579e2b195e6903718fc119881b0cd557ae4438692913b084444e858cabd3003408b55e7832a161aaf2c5d71635578eadf95e191365412aefc2870c3618d2aeed5bf168b15742dd81a50a1e2d1212ac28304a91fc630d87f0abb70d2c125459b8396159c2cd55cf83262112ae4c4e5038e55baabcc1a52af1571e07e81b7245d56662ae81a5097a49c4abcc50f259d55be2ae84bd107616ec2cd55278ada55e2a8ec5fd0dad5256475949528b551ce0da9598a7ff16fc9d8c45104194e96051806d009e2592124c2f301a610f4190423d849208f29c1c24d15920c92983c019260d4c4602f931114714c0e1b0818902024ca2973c1c52af20702969c043033a3bcc8c1d273015d3bf603a93fe9de7158c0ce85889d7b1304265867a95db01dc5764e5585e6034a253c7110e2601e42534e5185620ad48c14e478ac615747db4df985623b523dec7bd25dd079603a81e50a6a03ec0b0814e9bbf1c442534dc1842a4e0a62bc1a9259d310627094729543159c421408f869a2a84126815104de023a428c55d0c8a4e921f8c1572682001c08841798ace072c0bc4361866e0ccc0c4435d89ea153404e42a5854a0d841ae8e51059639540d982a506ba394426a8361058e392c1658e55055a0cac1968329008602bc6e087d30bae1ed442982ab07e21fe631c92e68cfb19f435342a580860d8415680ab0fa6214c1958329054a06a43fc83f10e9e316c78247f9808611a4196832f06c20ab405587cb0f52017c76f82c701c254dc62b42a5808611a4196832f06c20ab405587cb0f52017c3e987b509aa0cac1658ddf0ff221442eb81b7137e0aac15292d30c720b8477e80d50d4e19d40ef944e8cfb1d942cf436198820d741b08e5087db008406743619882391c76f81b3291a1f4c3da88531bf20d8426a832b065219f43a283ed1e09391e72385d71882377e1968329008611a43fc88510352523407e81b71e624cb43e987cf1032219424185091bbe08d47798ebc9bbf017c1378083253a377a96dc1b727613d7e07e81b71de701641a6812c9d4f037c91d4e4798821fe4428948d035206dc4df87d11de649c42ae85bb2a4e1622720c57126050d862eb8edf06c217e475e485190a23a023fcc7f91d4d370602192da9883316c1ae956f18b60d740218c410bae17e47af8e4a98830d7462d84d52a3a39bc6e08327065250ec33b86790eae4ca43fc88511c8e390408081b703120ee420083032b8e06a462055c7860e097c1348630aa3b316c1ae864b09aa4b2493085d72a3956be29886d6aaff0074018824aaaf303f40c552a58dfe4a92a14c71302960e0278ec16d0ab13b0620e817d08493a46388942898b7038491d43ed88a20fb262bc32b065a010c78e8ec10c8a0ac47484c4198b6315c3438c40aae71d9c5e4556f9caa010c0d980a90fa6214c1ae956f1c960cac19485f90cee1d1415a83f0aadf010c05487d310a60cac19482bb06c20fc4aa9c5d72a4f1d1433b5523869a0932a8ec32d0652010c72582b1244a5232932c04924c9544e0fd95528cff0e2433f52ed80824bb2a05c4e72815004e2718012909b063c4265371832a4dc2400c04710014ace15992b2a6e706549b943e189ce544a1e5c3e107954ea60ca93a89057011c41542c580720b12a42c4e32909540e0ca9526900f0044403471b8dba) (q (ReplayFast.packedGroup 6 0x3e2c05587cb246621b47378ed31cea138c03493f5176e210c9a981c70a42156c7e385c10b6139d67e289ab0c32257490c84ed0d52017c2d293531f8d39be7c582e91cdd377615c808f00860b8473a8ed305ea18fc4138ddd1bb63e2c47387b309c6175c7e2861912ba18c414a93569da723947e54e7585c20ae404780430c762394737cf8b09d2239a46dc077064610f44fa43a99d22236a10ec28d00b2580474880431cde0e0407e834b043a235431783a92a024ebc9174e6f8086029c02c952312d206a40e08381015e0d2c3e7825110ca00b4a0345d188ee174426849f580b25804011807513e9393ea6588eb029613d42d3853b28b60bcc0f68079094e11cc051805901fa272c13148bf88b20c8a3d7c28527191dce67a83f1974e0c646ae408f8f5e0ae43d9828d07e2038404788bf05861dca46dd64504a122fe2eb8b81270619745c2408f87e2038415c87af0f66175c02180ab0f9e0f04a598509011e1dce32b8ba30ebe127e32e8ba687e31ebc1468043057202ac3e5886d24661ecc2eb86570c62182c24f83f10ee60184a2f935325fe44ac2e091310e9616fcb5b4773851a1ecc2eb86310c16010c05587d124e21f2c4368657014e1dcc3af9687038a393c3a88c768ee7175c161824d19e2197467a8417035230ca1f8c2b90f5e0a343d985d70c62127c02180ab0f9648cca5985090c320fc4030968526a64bfc0a892f91c9644d21f8c49f0f5e0a3415c87b30bae18dc02180ab0f9e1fbc1e08657014e0fc4161875f2d0e0714639865d18ed0fc62469311049a128c19c854107e233bc84e85b92d19127e3d7828d05721ecc2eb86310c16010c05587cf07821f2c43692330fa6214ca5985090bb2177c47284690206023c24f877300c2517c9a9962106724be445f81a71e625b0c7a388da917f195c3af88bf23a61d2c68ac5bf1a291dce24f87b30bae0a3402180ab0f9e0f04a598509011e040c318860b0fa249c43e5886d0fa6214c48f85d90bbe239432b87730ebe393c0d3875119ea2e9ca618d5d08a239e473a850b0765393e86596d3117d1dcea9790cb2d7a439224fc04301561f3c1e094b30a121ecc2eb808f02060a3431887cb24661f4c42985d90bbe239430c877300c25a149a9962102a20ce497c8e6f093e069cb618f6d11b5127eb0691dd093e575a3b9c28d0f66175c31886190c2a0164b00804301561f3c1e094b30a12023c31b8e910fa249c443287d3123e195cb63871f0ebe1dcc86890f10ea2114467a8ba7298635723b9c6570ebe393c3a896bd252e33d45d3830d2a0a345c87586872c2a4f546ce86d70ee64d5a727d6af117d34562e08d8893b71574b2447af85721ecc32b80a70f5e03845be8ba305ba19745d3841903522d623d7c043057202ac3e783c10f9648cca5985090f66175c47289db2d9e01849a989a125fe09bc4f487af1c9e440a4edc043057202ac3d985d70f9e0f043e5886d246652cc28488e51a2a0184b429353134205440aa826f1d2218c431b860b28be1c8c4ed871f1c9e3b248c789e90b82464c2a884f50c3614d418695fe9c9f010cb428151267a27a48cc8e4b8b82569a4edc5d90bae33c432e8cf513b6463c8ca85c10b7e33ba4edc6370dde33c432b8043267a3b643ac86ab0e4a3b4c76b9199249a276a68ac04301561f4493887cf07821f2c43687d3123e1ecc2eb88e52dae345402f80632162257485b96af2171345602188e51c9e392c4d0808b2daa05545d1830d063234546ad8259085620cab6bc04311ca02ac3e783c10fa249c43e5886d0fa6247c3d985d719e21974b6a805f00c642c44ae90b72d1242e2b6ac8e5134209bc318860b21721aac85b933d21625b4e24c84b32c915b462db84f4ac8b0cc4b2256cfa7b24232047c2c3011d5b36359926ca5e712040d392f2abff57fc1c056cb858633b2b64d6432a455b1e1a581692a0157fe3ba96152bfd1fc603b87f087e306841f84175876251d40068174ad8b10fc1d1845ead871d3422883f2ad83178490e91e304655afe2ad818aa5cb21440d992e4ad7b1d34b4456bb8bae548ab5cc8431136275aab9c6ab2ae55ade6c48cef05861d7ab5ac5e12c595936b268b24ad671dec0c556b189ce210ab50c4e52d415abe3a59688ad5718644ae9219267a18d429885fd0e4627f4b5556ad85860c72b55c8bb26ad5aa631f8b14ad4f182431956a5897a5a8e938858aad431d2c31d84690b721574b4fd5a12856230cb4ec47b2d2d5a6e3678758ad33008425154a38dee1d624b0c2eb0151236e2858751076718fc4b086af11b612a4a5183b310a95a5e31d86ab0cc95a5638786a8ac4f0d34b13568388020622a3dc02d003604b28cfc7c30fb251ea76ec6ab0e962f1a76ccfcd1dba3b64b41919ead27130427856918aba3f82b47c7bd1f41589eb138cec8f5f010c3d7568da12e4f5484a568ba4be0a9ab44c6ab0cd15a1e0d987bd21211ebe27187aead0b26e45449342ad070bac4dc55238586548a997c5d7265d4ebe435818d275d0bae27480610f961f3c91983c1018a031c175808aad034d5c9ea567f89d259f617488e791ce02aab3dce4103152c562738b14acf318c4305945eacef4bf47c35675838e260ab39d66f0dee18dab38c5fd0df60932b37c6370c6a172c30442eb826a10d41758832acdb1784335566b897e13cab34c1690a3a) (ReplayFast.packedGroup 6 0x26e43e5806104421f3c1e094ab10ca12041c886e9042e1ea40768127026613f408180a70ee603e40b781c08ee7010c4dc87cf078252ac43284812d0a0e44a5986e9042e208413a8259246d0fc6112828d0f7e023c02180ab0f9e219424085d72a46433c87784510ebe1d3c3b942258f7e0fc411288e1811e010c05594b30f96142491988e11ff6139c9a9806927da3fd2470cdfb1bfa170427684c129ee3fd4a6993d50a66327c39188e0906723bc7dc42258206023c02184692d0a26e403081510f961f3c3e894b3246621b41e0886524e21424a55848104de0e442eb815526a606a479886310c16517c2858225096613a44199191240647ec11585bf11be17042c491d518e234ec2048e5890674cf47259206844b48cc03093532956492c06380c52a2209640e38833044a1ea446c8eb51e9a15b47a08c9f8b82260a419ced11065236692595110f590fc63df808f008642d40d480af0f961f3c3e8886524e2120423f85e30bba33bc28590ef1bda2364867875f08a21d3c1f848d9811e16fc7338e6b08d210340db90a71de61d1c45688d91cb2170487381eb10a2072c3568c9e9cb336143ce8d589bdb16fc5ac8c7318e20c642e08c6321ce1e747904cef808602bc3e89271101e30cc67890ef0b7e33bc2e090e71e421d3c3ce90cf041a06dc0e590a6984f1d3c2c647bf856a309c15687bf01d20a5c18f83251bda02723dfc2ad1d9a1354613804303521efc99680a90bae1f2c93086770cf248cc3278e59051a59c43ae4e599ca227a485847bf83521354156804308d23e3c72c8e570f7e4cb405485090bae1f2c93086770cf221b48688fcb0c9a193c14693072ce21b5c9c68521188214c48654ecd984e0ab40478f1b219e3c5c7668fe301d20a5c9f34ecd9e2a3c64156804303524cb405493970bae1f3413782292302467c4b08a3909c6581a3b8d4af0ee1309e1d482ad0086309c137828d1db23b3476b94069d9b0a347664ed9984e0a340478fc5184e09bc1468ed91daf06a49cb4df98aba3b5a613c2ad0086309c87d919d1bf2501e0d4932d0152175c3e8867724e21d14a2585c105623c847e34df9a1f60ab426a804300c206a499680a9272e175c3e582291d22498433b923313d237e43ab9353264e58548cc52978a82151c9c6519da1f63b360d482ad265a175c33b87450562010c05487d124e23c84a2585c12165309e94b808f1f8a023c613804308d201840d48f31265a02a49cb85d70f9a08a47668ed112c2138c8ce933d2321309e04780431f2a06a499680a90bae1f3ca9183c1216a08a40468ab900be001c87093d5184e439c0db94eb214d4f9e18f83250876127a9d7c2690c5d4e36a1d9440a6df0724a845297aa46434e2eb90d2a207059cae350fb8bf2548a858c2b11f813f9e15891809f970ac48564fc585623f227b6c7d124e23bca766ced11d9a467c7e44ed9811e0ac485a4ed78ece1662178c28b05e1393e0e993f4893f013404c936f0139023e24f808f052e03a427a809d1c9e0ab473ac54d2c8618da727c31f1bda0c926f9d0fb0b21377621f86a68ee30e040a286a706461dd43b88af49a2b01cc94e42f181d254e20a2c2f102891a3619b964a893f127c04782c30d19236e0db8b06893f023c07482b90cae11e414b84f5013a236c24f4d0b88ae2b5a3d9c7110e1a18d224fc7b3093e2e8a66ac0432cfd27d6198833504951a36145804f01d21a3492a832529d213d404e824b00e201bc22b833107021534388863491b71534b3943a981d250920a2c2f50701023e66a82b9011e195c02180a7028a0aa405787cf10ca12040e28c730cba1d7c63b42a98342069c7d0421d80ea10f41d441459bba0aa415c8043035202bc3e788650902175c10e82f7028908761468e9101c2236a0a2cddd0552010c15c81a9015e1f3c432828d0902175c74887d30f6a0384727805901460b8417782f309e24f9c4fa84bf0426033c0a2821c91b7034c46d927c99ab377416182b905520384021828d064a33540d480af0f9e219424085d727063b5c1264cd59bba0a3415c96c891c34d5c412c44b0b5d0ece57b868528bd0aa615c8ddd0442023c053828d0f66175c15483b3035233540e2968f186631cc6138b5906320c346318c43089e1144174827d0d5e20944704cd58bae0a34161824d186633c420b865d19e90ece3de8f868553377402c810305720a34110808f0cae010c05395231db21ecc05594b30bbe17643e987cb0fa2247c3da8853246621b493881a90c7e39d46f986310c16517c1548cd505d2342c99e8df10a161d44a8283b31fe61d7c68a4d0b8cae1d44a82875f200a34547fe4cd580b24f9c5c48c4319aa0024109831901860944685811b03f62fa2154c63f05c20aa49f383ad0012084c061824f038e0c347a3d69325ce2d6273ac6311fce39d43a596891fc93b6632b80431f1e06a43a880af0fa23e643af92710b7e275c6c485c11f253b5e20494b49da707240ba4e758c161864a2f8fde9bbb010c15c96cd011e377415c80e1008618fc73a945b1f8a06a405787cb2b7e44ec7e34e75811e377402182f71f9606a405787d3123e5abc7e64e6f850a0c7a6eec08f00860ae431f8ddd0bc249b410a88272c5a21a4435926524ce1ed43ea8259070e51d4057827b085e0f6439581912af620726eec08f0c7e377415c804308d2))))) (q (q (q (ReplayFast.packedGroup 6 0x5942858c56d03c216c2080c10126a13f9e96c95b49bdb072c9e885671bd93f2e33a87450b193f161d6818a9f4313642fb95b50a2a23827cdc4ab28353db626e93c29e9b0abc7a6413982721eb27b1c7511e293d8607e95fc9e9b0ec474d4f478ac606545334f418e965a5a78dc2c90372513278cc39304e93c5e3a8858c9e2b214444d8f208fd31bec1ad444f889e1fa276cc47100a2259276bc8510f95201e2b188072b9d066e0cd8b5f80822d7a768c05124893b3615982b9208d3ad6500822b14253a8602281a30676044274dc21524ad3a6616082bf22f50bbe15a82b122f5037606e806d27120bba74bc33b046d3a560d6833b244a02ba73fc2b3046505d615b81749ceb3a6c74b83809c97012415996c09c33386470b83809c6f013c4fa4ded900622a42cf4dd390ca120a6e8c141264934ee7b08f630701154e38985529a5f0ac47674cf3a54a55f433b42efa90e0bbc06e923b273a567c14b809d19de13d42a68a9919e3150ca654cef8e1a1c4435e86c92d4d33566338c7d0f0e31fa659c6c7255d30ce36086548af70ae42bd4b8d96c22d5c3c88b66941356c47fd48ed80c24d0246cc05f23a11efe2b68c9f27aa078c9ab47bda82206223b9c413025515ee15a8fe685130934983968284ff0a2413f838089fb071c64f4435839223b4a8442eb87f2062a152c073094503e63b98dd901f1099e1638b8c84c7098c133838081f34bf427e877309aa03e4021857b01561f2c3e7886d10ca12042eb82a5042e3eaca77864b24c248ec1658cef062e30ca152c04301561f3c43284810bae0f043e5886d246652cc28482a500c25a14a55843504de1ef450482c7042e1efc0d382eb267a53bc9a9912a85d70e44030804308d20bac7518ea104e24bb4285815511b1282626a86770cf2193c66a86368f7b010c24085d71d221354165867724c21d5ca778d2f0ffe32cc67b8e9f1d4a1d9c749457b89fa1dcc07c8cf10af617e43de457b9ba6135450482ad011e50ec33b92610cf21d5c7d582b109d20ba47ce857b051a09343ec84170802032498181c91f3533c627e90d3055a1dcc07c82b109aa498433b82a500860bac146824d15920c7417081a901521f2c919894d13d23a8a175ce7f220e0baca1847bfa2324cf488e47bd85623e7227ec77309aa03e402187bf01561f2c3e788650902175ca7787bd08d2425c84e885109fa426c84882cb24c11efeb3b8cf10bf24bf43df4cf1a5fa0ab433b874509aa19e4a1d8e45056a0ac4848908d0eae0a34126909d082e100498194310b7e3db48454cb38cf24ca4298969927192e3614685f9270653d22bdcdd1054a010c23487cd10c602a4240847f0af61ba428588470b8a0ac4b044a09856a3e823dfc2b121191dce07c8773052e03a43df84f51cea02724b0c54d0c6d1efe14b80e9055a0c7c192843b013a0e843d9808f16da4bf40748e9715ae47448828229044e2e845188b8c8ee703e4047877301f22824047804308d201844b09685137252cc3e587cf246621b41e08865011a12041c886e90f7e14240a880611d2a10d49a9912d1c9644ca4b0d2fd011e06a474c8e9500864cb49cb80a90bae08a413787cd12c2467c89c84e3267a44b2504c08f21324f647ca47bf8432485a3b9d2fd1f5103e63b980f90f7e32ca3b9c0f90ee61efc0218cf1265e53bc679804301561f2c4368a09059630cc18b923a986718c4305945f1fbe3fcc27e8ff8941353bc26a8a0b09da28242db8c3299e71354021847309e213b42db80ab0fa61f2c3da94ef186628241638317267a56c46794a09808602ac3e892710fa61ed426a84ed0b6e19dc9308a090e8a51943ae86ef035218dc2c4828d0aba33ca619c04301561f4493882cb0cee1d140d48c330b1206dc7234cf39f8e4c647fe4cf181f213543b982a50f7e010c0539685137205443e587cf296648cc43683c110ca1424a55848104de175c748843519e253bc31b86310e3e33cc16382cb26fa04a40e080a501fa04ac00e8d2f0c9656cc33a4d2f80c24d4c4f491fc99e7135433c926109da19342a0862306e203fa678c0430f7e1dcc4dc87cf10ca12042eb80f9078252ac1378e9129661424b42815109aa13b431b85410e3e128c01080150d1a04ac07f82c705964df221ac04329560e4403084e3290a12649fa8af70e1604dc12d843506c64d4ca714cefa67a0c244d34cd58dde1d7207fd32701fe4e32659c043015652cc3e7850910ca12042eb8cb3052e01340b3929d0c6e0084011812b26fa0b1c71b4cb3a966142402180ab0f9e219424085d7052e0b2c33b804d02ce4a74010812b082e049a470c2cb0cee1d5c993477381f21efc26a804301561f3c43284810bae1f44938880f0fa6214c3e594ef08d2029c47081a919660b1c66a87731e420fc43a2867525ca192c8784773a1d642cc228874f27fe0fbc3b981c7075a3d1a66ad0cd1e4221443a28b3921a132ce26a867924c219dc678864f28961d143ff875d0b6e162467b86ef0aba33cc3c490ea91c3010c3e788650902175c3e89271059619dca2587450b6e3bcc0d48c330b1206dc2ae90a48ee7175c18c8317196618dc115937d1a5d13f602181b323060fc63a789d6844b051435242178c8a335207cc3a9044a1efc1f888e1051a023c0219685137205443e788652a020d3402c80432d0a0544a59850908d2) (q (ReplayFast.packedGroup 6 0x71c64f91d509563f8cb7ac0e92275478627184e923aa56948f056f38bda4fd47f193e523a94fb691984e703a64fb49fa91d4a88b469ca228a8501815116a229067219e59d47f196ef80c254c22d0c5bd0b4159d607484f0ac7703a427a5445ab96469a95dd2bb28dd50ce9f6952b0f9651128eec5092d8d476e0e39432825f1a9c35182e10c1604ba8e9c4d72b9546968d280f9219e12ac03091d528621f2c9199353018256942e091e109da13a426096750189469607091a509ea06a4a188ba30fa249c42e080c1223e3c843c1879d0f2a2ea45c896c51749469625591d527ae546c06091e109ca46928e6c4e72466210c0059352a34b1574a1885bb0f962214aa2517f88d65892737c48111421622124d53700ea0bdc1248e6ea2ab0b4c33c50cd91760bf2832c6a3117629ba7f0c0db24753c4e072923a9e2314eca654edd89564c7a060cf131e22469476e80e701c203a483290cd1fc250c43e592330182130c26991cd01f212ac8e991552237257430c89a700f60c44b1d81448183469406091db1dba039c83281a901d23f84070911b23ba45fc8e680f90956474c2768619243216dc88f85410e960ae431693618bae181a8bfc0c123b63b740739065035257148bf82bf26f2071488f875f0e960b7461e511ba34a3b74073906501d23f84a1887cb246603844f490cc81833b74073906501d23f8407090cd00c2030497f911b26f203e48e640c19dba039c83280e91fc250c43e5923301c24334060915593d24772060d6ef239a11c426a8edd01ce41940748fe128621f4493887cb246606a407090cd1e263c4432584ed0b6e4d84060924b22aa0294268855b0ae215bc2c385ef2de3142424240c19dba039c83280e91fc250c43e89271101e06a407090cd096603042c395490a125bac88d536180c23c4c7888af718be031c8e981c9096645542c380a50a124d849de8484addf135476e80e720ca03a47f080e1219a12ac8e984ed2dda4774986861924320c442a08634addb4be4a184edd9dba48ec8ed4eddadda45fc76e95c523993b76b76917f116e41940d48657011e3b748e984ab1fc20a5ca9c911f0ebe07143a58b649dbb5bb48bf86571e263c4414696ab223e1d7c76e91dcaddb447c3a586570ebe0884159949105ba2e12b25c2bf0d5618ecb2556eb80b62a42b74c0e124f959f615c967cadcf1d2c3a8911eadcb5b5cb6c8d5ea4eb06bc93a8b24adc706cc5af56e1808202aab6fd4f70f95580eb01824eadbb235413486d307015b6e37b92a90c11006e011801b01315b66b6a928f1b7f5b546df56d7adb24a3cb6a96d6adb31e243c887831af136fe3ce8dbeadab1e8c3c696d4adaf1e243c08d74adab1e646de56d3888e50a2b67c7810f1635a2673c7890f22339a6e9c0431ba602ba966c043259a120ab66c1a5277d5b2603493b8ad8f315c0d493b9114a0004b61c7d5285d0eee2b883baad8303c49d456bda5ce519ab5bc073094a189c04c522baaae48acb5756a7808611a42b188430f961c72b4cc1b914e55a3e0dd928aad1b07842d9537780964ddab43c50918ad29162e08a449167171432d872911655a1601b80aead0706e4a104cdb83924fd2303c0ad0fa61f4448f92710c0e19aa1a1c389021a0d0a45cc7090b8622e262ed1a1057645ba1e5ccdb0796317462783c918a131761ed83cf18b959feb3f96831ace1e446d956838f1e1e9c6bd567f8f461e843c48d6aacef01641a68252828705040a180ceace71e045cc56518572085ab25c74b1315591693e8447019d4db6027936d0135291626b84ee906320244188a44ac8710fc21c874294af01741468a56ac1b01e425240b18bf202c2b04c3312c0f0b1c14685f9049902c619a8331250e0b4c99d80b104a557fe30c8634abfb0cd4198805904a157d601e80471b9d573ea8d82fd134d55360518335066e11ccaa655b389b2508aad3c2b11d7d12c605184b09c2f38340e48e16ab3f486c31a557b89b217dc33a4a9585a217e454a550183725042a20d44103fa07d4633544197d607e45ea4ecf8142510271bc0a108e2015c4b24d2f855a38dc69782b91d9d34be15f8d2ea9c73ccc9f18f24a96b085474bc0451d2d521e16481bea883012c909541b99621f62a0ac2cb0381385e0e38333066e383470b81d3031615b4717541186de0dcc1998337030650441b054078f3a08329f3c2b5042d4f66a0a87caa787549c6fa539d8c4a1552756c333066e071c0e481d31d5a4d44794536ba6d637d252bc3350662295a9cbc7d30f6a4c6271bc28b1c6d4e36915866aa7071d142c44807856e201a909c335066e11cc909488188e60cd419b804d24250fb62b683ec896301b476c4385870a0f1c2588880a6d7071c9a8c56d03154d063a78d368d1b01340b3868ca65f0b54acd532581e24dc2981c56d03720d82972c2b525c94bb61b4837508bd2a860c892311542003c9c243bb81fa0eecafe4f1783563c5a7b1c1ab1ec54b6615c898aa55f1d9c817525790f221fa912c6ff0dad199e1598666a42f178450e4bd788f62f5a8cfd2730b1946761469522a3070adc7bc51818bae57d289cc0411f85447602c82c3051a0d3488e4b17962e18d288ec12d005a33b288cc28d13e9441e16492828fe70cec08c87f310324daa882c50928a5374e6e987cea1f71d2c2df91df0b1942d632282b90d56) (ReplayFast.packedGroup 6 0x45ec1d89140939335041e38d68855718fc10a866b13920aaa4d0c0492d69242e35f86cd0c1124262d481ec8fdb1fb493e490188e61342466c6870ed71dac35788dd121520c62488ff68a53039c52245258376240227bc37506ce0a6a1a9c8311199056623893fb26fd00ae01591c30b8256ac0ac41e5906222920acc02b238614a401591c30b822424863905f035214948da80430152056488a802b23860794b0a87cf10ca0f043e5886d20be14948da80431e0e3c2ca7784f7238e3f6c03184ab1342022c472848108fe09bc0a891790bae1424940855115a60d2c1a9852123920be44fe931b0935242601591c320be14948da804302b2445448487cb246617049a793f522a23c260e38f058ada393ea9388db11f9242682f81a90a4a51bc8da452582b24de488a402b8a4a46f40ac91151e0e3c2c0158fdb00e6598c51084a3218e417c42ac5211003139c3f9c1a9286500ae0ac911526f246d42348525237a00ac8e387f3218e575482f94310f96546c40047f382b244549bc91b508d214948de802b238e1574273806103a617b4a9587d90a42211c250863b0c3247222cdd5b10a371f2ca18402b80561fcc863402b8a4a46f4a258159222a4dec8da84690b6e48ec26a855d08e63c1c0158f0b2cc6036ca8d960d29963f6c82f91c90c2a148429881a9286213943e587d1110a210c938859b0c723c848a884d10e8a15c428d86748fe7056488a8525237a4dec8da84690aba139c0e995b10f96523482f8f131fb601842f6952b0fb2148442392190c8a4722323c19111de1f2ca38460d8396064495e94708b8f15748bf95e08a4b15742e387d90a4a393c863452582b24454292905f09ae014c26f846b01b6524caa5968f031a454488f88452476471a2e3c52520be056488a85c727f246d22e3c5c70c1a2714292905f02b2445426b923b2d1e471ca82911e8c1b431c034852520be03947ed81d326a600f425583e128121f6c13785d710e259e22e3c52520be036c292905f09be11ac0ac911509ae48ecaa5968f238e4544afb911e8a4b056488a9379236a010c26f8f091e0a06a4a4687cb0f9e1f4443688852b7e0f0440792711e42315c37287290a1614940e381d303aa073c8638a0f1fb6018c25584992c9e022c0ad85c704b62ad2292c7290b76157426f81591e123c1435c859f04120834292842d071e191c4418855115a4aac48487e502ba5164255860d09311a762b6898282b31fcc82f803f285e1f449388159236a1a7402887f320be4a1c548968723851a7634e8159236a3f6cabe93cd238555f626994faa79b1fcc82f94310fa249c440787cb24661a740ac91b50b76315c78f95490a12431c0e380cf27230054548535980a22a42943c159236a134c34e94fa8fe71a740ac91b509b653eca2991c30a121fccb6091508fe705648da869d09b653ec8e185bb11a6175ca298509167a063494182ad00ae3c1c78581b9223e4a1c8bc804506761fcc0a881571fb63b4404b809d218e017c137823926b2204a943d287238e3c5c3a8923f8c7e2aa23f9c2ad008a1fca5eed2cf2bda226a34ed23f1fb6055c01c81a502b246d45ee80db20be25443e587cf0fa248c41e087ef24e24f34548805d22f21a748a880f127a2470c9eb91bd08d6018c9c8469d82b246d491f8fdb0072055c5ee80db20be25443e787ef0fa249c49e68a91002a00642698485101e1f2c2388f0700563c2c54291c30b7655240e380d52afa46f4b06826912be13440c5869d2be555f60ac91b508e23c1c0158f0b2b7e18e44af84d0a79b06940ac91b509a611c4783802b1e16142428a8519259e044c9aa91c301da45442e0856d26ce078426885b303161ce49e64bdda47e3f6c0ab8159236a134c86380612d9a2f7294dc2b3166948fe0ac91b509a6014407280df090e417c86385092d8e2f7654291c282b305645ee959d20bd05667ed815923862f7482f9579113648cc26b84f101b63c7c863415982b234b626b8a8498c3135c07294fa97bb029c0ac4801ac524722319c2bf1ba5056682f92fd18c2470c82f81591fb612ac294d1bd294a44ea0acc50f238617047848f0501024f948de94ef238e20048a8856d2942431c271806912a2287491f87cb0bae177c2f085d90abe1584919886d22f2238c45693f515ee0194149881d1126071c0e885290b621274305825d0c661f9413b853d0a8a05645ee4801808e4d3c8638a0f2cbe071c400917898c3190c82f4c5985f603524afc5710ade2ba2480c4dd05aa568a3a9c72b0ea624044af4c4f873255f21f5c25f2da50f9e11f937c87cb1e446da43d587aa0f3c1f383e518c10f561ea8c4f07d634b21eac3d707aa3162694c3e707ae34a28bad29b22e958e61e483e307b634b2947d399251e5b546bb50459fc615ec1599044ac170144ac2c073013553a615a9584a7331d94b6b53138f1a5b3a3f8c2830fe11c863909668a39f17f4b0551a780b258e2035c1cf00d5469616194e88ddb11ac989444381fa110a1a1c6ed0685057e037815ea19f0b1ca7a48ab89ca22aa111c0450445419e05293988c0b13643024fe3a19e469c06e8fe301c213c426984d7239e469483354458e7213429f6cce12aea034a6fcc4e51bf1478672c8d88a3ab1f2ca3750cfa88a135c83384d3239e130486781a928de1f2c91993ed0182469c07c91e12de6))) (q (ReplayFast.packedGroup 6 0x3bfc1748e529a3b1e043c28d1c995b394c77382171c3d2a26544964e93bb0ccc19889dd06660cc41e683df195957ce2d6844b02960ef436785388a03257400a92190986194c24384890a022ba20acc60102b157b60ca9040abaf0ae482a46b380861acc24155ab88ea11c428f55a38ada3d825bcc78116f1564e23884bf0cf61822626c7811899556e3c18c8a8e2f10ec18984628dbf1b7c38b553da43e03aaa89c1a5204126460d48990a94306a4a50505fa0be1d2c82d4281809e0a023f5d2330fd533f63a585bf19f9536e0ca81a521ed529623d8da0a94306940ca901c886300fc218549f835e18caa19c4ab011d4f6614593d8a7f712fc276521f89ae02f2267c4cf2a792f0e90f863697632f0c5d8847b17512ebe5d78bc108f62e9a90fd21f0c590a061409052a7b328e491e4aed86fa2bb2345c5bb0d152dc63cb8b62932306948124431835e254499b8118876f10c41db498f931e26440194b6fa28a13b25b6cb7116de11ec5b6531b89ee18da979c4dd0ce9468e0d58fe2a2db06ac0ca9152a28b13042d95109887a07b285dcc890f2a1e0464350538436093a78cc195214123e612c8f1907261b7c47c4fcf89d218ecb3e4ee3850a18da768c5f90c6d32363a58fe294ef1d3c53b8fe299133214644878919191fce34f81e88f7b0adc83047ab8f02331a34fc7bd0305111616087510c0d0f8634287aa832f065c06083e1088a1354a7d4445832e03047f183e10b82447c3af85bf0e962ee20cbc1972176163c0e9869f1f9e111426984d509ae46847f1905300864c6ca1793d923451a7e0cb90bb03a616ec2c783e11e3e1f643ee87cd101e50c4aa490532212135caa581eb16d24de43f993fb2341065e0cb80c10aba1a7c82981a91da23f3ca1887d124e23b8c7f18a67223d3b8e1f0923a9da31a7c82981a907c23b8c7708ed1248a598c8d0804f221245b4287863324763f8a34fc4d7088b0f84278419787c2065c5229052832f065c8d084d30889065e34f8ee31dc24bcc7e78a0f248a5284b3181c7009e4514884916d0ac60ac40cb52f389564bcc8d153fb8956468a8d4d6c311491116a7d83e187c2111407290528d1755e40d288a510220822222c3e1088a468c06f87f2888b0f8422280df2175111634591a1008601a4a4681a9269e1f2c3e89145246649c49fa9353038e03042e0944b1fc646a42e0856d2b2e16cc1f0868b23423b8c77085090a1e442402681672a4e536c222872326cf2a94a53468b87c2039482995c50d154cae0d293b88d1745b40f9868b21760f840288ee31dc206a4020942f28aa134c3e88a9124e2142437e96c701824cac28a8158a6573f8c8d4d3df223d1a2e06f83e18d16468c1f080eb29963f3c9eb93fb01811a2e7e783e120a600dca1787d1101e1f3c3f783c10f9606a434591a109a63b8c770846b00c64de488481c502ae0224ae2916d223e088c2df80ed01e208248a281c7030a156c4af96f129353b7e88f872d8e96275a345c3e120a63f3c34f80eb0956468ca5294cb2a360304290932b23510f867e793672342036ca1980db2176018401e84691dbe138c255949f018215749a985bb2a560f840e987d90fb61f74291940910c6211c438883b08fe12642cf850d0d161cb445c549f8b8253bc7f1911f0ebe51662df874b1b114fe62b58ae8a6cf3f3c06d90bb00c2234ca2986fd0a12015c26d847101423b8c77093f90a2a4bac9ca91091fc606949da8157277e451406093670b8246a4a328301223e0ba42df874b1a3d50ce3f991a2a79b1d9c2dc8d8a8fe742ec3f984d309ae4684829948d0f9656c406093e525e63f3a3f9d0bb150a03043f9852127991fce27395ad1f9e28843f99052a79b03042518073279a3f3a2cec55d286206a43e587d1110a203c938859d0b114fee29095ad21765834995861923514cae2ae85bb09ca4fec82994310f9622149958598a7f756b4aea90baa79b15742dd94cb243242ec8d484e71e3e074c3ee883b0b3e4cae3b3911ea5e711a49eb85c10a664f54a7795a52176017c7f191a90c7613a491a87cb286256ac8295235a466210c062855b293d3966169824e993b1f8478f4bb7a46a4d4a5d5c04326564d4a34fc461223e1a7c8d181a9097252343e783c10f9621b4919850925fa442499685d7008616fc0538bb71f9e018c55c808b04de2eac0608c7189be2b7656e8498975717045d58c712a2603ac0e081e119392ede7718ee12cc6059c85d93f5176e074c29095d701811a7e97e9109291a1f2c7718ee10d3e3f3c9f2966325e6030234fc0a7035212e499685090bae447c34f85bf0b8252945d5469fa8621f44938880f0f96221491980c11e3e42ec34f81a91e4216ec88f84611cb11a7ea6585210352030479087450aba16ec2a0911f08c259247f184d50b3a071c48196e50cea1a7caba459d841a1e1c2ce53c190c24bba9bfc8bb289d4c6e060804308d250bc3e593e32c5246a2979d5b1217504be03484e3025d2896a1881a914494aae03680d1012e0264b2281432ab54a1e11f8c4e8b9f173c019526983ae2d8a8e4c3d10212564a8e3c7390eed470e93891bda7be00aa319c5e10c6546d62348850a2f3143ca4d51518b7e00aa88ac74f0055431e02192f29fb7028c9344f0b81b2524211cc4110ebd08c611c800504613c1e32293c09a8345940e990a695a7) (q (ReplayFast.packedGroup 6 0x52344a88e8c80b704e4a63805a8b43074c5aa405b8272133c269805b26f2295c2d08e7d271e52ec26784d3271e39340d780a90f9648cc9a98a851d95016e09c84cf0082169c4c98b8900b656dc5488dfb0a120afc05587d1035249c49ef8e069713372426984cf1b9e06bc5428df5159a16dc703855d2d8e4a24284874b2b6a37ea566c4d309d9264e09c84cf0b4e06a41b9836f2b5207c44c98a8989a612c24c9c4d328621f2c3e8923324e2264c28484850bae17dc5448f4b1eb20afc3a5860695133c7c734872d1ced264e0d48333066e315c2c3855b0ac6062c75849698f3a1e6460745a789a64e3a2d0c0370082376a267d5cd09a653cc07480e11b8a383403084ed26f2384c0d281570b824efc71744b18b6e13b2173d105276905fead28e3882e7158c70c413982720b9c278413982fe378409c8ebf009e07cc9098eef02e63b9c1b7837306660cdc07280df1c3e394c021934f00d23aa42d3869f0fb2063456642e782fe378409c8ebf009e07cc9098eef02e63b9c25f84d712d24e9470f805f1ca606a402193490b4d05fe0bf8ef909aa05cc77382e729de3bd2173c1391d7e02c470f948d0fa249c43e59233035255e478f91b51e423a0c7298eff0e8a0164aa6864b0cf63bbc33a82ad05a212ac2eb90c71dc105fe0b98ee702723afc0bf8e1f05ce005402c8e831f36254477787d124e24f54abc8ef485cf05cc0bf8e1f1dce0b9c77784ab00c600f409c8ebf0662523497f81a90f9e3a0c99684b90782175c284962085cf02040bf8e1f2a9a394c075859b22763bd20bfc6d106e20dbc26b817f05ce1864a8d82fd0d52543c1de42e782723afc040805502fe135c1b8833506e60cdc27880db00fe133c09c8ebf02e63b9c77784ab09ae015401e837106de0cd41988e5305fa138c352860b093221bc43a88630fc212042eb8253171213c20bfc1391d7e01540508657010205cc773837106de0dcc1738eef095605fc18295f700fe28bc4b2417f827205fc75f42e79dfe18ec26b81391d7e015405081731dce195c23486d30da211ccaa689651ca657dc02f84e90caa24042ad8847241d05ce09c95c51d7d04e6110813902e60b9c76784b125e20b62258c5a102e60b9c7678eff02720ab42588ef91d4e32b2258c17305ce3b3c09c822128d50b9e77785a11dfe05cc17387d915123b9c25889929513168477f8a890cae0b9c3ec8eef06e21b4c311817304421b1423c85e10c12264c06f84f5177a18b45d084910a822eca544c2e70fb2168477781731df23a9c77f8993a7ba394a173c7cd02720ab4b7082e71c3d16860b982e71c3e01042d084b100a2394c0f98ed92426017c77785a70d371f643e6942e8b4f138c199833726a6031466d85a68b430b9c70f8ee7008205cc09c82ad06660cdc2d084d509e2037c0558e530f9648cc9f18eef00d24d3c9fa8bab0b4f3aa40e393511de91686173899302710b9eace817386e208841b2829b1bc204e40b984d505ce17dcada86370b3b151c27642e7a9de3bd426a86d10d8a0dbc1b28ee705ce3bfc3bf85a709da00ac23187670b3a3b843ae874f0b41167677f82ad06e20dbc16a82ff1c3e167465645a18b42153427d45a78da20dbca7782e70efe3bfc77a86d306e20d947778623095618c4339802b0ece36746cb879d08c6357a173d4ef1dea1b441b7864b2476512c19383bd24321a8c777860b09be12ac24c812f10de394c3e680db291a387a0b9c221027205cc77c82e706e208841b2829b1bc204e415686d30da21b141b784ed00561d642db85c10e963bd41de84630aba0c9c90c8eef09f6151c2d38ee70c1217842558d8c8b4f4de4a298e8324ea387a2d0d5411b3913ee9cc96d91af90c9e36a83730a8257fc29c42e7844204e40b9813904420b64ae98eff1df20dc41b2829b1bc21b4c36283731ca60184173862300fe18c471b860885cf13b42e0802b1dea1aac2d0417389ae135416c413984420dbc1b98333066e349426a81392b4e0abc70f81972a424bac2928de11dce3a0c28781731d524c0c0dc94570306036c0f8417389e2036c9da8e528273349491d869b1a4a1b441b8836f0272037c97882fd195a3bfc32586a729de0ef209cc69b1c3e0104692822106e20dbc1b28de105363b0c77f82ff25f6394c2d381390b3a3bba09cceff0c8a010410a8dc30da60dc4193848d08d6018c2708623261a3b9c7cd94b3151202ac13882730fa61f2c3da886d10861ea46e08e9b092e13ec0b982e702714c362fb86308b4f1b4c1b8859d1dde188c25586310bee3b9a2ced44b0b6e532c4818521038e169c77a859d00553b0e26a837106de508c32592611dce175c05587cf10ca120425595cf1ddd1a6e69284d506e20dbc1b980a12a424bac6f08ee72476036c76182fd0c964c3435286a71dde01fc25584ed14161a6c4b24ec39dfe036c72995f700c213a49e44d259df20acc36886c506de0d9419983310eb2118c640841d032d348e69182bf05823b0a691ce1b057a3892687c037131521166878d250f1a348a3f6c2e91ced1ae6b578e76859f16ec35c417f9df2036c26b8eff01461b4c368837106de015416782ff0caa5254a498ee101a61fb4777818d0ab605fc23584e1108a3aa2544c037151202aa5c4ce5306de0dcc199833701661a7c9258ea896972e240438b4aacbf062c0e48eaeabef) (ReplayFast.packedGroup 6 0xd7409c817305520cd46f7869f01c20ae44a1469f80860dbc1b98333066e37249a780691bae1a7c0c6946f0f9648cc9a9936b27e90cd636a837306660cdc25586d3297a397c35c8539150a13040d494310f961f449199271066a071cb2f46d381c22314aec88a48d73397ca5e81a928621f2c3e8923324e23c7c79e8a850b8213042d881c7066b03142598a671e890aa66e284ab1c5505ce123865708d20d7402d81390da61b141b8836f06ca0dcc1988337066a371435c874d0a1211ec3f694cb094648647068e17002a38e488c812d0c7613a430485ed05521f640db8173108d1fb629085331c5e56b470680e12a3623ac71c863f2b911d361ae8dc5048e04e43a687ed0a4214cc29d8e2f09ea56b40708e0c8fdb532c25192191c1a385c00a8e39223213a470d85ed121e4fda3a6c6b900b61d3432b86d10d8a38f43ac85bf0e9636846d285430d561d8690c8e388e9b195c36986d10d8a0cc419b812b00b238f43ac86091c361d2c2f08da28d730d746e282470cae016c36886c506ca1b541b9816d1c26147c0ab850f17ce2fec3ac866117f90cd6368836f066a56942998a850b8213043bc85ae866b0d7419a886710d649c43ea86b90aba5924a188e068d7350c46fa4335848e195c09c86d10d8a0dbc1b983310d7206a419a94d71d96178415f8b1b16fe30dc74980e103e2398464981c91d6206dc3b080c10ea2340219ac05b02721b4c36283350662175c3048b1b051a3a4c02c824a8d73091c32b805b02721b4c362833506621ae42eb8609051a092c00a805912ba2c6c74f96a11d491ae6021824706ba04e419894d70d72376c0d4855d057e02bc3e892712c92381a35cc043035250c42ae85bb0b361f44944880f24e21d143a8874b259e11ec35c8d231cae03845bf46b986660cc420e844d041a39dc0e380e111d50aa671286570da21b1419983310ec21d446808d43079e3552123c13900b61b4c36286570552182416185d7048e0ab4b738043035218fc9c680ae848f1ae409c805b0da61b1432b82a90c120b0c12385d7055a0d746e28e25095618fc715954d1c1a385c3a8866b118648ccad885ed02ff38bc274817e8d7304e402d86d30d8a195c15486090586175c156835d011e3714712803d0c7e1d34b1642a9855a0d7409c836506e61ae414682c32bfa05b442b80e106320aa43f6837306ca0d740b695f50cae016c09c808f01561f3c3f786d10d8a1b543b0851f038a50440d48c6513ba3a2497b8eaa93bb0ccc19889dd18aa021c5eb42a986ba57d41b7837306660cdc6e28de70552372405587d30f961ed49188ed31bae071434f485786ba295c42b8dc494af0dcc1b2835d02da1fb442bc63709ea151c0e281a916b51fb632b86d10d8a0dbc1b28e251c26055c71e845f0eb6114442b46b9855a0d7409c87ed01c20c5c35c89930086023c05587d30f96247c919923114ae12ac6ed85e12c9a373c6e4833309c64fd421a81c703a64f0c6eb4a579d92178431f866b0e963d124c9cdc51c3638ac70685e11c2e502235cc35d02724cf44c98043011e02ac3e9891f0c7e295c35c8e7094af010c05587d124e2295c2f0847b03524f7c76d4a57808602ac3e9891f0faa11a4359866b0e9615e47b589db8c7613a43e2499388d2371470d8e0d1c72178470b863b09d217b43ec859710c647924a1c043035202bc89d87d11c0e37d4473d27113b51fb6156865706ba04e436886c506de1fb4473804301561f3c3e8886524e223146ed85e127ee2efc284913b077a1d647038bb10f062f02462c8c5011d239e6e28e1b1c5617842558ba0918b12ac89d81a91e8a1cb479e47ed855a04e427884c311ce09bc184945b134e1fb471c8ed50bc223123f6c7ed0bc2386cb288e4c8fdb2efc5c586ab0fd9239e32b805b0d8a59bc99e84f50cae0d7436886c50a8e1d645d788e70e963daa473c5470da244ec1b783bd1762239c70387671be9239e99e96930da20dc41b7837306660cc419b913b0a8e15042a683bd16da532c2518bb103e20c1c00a818b169604ac0de868729422d82440c2b711011d363a68e3c910308542f0863f24da2684933886907a634fa2d0c2b1042d131617480410562239a1aec35d027237642d0435d827203a4262868106e21b2c747828b06ba2a622d0c05b0d8a04e4074829706ba59ba262c4c52dea04e2262c993098a3cf49f18f50898b264c1b9813901ba0dbc0f8805b098a220479285a11cbd22062628373027203741b781f100b63b3c7138e0d0b4311a42738a56898b264c09c805b29c603a41b980dd06de07c419983372d26062c2628e710c8e3ada262c5a105c203a491d8d2f0989168607484f109861b441b793c4898b03a427884c524760cdc199837301ba0dbc0f89693031613d405389431d1e22045c494a1037a168472649439cbe3abc0ce89429713029c1b9836f03e201cc25188810a8652840de809d0b4209bc7258e6893270dcc09c80dd06de07c402d8333066e264c7948e6101d2474c7178043269e3ac4b49818a932711ac1b9813901ba0dbc0f884df1326295e199833701d25a4c0c5837106de0d941b991d3247638cc71e8e190c7e15743a581952d71264e1b9813901ba0dbc0f8805b06660cdc4c98e5b01d25a4c91d8e770b76062c734874b1c920ae4969499380d24d4c3ec87cd13264774346499380b6)))) (q (q (ReplayFast.packedGroup 6 0xb2c64943d9931a29e41ec8ab6801300340049231246632fa40dc2b31035056626c8158922b0dac48a4b5f835a2d7a67bc02f030a100c0c54cbf839255a2460c55d1181328e2ae85b929fd095e0d7825698f3158c9444bb7a3be162a462d481163523062dc9288917b22f44608cff0f1233ea460c78f0f42342245ecd031a0e1e2c67c48a7852e18d22e7c4770b9d2236095877326f921265db8950907b038412443a5874a231241bc73108224b12147ca470f32290a00dc28f009e027400d839b04951b560d48dc887d315b4b4643e1a9da21221dbc43d0876034a19ec4f90daa2234289411b87460cf408d8d1908760c2c231411b867a360408d8bf907460f8465f82591c2e0e44207840d07ee101c6ce8c791aa234f40848979106e20f41f48821076e09d4651843d1752387c23143e1867a046c5fc83a3062a18ac3148d9708c2118c6c78d9107ee101c21e870904ba56446a88d3d194623041c48dd6867b046c5fc83a319ee360c19e862b0c52365c6c78d910dc63464ac883e1117a36744bf840b07f634f46a883892b1d1b8e21d830f08c50f86371865f04ba0f8411688a6867b2ea408d8bf9197e0e441d18d811b0633dc38b8d19067a367419f88a79bce34f219fc6e7044e229c19f433d872210442058c791a7a0424113833d114f229cac14de7853a0fd46a84d839bce117a6c0cdef17520c6467b83c502362fe41d1871f2ace117c651843903ea354463c83d7079e367469e8ac91b02360a6f7c3c508c1360e1e2846103821d7c3ae84dd059a1ccc9648cf728ee0f3c69e4d81836a498c97345918dd609741f0413588124b4208dc54d1b1604d469e811b18f2152c2bf8d80826b04d42a68d8b0746152c22f8d810afe31e42be84111b3904d66f78cbf070e15346c5843b087a10e468c8ca31aa209642a58545026a36046c185910e1658426f7cd970a9a362c1d1854b0c5618a42a28d811b1e36446c18df31bde118a6f9c43b087a34646518df32b21387e18d8319197e089c67b4e1b8f3a115270cd3170b3d04d609a813b17f215146c14e17a9862ea26fac157299d37be18d8ba89bcf10ec21c8d1919ee0a746a84de1804e005c0924ddba70203524bcc3892b01208e4bc89870456267a1a0c8230681375e09a95168fd7336c3f593549b9f1a8c13486a69b9306940d590229b870b24a904dc189b2121a6dad55d0b3d36ce2158259071a4da26d1c64b0d4536862ac85510e3e587a613c5bf184d3636156952122e91fde1c487f69aab0adc0cb4c2d87a630b26a1c7132c5d34fe26084ee918b097c4624c37869a51ec61b4d3b8ece36f2697cdab1b5a1e646b24d258e261c442504d239b6636d43cc8d6a9a03135433c467186d60d9c0f8466d8cda19c426847738ee6049a67ac1bb284132b626484bf05aa324e5eb867a8ccf18fc3334c5597ae19d261bc2d12ced2f9e26484bf0cf52f5e3aa875713c12f062ae874b267d22c633d86790e8a175c737468f84ba1a3c45846bb8dc61ca42e286ba977f2714423943f0b112ef631f96b0976715b40c24bb18a1256ea5d7c55d25112e8615682168e57167c17087650d4d0ede39583b69717103422f45698ad213423f8c4d50bea1fc433d4b89a91e07c2459c6e311652dfeb2281ec96db1354930462180fa18842524b6989da1864ae04b6182a210c2529c63f056e294a59ed283290e2cf25adc2bf13712d2e00a84a2952b135432592c894af0d3454a49e589a612223f8c7550dad087617b87f1051a54dc0698323002a008c10e49dd80aa02da4c9c43907f6117a4a1c45f2ace10e40c3490f888e4a32462c4472bf5215e27c810d0a251fb62b585ae8ec3105c95b474d8dea55920a6c6f5073a0d620a3c14d028d046e08d84090dea4e8a36ac13702b91b4e09b84f9021a14ac4f2815c8d73471c3ff867a8d3f049c095834d0381146e3a29288866b12ac07c432789561262123c64509c21f12078c15701e24dca119d1b50a3505ce123803d02e604e41b8836f06ca0dcc1998331046603849c7923b227613d4b4984d71e963d942db8e33035250c42ae92890f961f443a79231101e49c47f1957918ae39d42848f6103da3acc067801528050aa60e98b688467091c0b9835d02720dbc1b98331046652f4193960729de48ec0f880e7055203e42558ec91e7a397c1588baa855300f41988e0d055238ac70b8e1b09c6325466f822b28110c9e79f84ab01f2474c719423386e20dbc1b28373046639a48e98e330b3650c47a587cb2b4a14cc54285c1246634ec26093cb0b6108ce198960729de512c91d80e7046638bc7658e612862085415892fb246e4c3c7a842338b6e00f423483351c1a393407c81a92862157415887d30f96539440c885108f608cc738826f064e486219ac4691e3e139c3ec87cd291a1574ad688470a4219143b0424782e60d7409c8dfb09aa53bc9c78df51b9213c40738dc5291a1a7c3e595b11bdd05fead887ca82e704e48e9846906ba04e41238173011e371401e83350d721204430923302fe1fb4a65417f9c1a385c0308f1f02fe031235cc3310bae1784a6b8e1a866b04e40b9808f06ba371412383311c560cd47068e17132650242eb94d6866b04e40b9808f1c5604e4070813902e6023c1ae8dc5007a091c31f86570da21b1489d8e3d0eb238bc3a595bf19ea3654430943682e7) (q (ReplayFast.packedGroup 6 0x34f4070892121c91d8e2398d8320fa1d8c15c92028ec700ac2398f491b0641f47a284c9097e1d8c9648bd7232a0aec88f476385f22f9a3a9c35102551b8e06e802a82eb1f64401925f02e90e161cf86e285f31d8c6f3801d005e1f1c17c877302a21faa17ccd8305f216ec841838508e641f46f383c508ce40bc28781a5132a1064209840d080606f45778a59153629f40b78dc90aee1b9c0ff842920364fd43a984e30fb2211c431865b16351fae6c182f90f8e1d8c1c2847320fa379c00e802f0ee6244c0b395ed1f0a00f425594d90f86218c23f857d00620074012802f131e106456847c78ec60e1417c8d8308e641f43f587c7210617044ad8adb0a1e40bc0b38f8509562b0a3e3c7eb0ec60be46c1847320fa38fc71e83851bce00744ba901b248a3e1401e84ab29b24e9c3e3902f101e244c82095ed039608224bac2f91b0611cc83e8de700d24efcb6695ed122640ba3f5c763070a0be46c1847320fa379c00e802f02a21dcc817850f034a055c4938adb1f0a037c2e0901b2d92420a3b1c2f91b06007401287631f0a1fac0a8809b012e0c5c01547eb9b060be44de90410ec63e14284847320fa38fc71e8385003a491480d81c912ea059c81780470fd526f66f384bf137a071c4ba89b78a9213b24bac2f91b061d8c7c28509070a11cc83e8e3f1c7a379c26484bf003a0094922901b27ea23fc3ec905110c601249fb8483210e175c62a47638a120e1417c8d8308e641f401e84ab08fe21ac3e48763208225d46c182f91bce131c00e802f02a2055c8178f61036e595a3b1c2f91b0611cc83e8385007a1424255847f10d61f2443392710ec621849188e3f1c7a13242638467032a158c6eb92cf0b0e162c81790830b6e1d1428e89e112ea07f459483ad0e861dbc84496252896421a4bac4731b060be483e8063070a12aca6042f985f2270425f80df09e1244e263801d005e3d840db83fd02590be64898de713820be46e482ad070a52fc3e892711ffe315c6f389c105f237244898fff137a071c1568385297e1f44407801d005e14240d4850f0b763eb44ba82089227379c4e082f91b9233dc1568385297e1f3c43283c10f9621b4021801d005e12ac7cd964f29b252cc240826f02a214242eb877318e244da17cccf713820e14156801d05f2244c70294b301be14244db8fbc9c0b0be467b89c1070a00744898924936f0be467b82ad070a52fc3e783c10086379c00e802f1f36536487e897582a21dca489cebb1d7212ac9228fbc85f30be428482ad070a52fc0c887d124e2158c2c385b727f50be60c88cf713820e1417c8d8300620074012802f037a2654489850f01be3eb4255898e85f300740178de70ee6059c1c282ad297e1f543e8880f138233dc02187cf07820544a6c89b70b6e131c2dd8e051362158c233802502c205a44ba8e0705f126de2b1819102a2131c2338025041218340e380d51c0a26dc0b38e0702c205a417cc2f9048e4012702c1671ffd375eb1a935503fa4ac26e4c1e1137927064e08cf780560ab41c294bf0f9648cc6eb8dc893830e1400e8025005603e425589c124aa3e624e0c2ad070a52fc3e592330086379c25f806917564d3c9fa81c7137a2a148b449bd898e33da4ddc08f00550e166f384711b0641d423991ed070a071c4dd90dd27ea00ac3ec82cb05861f348fb9449231926ee25f938f005525d6b74802a870b379c238802512ea1064209840d08060e1486e8e37019d0e16238802f098e062c8ae8d8320ea11cc8f682ad0392336c4dd89c1137a27343ec86e729520e124bace0508e2131c012802f122606144ba915d0392437471bc0d5061a00aa715c29305b138162388d83035241d26f9c5270ce9379e25f802b1c1200ac25f9675004a00acb748df31bce447c15684bf09da381471580f89c0b12fc27684711c0938ae25585c11f323ffc70bc069175538167f890dd1c0a018c3e592330b824d4c8f94e09861a13c23ebc0370fad37ce01584bf2cea360c0158df308ee00942398f851c12406c07096e9019e54dcb3588d519c224bc8444e099c2e38246f384711b0641d4255803d005637cc26483b30f824d0c70f81fb061a4fd43ed887128be182c35290890d0a28ba1d9cd83099248cc436931f0766422270fc4bf09e1385e01584bf063213c2704c4711b0641d46f384ab152d3816a7094bf1fe137ce6f3911f055a360c0158def1266530c18b830d01d22abc4f98a3f1be638147c284ab159538166f382ad297e1f2c919802b066a38247028f9909c601946d94df39b0611c483a90dd1fe253843e5923327ea3c7c0ff91f30b822c226f3d11f055a360c238847320fa47b40d38043015e1f2c9198de7005637266e48def81c224ca6f3c2ad08e6360c83e847123da010c88f81a7015e1f2c919802b1baf11dc01284731b92038493e80cf2a6e59ac46a8ce1240a24be49786831279372623984bf21ca59d4490c473097e3fe45428f1f23fd0f6627b82fc87a3248453c898d07b20f449438a50928b0e7c4a24d918b062a6a6c1cd830055363e90184ab2005360e25f95ca9b031c041ad4d51a7422a6a69ec02b003a009492a4a01a3a600aa1e4c3c9140e0f3c52843c987920f1c5004d19879e0f4c50f4cff897e007405c840d016d33ee26484bf0bf2455265fc031003a17e472c422f801a08ba649c4c9097e) (ReplayFast.packedGroup 6 0x451c10a838518e246cc0b890bd12f603520b8c4e10c8a01a4174922d144e05c44c04c71899212fc35286270ce911764ea839f05de31c422e8d8f88e2360c2388eea9a7b132425f862b0cf131c6177837906de33da4eacc7113fe34f4177847113e6363c21d940d13aa1a1c8d94d8f85de118a638cd3d18e20bbc238870f087e11746c1cee717ad34f663882ef06da0d9467bcbd708c131c617782f913f627cc3ca878313ee25b44ff4bab98ba2eac4fd4c5d93e60e7c5574c558f321e7c5854bab8f2a27da56fc01d005e04b42388adf14c6267c12b810f20492bc63878ad38e62278253ec10d2201271e62e9054851f0a3c51549bd8c56092a3b1ca3f14861e54523430b86321d8a177c2f9099212fc238801d25920bbc16586790cf6175c3a289bd19260d746f493331d8a16fc18582151c4e0ac40d4943112fa1f4c913928908221ed413784bb138e0c724dec4c9097e0b2c33d84710e1a1c3c7638315137a27064118b3b16661e3455749bd859612fc238801d082202f41588e2892eb0c64499494985f24adc9be893d8e62208a49cc4c9098e0e8cb21845e919b233459b8b330f322aba497c5bf161d244e4898b0b161e1e545844921935e269448dc7951351244e4898b370f422cfa489c79b0f2e2cca422cac315a21e6c565462f95aa2b443c18aca87671cc4184c82316761e3459942ef85f211c400e830b06120bbc198833306ca0dbc36286d11e1a117c2288a7914a20f4c3ae8ab686130074185802524aa132425f92c908e21c343878e291bd63b1c78794af05763cdc18a862f0ce64bec7488e5d06125ba218aca23142e1e2450d430b81ce3db2177c4c9097e0be423882ef20c20c2c33d862f11ee11c426484bf0cf60be43178675098e00bc3a78913166e2a3c1d890370312062c1d9844b0b5223345c58c5b0ce10c2e23882ef20c2132425f92c9208e0be40128315055e246c4228a1708a22abc18596e9281a28fc80882e920e5246e177847105f20c5425f84c920c2131c23a802f0e62149c33c89132472062c81b819f07624b9c4c44913a3b20c6422885bf154521162389061099212fc964904705f2131c01782af108a280c51183b10f221e2481b8a071436062c1d19566908b132425f92c908e2411c10a9061055e009400e92551ef611cc8368063098e00bc422907309c2244cb74901105d23c1c51381c70762062c81b4913897e3822422d40d061a48ea411c91b0f221e8c5a14315899212fc23b847108ea0094239873713c2149c3778679260223dc42f96e9281a0dd421c901120e6188c1748845147e1a0c52542ef899212fc96482f908ee11cc177831511ee18bc33993010e6e217ca0689e106ea1bbc311862c8c5f0ebc411862f155d208e1d788230f0618bc55d4823875e18bc55b43af875e1e443ce8b46875f2cec3c38b36862b132425f92c9004a007492a82ef05f211c418a8a87075e19d459b862f155e0f343cf87991fba2c24599862b0a9a2b2c4f98685810e258a317c31924750ebe18a84c9097e4b24012801d24aa0bbc17c8745075e26943178aaf298613c2317c4c708e211cc22892e722f63f748e581c70082018c2df92891bde12cc9a590c8862b132425f92c905de0be42638685075e244c18a87a70f221e8c4d48b0b168648e497343158ce6132425f92c905f218bc4a486fb062a48e48ec831915661e845514315898e11c4017818b25ce26244c68ad3062a208a317c2f908ee11cc48d830b062a503431792ed0c45246e55d87891565244e33984c9097e4b2417c937d0dde252448984f108e20c3418c8317281a2a9c55d8a2b14a2277c343822b2315244e238879108a229d4591917b045627fc18b893c8d0b009400e925505f2132425f84710cea48eca25830d06320c5c46686250a9a1a9434284510f3a3f7456889fb11ab021c4b5468588e22a5c4ef8aab1456253c34280871fdd23364668ab70f2a2aca466c7a30f3a2cfa41ec7a316151fae17c8763926a1e5449c43b38c4a48eca25830d2b7a33821d7c4c708e200bc0c681b3268a06748a942ef899212fc23884750cf219ec29387370e620bbc50b82f908e20ecc8bd81a90562288c3c883ae87670be40d38451056a0ebe17c84c7144625f4503878925ce559c1d18a1a85f3132425f847108ea360c17c8d3d07661d8c79c8f3b20ea3fc48fb803700564b248c686790cf6324c293911f0e4a1cdc39882bb285e285c5018a2312360ebc0708215119a48dc86e47638056235469e83b30ec63d9c7b284731b1e0be425f8477004a03e407096e9107a13cc49987eb019d1d8e01584bf11aa1d8c48984ab271e03e2489c17309920be425f86790bf219ec46a87631a7a382c7e68bd7271e447c7cc82bb00d22eac5428ffe91ab0ecc3b18d3d05f2360c26484bf1c7a38fc7c29087095619e433d85f917ae414488f82af14151fae46a920d19c224ba1d9c7631a7a11c43f58ff100c60ecc01b802b097e4e3c54290dd23e606a427187c68fd70ecc01587631a7a12fc021808f09564e3c5428f991ffe06a427180690f8f074c9a543b380560be46c184710062007483a83b30bae17845789050876711c46c190750ec634f47c284ab007a1204015886108e2360c83a87631a7a3e1425584bf271e2b2c1d9901a8ec711cc23891ed1b0641f43b194bf0f9648cc17c891b0056))) (q (ReplayFast.packedGroup 6 0x104420589c703120d7c18a897d0e620d04671812c84fb053c1a28171099212fc23886ef1c3e1d7ca8a875909da474c18d84110816271c4f885470a9a5b6c56f87bd0cbe0a3a0a7c27d072e0cc41a284c9098e12fc0188025005e0c2c38686f513c2387c542893909da4e3c38b831b08ae0fd4204854d0a8206243a181eb0efa053c444430b84fa0d140b882f908ee11c43f583190636252431b8a350dfe1024304834d123509f61a2817105f209f41f98a2b0616252451ac4bf08e2007415682ef01ce02e2515c471081a2524513c9ed138e0d7e766835e93db039c67f49c7851a55fa4c7c43b1bb90fce1a2817108ee11c4018801d0e3e387c1f991d306320c6c1258609051d0fce4c783a3068a13242388031003a387c8e983190e2e0c6c352824b0c4a3b341f98a1e931f09f4386817105f212fc238877d131e1c7c4f08f2f0d563cca4c7c4c9098e24e41fc87428efb2a143be4829897e20a24a1c22d23110fce32e8a1286c306d40db845f2ace10e4973427d86c209f417c891307ce246a1b0c345016e0be41b0801d005e250c096854b12420fcc4894943868a02dc17c847112360d044d7879b0a9a266a1b0c345016e05c417c8471003a00bc092891b04fa0d044d7898712821e6c4cd8547132a04343a5912484fb0e8c38684c9098e12fc1b0894313e209f248dc345016e0be42388991124102de25f801d016e0c6405e434585f2131c238801d005e11841a29559080e0fdc20781891236118c1d183a1124204948a3818f2215246e2648471004a10ec21f843d0d4e03541e88a3f14961e0c5234345899211dc238802508e60d142318375087610fc21e86a701aa0f443118a3f149628ec34191b2868b11840b88031003a0e841cb8345123612fc00e8411017a45d43de4949928e287a48dc2f9089a0e8c1cf8bab072e11841e28171123611c4950494794361e5450b491b943e235653892c7167d217e50889ed146a297c19f8b0e8f7b11c400e802f082225f409289908e3716a43bd43f388e20d041f3c01d005e04942a4812c86bf41c4158918885df54d415c87bc851f55fc238907123121a1415889d0850711c4a6d427d8e3e278212bc6f90a3d05c626484bf04ae05c433a427784fa0d7c13b417184ae11c41778eeb1dce0a0c0b8826f05f200c400e80250e8a2f5c8d083e7154e1c6c1568aaf10be45bc1288cbf06724adc82a873103660a3c1f9874d10a659643e996851fa1217e110822b1292294238dcaa704de11c4018801d049e281c114916e8d0b3ad4113822914c50f9e23882ef1dce3bac67b425788e20bbc7758ee7050617e48b7825717ae19cc8d082af08c2281a12bc47105de3b9c77584750a4e11cc8d6828304ae0f9c317cab705f2233455786250f362aac266caa30922150454f43e788e20bbc7758ee70992131c25f802f08c219ec656955907ee41540c48743228e10fc0c88463134a0e8c1f3425785f20a0c1778471152e3b9c77584750a4e17d426484c7097e11dc018801d004a00bc33d8acb0c5e211495383e7099a151c2a682d5081a049c82a898f0312095a1f3c2ef05f2132425f847108c2556416a89f120aa451c0c8891b135d0a0e1778471050605c413782f9003a00941f3809b1fa219e43ce8685159519e646a8ad087cf0be4141844d119a1534184c5bf16121e74587428385de363c17784712342114417c417185de0be41418679145605c4184854728950c261f389c70612279c3148ae7157e2b8c3d3849115b6150456c43e78dde1c341988bd713c21cc41f389ff0f2227ca1f3c3e71a790c26386872308e20c2469e8a2704be2f5c168836f05363a9c17e430988e2007401789d9061227b42a689470256043488543098f4e27ca0b8ca2b02e20be442f8308872b0e5438d4a2b82e2277c17c847108e62abc42f8823157618a43c78a971b462aac55186830a8247ac2488a9e90bf19e4141844929de513a33cc17105f2217c33c49c788e211cc8d6467982e20be44e389de850705c417c828313be19e44e3c9fb0f3a27ca33cc2f905de05c414189df0cf21c3423886ef13e61e444ff8ee715a519e64ef89f70f4627ca147c823155d0a0e0b882f90506271c5158a830cf20a3a541c2f91506292c38784c917ae0dbc1818a3f0d4a1e8c3148a4295071e4451f49c7850605c417782f908e2271c54189c10e1a360a541c2ef08e21c3c6c149d588960c0a4e3c17105de0be4238802518e219e41e880d5138e275459f87a50f1a2c3c6708b4693ab0be462a87990f0e33845a149c785f22adc55987810f2e2aec6708aa2850705c417c828310bf233433cc4c9097e18ac33a43d1a3660ba485e428385f20bbc0b88283066623dc42f873706f227843778823138e114455742838506313c17c82ef02e219e423883d123420f242288a7887a30bbc17c89c708a20f424e3c471234119e623882d7138e34f45f38a071436313c3c68a2311ee280c1e491a0850705c417782f919f60a0a22eca35053a2a0a141c45d05060a4c2c8c0eb24750a0e26485f9097e19e494382830442195c238802501aa27542c88a2788a246822c8caaf14a228ac55385911555275623b84730c46503491c944a88bb17e426484bf0ce905c6177846108ba2f9c177847105a245bc01789d508ba2f9c1fb84c7081a0624156839f05de11c40128473235a) (q (ReplayFast.packedGroup 6 0x8044b54283829a50843a6427d810a004c0c684bf003a00bc2a68547024e05343a6942104f904861f3851e810b0be40428120820b131c01781890e360612042c105010a0a0c009818d02e212fc00e834f2ae202f21a7c02f00260634263817104ea062413e428382e2004c0c6814f05f212fc238801d0ebe10541a680d9017a0d7c3c68a0681b30cc437d8af1097e11c400e8415069a02f41af8a22810b0a0c009818d003a00bc09686f9029e05c417c875907ce1cc406c808515450a0e009818d02e2131c25f8471003a00bc3af8991017a10140c482828333063425f8471003a0d0405e82c908e206648a3429f88e2063425f801d068202f4164910a84eb1bec39b84010eb5041617c8013029e2acc082818d02e212fc238801d08ea1d7c14f86f90a3e0f9c20a834d017a09d214fc1710ebe0be4009814f156604140c684c7097e11c400e802f1666208c95192390df60614096829f0682101405e429f831a0074017812d08e20634263802f0312536a082c105161502e605c87a70f222c4a129c031003a26f4129427586be286a115c105107a2c22082c7a70f4a2cca06cc0d916261e3458540d98f4a1e4c5a140b996761e4c58440858f162aea009c7eb029e05c417c8031003a004c0428ab70ebe105c20c80b90496094c37b862b0eb224f455740b9829e021455b81710ebe1064503841714a212fc238801d2db60d7c55380b9045a197a042c47105f205c40428663076629dc0a78275047e2a9c08289df045608a406c41058c522abc5558a970f36133206cca0708262942042c2f90e8a053c46682f902e20ecc2388a770e8a053c2338475004a2abc3cd8aa30a822a7c06c8413069e0ffc1a6854d140e147c53c894f11fe198454d8a971fda4494249848f010a15e4082829e81b3053c54b8031003a18bc24882510c522aaa009c7eb02e20be4238801314ee03642098275078e0b0c95043c788e20be40b8866307661e7c3ce823f16122c64534854115f208ac1e389f28cc71d2c8c443c78c522b2c2488b26876711c4239874b23d1036617c879d02e2036413a823f142e2c644ba8663128229a213ac2f90e8a04860a788cc81b311c417c817114ee1e7c3ce8745029e00c400e80d92c062b2c4668471004a11cc31289f316122c9c2a6854112c623fc57c80872531036623882f902e20a3495040138fd6053c0b882f90062007409082750ebe105c20c801304a61bdc1d98758802705c43af841905f211c4009835f078d004e0b8875f08320be425f801d017206ec0dc83c708e211cc32f82b323d245648928215008a46c400980d921b1197e23880e722dd0f1e50d87a3142d09d6090814f048b233417c422788ee11c4113822914e22c7c37f860882431fac444827502420914209937c848b048417c8471003a00bc2398a71048a18a459b8b2b15a21e9c587854d0a8e15044b5888d15de2bfc0868491224109165388171047e2c7c37589fb0456091417c854d125d0916238847512d6091429e86f30a3e2bfc08181370cf219fa122c96b08e200740178aef111a29f211fc47708e2261a090c2f908ee11c400e8475004a0484122862b0de229c44fd83af166e4a9c3d38a8f161e0f1c2a6867901363f741618fd08243088458f812114e21bac11f8b0f0a8e2bbc2a6896b068620fc447854110ae2bfa11fc2f90f4e2cda090c413047e1d3448c89fb020604844b5838d15de1ba432f8205161d197e4b585410cf20cf457f4275911205c42388031003a287c4a18275163e093c1468b370cbe46c213ac22105f211dc23a862b0c4a1bc44fd8b2b075e2cdc1c6825b0e124a9c3d38275151e2c3c40e832b085215342a087fd12d604dc57f49439112287c3f5817108ee11c44ba8943130f1bc4304497588e24df40a681bb06bd250e4448b1f143e1fac0b882f908e229c41ed822d2312250c8bd48898fd605c417c875f0dde105c20c891b11121e4458c8791082e29a43c88417083200c400e86ef1236094c4a08a17128712fc238801d08e60d7c11681b9017246148a0856314ce45bc44d80d92466336c857494188e246241168a1691131fac0b8875f082e1064018801d0dde246c12987590e6211c45118a7511122c8c32f8942923711dc23886090c5655fa444c6ef02e21d643988b3a8fd7053c0b882f9131a1fac4d488890f3e1e4c4d789b311971bbc9514889829e263417c8889123626ba444c889130e1fac4d486f5029e26340b882f9254626cc3c889a49113266c3f589a9029e26340b882f9099212fc238801d08ea00bc19c8889128204944ba89af0ebe1bbc28f8759254626544f887371366043420d8791224a43dc15685630b12228c31f88ca92eb053c4c682f912371e744d248898fd615344d447eb829e263417c87a313491ef65998b3b0f022cda1f9c6250d490d1637995aa862b1e6c4cd430babae46c2147c547024d09f62388340829f05c41a2814f04fa25d450b8471051e0c6c1468cff06bd0a3e50b8471144e285c2638471006200bc1fa8409031202dc4d2835f19da0d0213ec14f068a05c425f8471003a09f450b828f147e0bbc05c831b13e60c2c1cb845f08720a74543430b942e11c44e38a69044e462415b917a851f053c1a28313126509f60a789750689053e0b8814f0ebe09f40a7834502e20be42638471003a00bc4f6840f07f6) (ReplayFast.packedGroup 6 0x117621e81410fe5106e23b8475066248921ffc36b2a8505c60b88109156d09f6084827d168d0d3e3a89060844f08841134045808a0d3a1fcc4cb0bcd0cfeb04833e810b16dc04243f58de2246a004c19100110fce01e94d887c711d42b443dd871a560a123c46b048d0e261c491c887af0f8c694429f889a0a7a1e3c7911b7d0ece0218480875f17fc53f41098e8a04221c9c2b71da50d8e3d996aa82f748c40bd434f85763a521a2c03f2ca50d062348f30867f017430243158f662a6214fd3992db109ee38896dc84a713942b2424588d6588a09ac1ab27fd042617c81350212244a0ccc1892941042609a819904fa05c417c847708e6091421f8253159e0a7c231839f07422eac4b380870212567c5214109826a066417c827d048a10fc231839714da0e844b38171073e2eac1c18461078a096419f827b1292207caac897f021226a214fc13504a6066425f829f062a27da14fc13504a62ccc17c827d048a066426484bf04de0a7c3b183410632251c33d8661068a0d8c21f873d07860fe4082434591ee3f8c1eb8a8a868304d449a429f88ee11ccacf425383320be413e8135048a10fc0b8847708e61b6c3ca8acb04a60a7c22f83c5068a27cc1c983412b3e1d8a1a0c2f912660c644a3833f053a29a41a08a86868b066412984bf062b0c6c278429f88ee11cc1d08c5d12c624c412c825b0ec6486c593425385f21e540cc827d026a091421f817108c2118c1e283a1072e31744b18a69258e1cbc4a488f3081a25fc4908109821225e2122cb430f2a2cea0a6c6bf0a3d04d609a854703320e8c386827d0026053449c845f06de10fc4f086f104e908a634289ef13b208b44e8414d826a151c0cc827d0026053414f811b04ea2bcc53a862b0c4a15042a689ff165e2c0c4b78387069d05361e281350a8e06641d1870d002610fc95a817319260c540a680b719fe02cca2e871704a608fc122414d833204d41d192b5062a1c340098173192610fc1e284c9097e13c4070871706321df41f98547002600c400e802f049e08a4a2e814d0a9a049a114c01d0062093c1144245868a0ebc23d8a0b145e278c1228a5484530d141d7847b1596282c07c89e30cba08a482643af946e27bc509824514c50d164f38a33141a091452c43158a8e004c315831b125a249423d8926826b06641d1827d05f200c400e8025005e0ebc95a813506360eca09ac135068a0be40cc827d075e0e8c21f845f256a1c340098173192604d42a586f3062a0f7423b83c5003a00bc23981251716246c31885bf2436256c1c4885e862b11d423b86f3254e11cc20395ab078e0d3411f8631243616fc22e413585f221140cc83a304fa0ebc95a870d087e117c0098173192600c41fa823f058618ac67682530de2131c23b8475005e4a9c09a8189016e528418a89a487eb004c17c80d90f36043e0878ada87bb297c3cd8a68848b0e1c19f4199848a05c400982f9155e1e6c55185470a82153454d8a9f129e2a5c23d84f9026e2a9c31586250c5e277c555852b0722096c0cc8894878f28443cd8a16876724cc3cd8928875f2cec3cd8b1286131d3c646427d85f21d9413e83090f790d8e14e8a8a86830e5c21c83f508bd0c263c48783167d09f63b282f904fa0c242a38341053e0d8c53880130a82153457f8ad112d611ec1c48b1f0c5618944fd834f16550a7e2a38331053d0d8e17c87830612151c1a0801314d215042a68af91596258c06c83890c5618944f98b27069f021c24886d286832bbc3c18ae686130c243c1878516110c2659b878f161d0b265618547157d0a7e38684c9098e0074017854d0dea27843a1843907ea5174093874c84fb05c413e82f882e30be40b88765075d05c617c844d119a05c45a382f908ee11d414f862b0de218944fd92a716560c241c6825b151e1c242a0854d065610a457f896b026e1ff440e867904f50a7e0b88b1f00260a7c5878ad108f6151c577429f82e22c7c0098ad108f62bbc2a5820512d505c617c830902e2151c16482f90f3a0a7c00942c985f21e7423b84750c561bc4312854d075e2b9c4f98963164e1504953838d0e12096c57c8a8709f204dc195842906c6225c295849115950a7e06c8aca84eb2b54591847b15e50666410958682e30be422688cc829f112c910410f88f62c1206ccb1908f62b9a009c2f9021e004c14f408581722aec3c78aae80270214377827501b2004c0c6814f02e2132425f84710ebe1d644f8873708360d041648199221509d606c80850026063400e802f076503660428013031a053c0b882f9098e12fc238801d005e0d3c13a81890ebe105405e834101b20d341af828f140e1e4c508428f803a00bc2a6828e869f0be4087829f875e043c0a782f9157609f655b8783155d043e0428013031a053c263847708ea00bc14f810f156e0d3c37a92a7031209f42c08aa287675634096434f829e0a7c0878ab7010a004c0c6817105f211dc238847514ee107c95386f31b210a7e04281711195043e042801305f20d3c2a5810f0f3a160c573410f8026063400e83b3005e02141a7854b025a11c45388aef07ba043c88b857f161e041414f434f869e004c0c683b3003a00bc092817105f211c43ce83c7224a29a40848962878f1d2c17c434f869e004a1d9c0850026063417c84c708ee11d401786f5254e062413e8308869f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c1ca1d934485030a2c06e82c70bf2509c18f8281248d0d661578b3486ab034c03a844b03d90d0ea40847c865b548c8c0911c8657143c2c34329a4fe2ca2183c295117d0be644f87ef02290b269bf8da2853b1c44b4a428f855e52d213ec43f289d09e69cf8dda84eb0854159863f106a4872135c1b315790996361857284531564114855684830cb419787a8847f1c041cc835884731fbcaf4422b83b2139c9a641f7a88207fc0fd81f717b108a637e8a48844f0a94a96945526b2189c29f960a8387158c4cb4171807a120a0a7c1930725050600980fd00a622d40c2844303e219c40a0814926620d5409241198f0e1e345e541158232000c08a413b80d2138c9b88003269d04de29082a4824319c46e881f0821b0e6412092a4821311ec0474105871a386a06cc01304ca09ac01940b7802629bca2283bc810b07b46ed4031978200aa017c5ab14dd00962ad9648803b06a43e34013802600940b893fb003a151c018401d889a0094017843f003a021405b810508c6118417c8109143e0e5c1cf8bab078a235205bc01d004a117a042c01d004a387c18d8313063203640848085167d0076012802f0e1e04244b681732d8a20a470f8319143e036418d89fb044e0c4c5238aef12d600741c89583103e25fc1a18a710dea10244f080b7027626ba06cce1f099212fc18c867a810b27ec5778a47143e089c47c402f804a09f200ec01d005e2672012c031029e1bbc01292a304ea131c25f802f09da1d7ca8a8239051e0fd40c48120804b1bbc0a792a304ea053c264801d004a11cc17c80850a9a151c2a0810d01b21894315823f0d46026c11081c3026e277c4a78aaf153e2aac0438683106104de383879104562a1c4b18af9164e27cc195813683872aec5498b0312de27fc597822b06561c2c09bc087071e04dc12d87bb04f1053e70f84c9289600c438686ef04ea0be42a3817315e22f5c0a7836906ce0e741d183a701b2189433986a30452065c18e80e1060d053e70f944b00621c340b98bd70a8e153400e802f03860a3c230814f0256039c0e241c3a896387c018870d02e62f5c3778af10a8e0be413a854d003a00bc06c86730bf233cc0958229032e039c0e286d5038509d6199873704e90a460ca90f284eb1c3437789e084530f2453c83db149907d63778758825b106490a412185f200c409080850a8e0362090c0310dde043425f801d005e103c05e8121025a07d206cc10d1aa203643c88274838726944c687911365053e01784c70e1a1bbc23b84750dae1cdc0c48bd71c3e0e8c2308717016e530c546897d13020a744c4413b899212fca5089f10da90486238801d08ea00bc2a58492821f06e499740b9851a1822018c10f0172387c23b8471003a009417c827d0dee27040b9803106360e141cf846308c20de421e8411081e2f5c06a953d05261822018c0b902e6043c17c8e1f138209f426484730f6600c423083130d4e4bb418a40318dee11dc2388031003a103c2058bd712a9043e08780b9097e13b4238801d08ea00bc17c827d13821be40e1851f0a9210443dc410f89f2043405c82750652036205cc13b017218dc70f8171021e10fc18d8462821f05c41cf8636817304ec38784c9097e11c423a8731052202e408786f919c61d741f3851e821f0be4087813b021a03643d184f88173043c22680b905f1043e3878731052204ec086814f021e298c528847b14b2048411482f882431be43878731052211c423a883702410a4623b8475099908a653487a114bd053e09d84f902e6123a087c731027604340b9848f01b2354421f82f90f42043ca34814e83eb528416441c39c3e132425f94c3126d053e70f83390aaa532492783c5081e0c6c11489768277159420d845f02e2387c21f8109167e0e2c0e18a8f0276530c4e78a1f1a32124209dc109087e0ce426484bf078a041433d81f515ea053c09d89cc83eb11c4485957f05220a34231413b8716132423b858f0b4a2bfc09d89771082088457786fd2b25070e084847708ea1cf4953877b0e3651a437e858f139a2bfc0e18aee820b042470f843f063255649278915135e04144b581f51212273222fc91305f1106e0848a7102e20e5c21f870f08361cf4547847708e60be42a9921b0ec6117c203829d1291154e1cb8e1f08c60c6c31a4491a58e27ea164c99508f6267a12ec1410aad04360868ac305921244565817304b9124656a810d15861244565425d95e20be437787a1159d0436565825d159e043456a83298f120be2086cacb021a09745678e1f05f21e8c54b831b073e4ad212ec25d15aa04242a98ad084bb04343148ac70e120e9c5658e1f02122b442a6895305f218ac2a08791158a2b0454b813706360e141478463145e2954213825d0d1e0ca43fb410d821a0b260848ad0821b15a45678acb0b6e387c264801d005e15344a982f90a8e0b242a98ad50f222a5c1d1828f0e2e264c52a812b0d4e28bc53d810d0d0e444c14e83191415154e37785528ad31c5431b8acb05f204243c48ad115aa159637b855382e62bc227ccaeb159e11ec58e43e791e20f9a266c3310df61b5a1edc3db140510a63868552845710b42148a92817308ac5518ab30f422aba042c08501722a8a249c1250a3d12463c782f8891f1be4578428f899212fc2058ac928ee0a3c23092c90471119e72882af209d) (ReplayFast.packedGroup 6 0x4eaa4ffc4df15f5216642c895093f7157415c85bb036527e60e58f8893e7013c4f949f788863794ae349f3852656124f8c443171127be1b9837100fe10224f6c8632bc9279e284877290bf00dc42f4603a25e03f48b0426b908e234434941b38366180c13549e380d24caa4f0c55d035216eca7249df806e4b2a022c1ad0089276698e849c93a31a942238a40939f130c3a649cd85c2269a4e4d3e323811826326864f0c1124b602d85f71f421bc6388870d0c590d6e1ad85ef0de1119e2338e5120d10f9649683e51ad1271e6928f428feb065419587f525ed270e0d4948d24e61f8a4e0c1d31e3e4d6c3de49bda36a3da24d9c7cd29191a6e27281d305d21a6c06447178e2e10ec52e49b1a38e1ddc39d83c891332264229884a935f22540d392ba931b1d3c4c649a9adc649cc317426584ca0f223c5cd030f1a33921ebd67f07ae1e2c3d287931b751e2e1eb967f1aee1e2c6b9496587a625924d2c5310941267e6c28d590f22362a4cecd5b1b261e346cb422f990608bc635499b9b26365c3c08d94928f356c3cf8d94924324845f680a507911d1e2b087468dd71baca1e4467878a119a370c6e11335141600c850492871e6c4a3492d8f3a250a387c70f1259265e1b88996926f194c49b4429885236823f8c5e90fe11eb60238dd68d3f016434f432f865e1eb2385c70b2499266e0ad8df485570acc155499786f62bb238ac715217526562748f068fd70df44ca40298526013c00f80290fd609424cac37905fa0a724c9c6290e990b2632582c8931b06cc94449898a2e4c224c3c4dd22a90e5e3bd84410d51026e02794a701360e5c51645058a0a051a49ac935174d051e0a38538925f263c49747038eae1c0a4c0c98121ae07248ab498183a6072c851495592aa26043ce87a3179526065cb87951731254e3cd895292fb34944b2497994321e143cb8cce92eb2d945ae879f16ad25be5b88b6492d72f145e48781178d259e6d78dad0f0e35924b2d35727e60e024b1c10b07e9256e00c95f0926324c44ad87a30f222f324adcbc50f1a2f224aacbc7178a1e645ca49538f421e9c6bc494f9b321e846ca49499a5e25246d887a31ad125263ce879b0f2a359a4a3c7a70f1e35f24a1c7830f3635aa08cceed023259cc5cb494196ee2de45ba493d9a3e347469047ab94321eac6614939889602da49bc56b273524d65d28781175124ce28e81288e27077c62c43df9a464c4c6d887871acd0f4e3898dde879b0f344e48d52879b0f341ef83d31a8d0f3669583cd1a6124c65ca8b970f122e6a497cdcf05fa1a9a223c44b088e1a9a496c6f9255924a6720818487ab0f5461e8c2d185d13ee63187a318e90f5eb3f92911b561e346b243cf925232041eb8d37079e35321e3d39909f64a3c1e387951af5249e17a892692531134b1c8c80924f503421f831c8873249c1b3843914621092493c42308420e5c5184925834a208a490c741077d246e0ab80612d992466325861920c9244e47b8b01077d243e03e874c918b231465a4909832e0cec84748f180a606d4acd48d58896513a466c5d7283923166628787198d22fe3cf8cb6916b1d3c09a8451038e3f141f7489583a6069c3de488fab4a3f1a0bfc17f285d223629085989113257403d9357050a1c8caff485f80c2007242bcb7f019d211697891ac9083203440588032466527241fc0732abd20f6026875a906f02cc60e48358c8e4522418c5bf039251fa3f1c50f0fc62872414c0411ba608dc2848a6090472c6c450832a903f143c462470185ae19da1adc0510a2a370211cc4d906b61c043008ce8808b0cec5af804504721f3a40ecf6f01f23e423fbc2b12c9908be3c68c86822f143c19d822f022d1fae47f929d27451f8eaa9858c8f8f1f8c44c47bd8b7a4ec20ecc19f00d2138c0ec47bb8e3e15523dcc5410c591df695f85ae8e8f16fc3a38588893722e424d43298c3658ca0ecc3b103b20ca20a6c6cf02991d8e28183c88eb7029407e80328e9b4334352426587ea09943ae4743814a4ef41e4473787ea1d72384c0d90d491c1e01e940109011bf638f86368deb4bd44a8462381b2188a379c76f025d131e2b084c68de313644fc46ef88963162374c7cb2aad1b4e83586a48d1f1d148cf4685867606b408a4683a4e23f2a33fd42f0f9611ac428467981fa04aa336c6390791198e3ce82108cbf1f2c4a84649875a03b4b5f462f83660fc2304d2d52b6918169ee91c48bff1f041f945e793fa0f222d5cafb10c116962ad83c88b07118427c8b908b032b5c9d6457f842600ca2b9c44307010cb6146832c8ad3158c2664565a79e519a2a9c4611ab213e60158451032d136e2ae824489a318fc15b83dc84eb003474b4241848209d21eec75100ae136ca2984890a12175c5548f16871b0e343dd83dc899b1d444e144958e121c2c24a43e781fa110c1f344c9a96226c2263c649108d12fe201831c89270064a0944918356309a247c1ab1e31035e02580d7255511f60d581951f6111de17a831f0646115c16e447587ea15ca009c0130cd911ce009890e84c7004c13141478026051a09fc013027d11c60098fda88bf004c9a3423d802608f220dc0132b291026009896487eb004ca3243e78026419a1edc01324b50f2600984d08067004c01942eb8ada0bac5d9439d85a253d21ccc86307650e4e16385f9219e)) (q (ReplayFast.packedGroup 6 0x3e7456994470f961424ad88fa70a6617049ea94d30aa201eca78488fa7c62cac51692171646223a599c801230d2cae51680bf27c62cac5978f7a965728b49f180bf16562cbc7c04b2b965628b49f180bf165f474c31084d70142186490c95a509da1504aff84f705fa02dc3544b2b945a4f8c7ba8f710bc22c6c43392710a1e0694593d3df1f0928b651693e3164e3f42594cfa9165256947fd4b298aba45e42dc9002964f56947cf8b231fa9228645093de964756c45a24a2d9d1e2b54516492f88d22c545a2427d84fa24ba58fc4e7100d2c76271846b108618e498f47058d865a6a36dc6db0f021c1258cc4d309da18645554b13a2be47fc502819d0e964a22587c63f25b12c2ea7b84cb1db92c263108619267a494431643438ac60d0a582c74b174d243e30c890f12b92c0e9f189cf81d618644ae84f100fa273a580c0c90f95191e323908895ff2bd40e04af981d62d5257ac4d50c962db420c8674859b0b34a26447588ea0f22579c4e710be3fda489d6c723f9048632584d5014a0f242b8845f01fa06d448981208193139c91988850192167c170876528190486a3984470241238632594af09aa0b2c4708abf116a1bdc9fe4af18a124d62577c195035240fa323d16b2416191c8fc4aed8392074c8b347758eea130c275844722892bae8b2813b23f52ba609d915893e306dc026969313e2236a22ed3d31ebd101e31f8a9887ef06d407e840707ee049422e947295cf452c173910e94fb0b0c53e4ad192e24f7a1acd35d27e905960b283588de7194c37944bfa57a02b224fd13515a2466223bc5eb0bf659ea0b2c28b01d248f466684f100e201bc0b284c30ee10d66074829719de11dc24f42eb830a062c17584be82a707240a9880d06b12b8e149944b13e615347684adfa1e6191c8874adb8352544a09bc13720ad2b66002911084eb018413a4ad582e637a2569d48d12a23e8a568c1110181292e01b80610bda4d2c3ec81910f9a2d6c8a047d789d21f5c1708a4a800b0ba47e782b9000a562caab4acf9c8224024d7c9af1fbd2b2e7f9934f1f6d285e1658a1694b328bc8c8475b856229622f9c5f32a1904fe052813f0eb523f62b688fd2a4d2b269ae85ec93a303a4747828b009e2742563c8a109052b1629388e08e4f1e0c3934a99a8321f64a0f49d1a4aa2a646664665834a18ec355874b27be228c44f891f0fde5abc332822d022906c614e89d0808f06c40234a33ab4a28ca4fbc1b713ed24862748920828306d40a04ac38082592a38bc3130e2d1fd62b187f495830ac48b945b5ab4a16d255fc4cb20c914160749490804f009c282499786d2265a45ac4d528a1141e2b7850688e31354238445f89aa117a120d2790481045e0d588b4808f011c08b42299a8608a20a0c0a502810f8623483e08fe31fc4680474389b21d0a3d6c50f0f592af61fa8758827f04fc03f4abb898213b255bd10f293e46fa559c5271a0124f61ef8dd512792a9e4b88f4094233fec7ff82bf0d562842342c245210d09d62748aa682230aec5af87d30f9e20643f78685176209d4020811094b329647e44aaf8392452a140c0e905012aae25295c127212a9e174925d25352a8e0b98e26879f0f1c1e7911e953f074c0e4903a95370a5c0749389013a2a6627a80710a9a0c524eac9d50b6123a617488e910c127564ea85ae952f175c492902c95271c8c18a415f8a6a07740af4a8fa8f24d9a545ca1d226927264e491b6950f44540cb4a7d94fa0c92541c55d124929fe4e28a6686b30724b2e428f86b2478c1474a7d88b2342a53dcf41005529e62b683c886af0b441ab4a778ece41d253ad3df200929c631f959894db097c6ed4a69a36a2d124fcc9f91f6e07247c94a638c7e2bec5a040b580a602840da954b016a13040a04a618296532a0f2c63f03c9297e4e28563280a506252ec2b1042a4b7ca5f4a4d838e1a720cdca4d03351316262900094b30b047e04a55a4be51d20bac193039205d4a0f4a5183924d749254a4da4823d32525cbf917d21a1c5fb4a49857e0b048be4441801e502a1dfc441077d291e28492e294772ba424241e5832a158c15b81e48d831b0495440318fb2271401841538f9a200c0a9942e93f3074c4fc44c59f9219142624921a4660ba4ab188508e8307240e1473f8e7e1d02300c4d90c0228ea1dfc3bf0e7e2482521c80f2a65290636a81c516c928fe2a48c5294774ca43a149c1a54e59ea0d9c2c103651336161962683cb079426645019a4a186428088bb1111019e0d589c100cd28d6ad28a348a6f01e429b853310ad28de2ae91cc946b3494519c61912ba222401082f5072e22ec35484cb29b907961d881e48b6b4f54299856d004216d49e7818a945f01049cb9524945b0a341b147418e820f22515c049272527de4fb88da944f15b4b5e4a2395f61f2cab04045807e011250fc74b1035286e8dd85a122e106b62b1819d293251c2088c33b035a044250cd4f710c1285e3aa867a942753f458d4a11835e1d2c59283450fa212ecb514a0d869a0b62505c75f07761d6212bc2570df25a6a503c29326d924ce1a88932940b158c2ae915e8c7b1f84065444f940a552221bc86127ed019e27385bb0aba5414033889b0c764732033c1d30aba54140d5889b114a48cc44291cd10224d4c03280c90b3e18f4106806728c610dc2274a03855a) (q (ReplayFast.packedGroup 6 0x4f8c82b4529a3a637647bf8b231ef90a86032923b00d20a8429480e5164d14a6287806926564162150c0e901ce223c7bf406585421bac03291250a5241c4030891b23de17042ed923324621b4c42691e922b21a740e391f712a216fcae887d08bb7197c83845298dd6019489282a109ae246c54291ee80cb0a8403286eb0a52409401b85db2b4a276489045299a5a176a032c2a10dd6176c294803900c256940d480a90f961f3c3e892330da60f049388f271e4623b48f681572c9212b42df8089096621f4512894d2a22019422993748a5314a41508b470bb514a62ed852905421bac0ab85db0b82389c714803900c2569489d8a8520da13043ba899109c61b4c83a93250e96230c3e0880b113616fc81b80890412299c0ee826f038e12ec19491450b62175c3b7852f0cd60d7c2ea951c8bb71bac2ed91230dd6139c150885f0fcb40948e9910a8e331cb401545db85421bac4e682a10dd62d7c01c81a901521f2c91987d124e2203c3e787ef078221b491887d3123e01840ab8849109a0b140448f2b1e523cb48ab826f1466479c2718af72a22019417082590bb613b426186a50c1612748f985bf27be084444c87188bb73cac2db821123e6113422884532c921d2c9ef8747063a03043f284bb0abe144415682c3115a19ac2ed918696bf0a84375885916b7474c4e6c91b235d216648d906e8dd7273442c82a1017e1bacad28a85225a135c255902b01f24442585c5d504aa1bf637e86d68dd7273442c82a116b62c2c01e8061010202fc5a095a501f212ac901815712a2143c50e84310b7e1f2c3e79179144a48cc1e084b308a2253404482590dd52d6e69689cc9617055c2e095a5161641e24e6c85905422734899855d2b5a148490c887522592736150885916be2d6c5af8081017e2dc4075895125fa13c427a87cb0956130c2db923322f212cc2ae894d139a47ea5b8c0bf01f212ac0b9850f123647ec7a78a33276a45925afd1d3123646fa5adc8590542246c83f4b2b895644324a5c2b926c121664a58859054202fc595803d010256945a080f9095644c40d4942f0e9616fc3e8927127be11ec15c8606965721644a582a10b8200f4ad28a8509ae384c81384ab0da61bcc585886102a249b423f901f0a12175421448a1914211fa4a5c2a11656216489d8a850eea13042e084c92b4a020405f8b4101f205cc255850f12a228740d794470fa2175c93893df232a4ed4146916303ba0ca631b83290c6107760ee95968cc7068431f82b9129619ac3cd866296572cac42c82a1168f020405f8b41a2762a1426b80ea965721641508d2d0a1e5694595907d02ae06943a585bf27be227444f84510fde2194831811516364fdc19c85d720920b0ca6b4b2b89561b4c9e04b0b89560fcc58587c090b32cac42c82a1017e2c74814910f1d2600f407c84ab285e44ac3e88a3524e243e489b85632c912c768e9910e90eb139c01e84ab163a1f0443094ab090209bc2eb86310c16126464e8874967712ac0974b378c160c9a595c2a1166e2cac03089510fa249c43e783c125fa12ac50e85d70a1e06bc01e815727be0224137933d23fd2cde1508b2b166a143c04080bf20b2135c0ab93c7034a4ed427691b7229600ac2db8b2f2d061d2c27c889c966b05cc28791d3278e4ed483b8a35207517fe76e85fe9657246c150492f93fa17f4316485985421dc6234855d09ce506c78f42a185421dc44978fa31fd221647f58d2d16763dea4eccb35285d21661508771125e3fa47d18fd109c611ac7f6855d23a621647bd492f8ee20a844978fa91fea27646968f81035e2caa4ecc771125e3fec7eb8771054224bc7fa80691f52474c4248f80925f24bc3b882a113b23e944a881a10fa249c428793df1ff127664ec8b41125d2cae36991d493b324bc3b882a113b23e9459b8ff293b301a4271804313b200747d349d980d225440d088490fa249c428793df1ffd24be4978d2d13b124be497877105423f4c49787711f3e24bc3b88b279faa143c4f149d9925e1dc47bb492f8ee20a848e98f7d1ee224bc7bf86d3034a143c44d8b26925f18fc49747718ee20a844ec8b2b235a2d1c59d910a968f01a45a2d10b109246ba5a1c63f0aba2c54015889b14cd2cfe230875f18dd2caeace9054962f148458b49d9854227645958771167e4432395c4e703a616ec2ae872b282d2cfe59f8b41966a523259fc04300d2138c00e910e9677254459ac6d30f952cae15089d90ee22cd459591b8966f143cb634b3593b21dc459589510f961b4c0348849237d1b4e2e08a850982130c3694b2b92a21f4493881a11653143c8de4b25813a0c8c0a8966493b30a84ace877120421dc482d877113b129c60d2850f16362494433855d24e24f7c84146d380d2138c919886d27ea2bdc0e382e10da5276623489d9227629c24ecc46913b22a14538d05909ce29c24ecd05709d6130c4ec45818526013c31886370c361c8c2c049d980d2143c99581a508d2416431f89d9145b226c8de49d980d2138c919886d246a2bdc29089d88ee303a4b3a84f509860d7414b809f02d6058c2a695df0ee1223e287932a906f20dc64842a1945a2cac9f1888f1fda3e8c7e182bf035e2c943e587d124e248cc5698feb0b824f54542805f0982260c7f881c705425922569c72d1fe1223e9f18b2b165228b459593e3111e) (ReplayFast.packedGroup 6 0x64c097808100ca02fc09f91d309ae13b423084f90ebe16dc1b080c1065a07ac21b9165241207241848c9a886f1d445578c9a865b135c2768053036a504490f832d028205a42a685490ade52c455f8571147a186c30986d727de4d948e7931a86c31d7c27c846100a602fc27381d31e3e1f743f0880f041e08340a8818d243e0cb40f591a31936326432c87e2865b014c07e941102824cc4a58827d886e2afa09fc06500a6020405f81bb04fa474c26b921f19ea1fac597813f155e11f48db427d80ca020405f81d323a6135c67a8b2f0ee211f48dc413f8142014c4f781bb01fa0eec0a0856f157e186c30993b30dae04fc998419384fa04bc032819320b204bc78f87e109ce020405f806504fa064c075875f0b06118427c95ad0fc612ac5cc8b950a42196490c907883270cb41b080c12076064c54f80bf03d641fc0e087510ebe308a1b0c32d02e600f451a9077095641fc0608751035638c40b9863f056e2204b16904b0bae1754146863721061d7c391871f08a231dc6ae8e4106c111f625584e3007a17b4a048cdf0fb6175c1378871166e18c2196c0bf065a07ac78f87dd1076203c3ec89c50fc2074c2738681151a0704610855d0b761f8c790859f041a1e0c394842d0ed50cb678f87dd10761f6c43887e10fb2074c273817308d228d42ae85bb0fc6167c31c876508fa1a8a13ec065025e0cb454f827d20fe40ec7178e310fca1f6462f8cdb05c241dc4d389ab243213b45b4895d0a8614c401080150ea627f23f2c9c51e8e420a13ec32d153e04bc78f87e109ce09f431c87e388d22cb213ecf1f0fba20ec3ec84e708d256b42ae85bb0a42167c90c8765167609f2196c12f00ca02fc0db94110f7a1f8c82c907f00ca38c40db8a3320ee12ac76e8861065a49b482547e380ca04bc05f87bd1e3e1f7441d87db10e21f640e984e708d215742dd859f0eca1a8c30583270c3209f23dec1b72822132c46d844303e237941bf814b126626244fe447d8c160c9c13eccb120f104be097827d00ca02fc090959d0a4a11f48e98fd50142019429291d30a53192c26a83c90ab613e43ae41218a4a014c47882d3024109f609780650a5209f47bc8f7f035616ec2ae81d30192202c3de8f8484fb3dfc23487e31ee6159c0ca8f770b76139c26a864b05962efc13e47e39b8a192c26a80bf014a0eec1e4856f11c21642294d44b0b6e376403281670a511e665b692dd11691d76a2585b703a6032455646eb8ae203f4a0893311c821d742e586748a5313543258065017e41640f9802b03a615741e480c9157e202c44d8135032e14a40f59033032a162410687450f321e7433a8625194914a60b9804d0c9652bc07e81b7266210de3098e40825f04bcace91d31fae10dcace91d308d23f547d7819523a62d0a21bd59d23a63f5c03280bf23a656740da8053016a54f40a0855b09963f542738469196209f63ec88a90e5504be0978f7720b6416413e8469206606545a1427da0b64164032827d08d215742738afb2bc2065a13ec0fd02ce0134ae381b7024e142482c855d09ce11a457d8437208504be234812f1f023dfc2ae8bbd113609f47b98f471f0909f62ae84e71b8e05cc2348cb10fb228cca5c9352825f05cc0b280658dd609f4097852900ca5bbc89140658a52029c097899104fa0184097806509aa192c0ab87e31e5250c43e587d1246648c4407944b109a16dc8f991570422029422883c9018215bc2b888e1235d1f8e0ab80610cbe4d7a294c12f0fca09f4097885904fa04bc5ad427d80ca1354542812f00ca09f47d18dd9221509f613e812f00ca14a47f581d30aba22644a845298fc609f4032944b025e06a405389510f9614a49f191e68fc704bc13e803f0bfe01946ec8069025e2d122ffc06909c600747f542a18b7636d213ec12f00ca48ec13e80e523a63f4213ec065025e3dec6ec9054825f0194a7782a1025e029c0408065017e1644150812f04fa019432594af09aa05cc3f1948d0f963b742ff912a8fc70a84b77812f84fa04bc2edcb1d205104be13e82a100ca192c05f85db121e1f8c595812f221921d64598f20825f139c78f87dd1076192c097876521e616ecb0d47e3814a443432584d50792156c43a45db89ce09f4150806100ca192c8e98f1f03a616ec2ae952b0fb61f7429088711076167c3b286a30c160c9c90c902684fb0a8413e8065014e020405f85910c9652bc26a81730bb617fe88d84f08bb7176c0308951034221243e8944b24e2143c2db91ff09221f8c16580c08bb702fc19a427d80ca02fc91d85db01ce09f22edc0650542055c2ff85db0542246c59a82a08bff192c2ff42a185421baea77806485430a8403286eb10fa223a44cc5bb1601223e7d385bb03a61574580948c90fb01946ec8adf00ca512c32584d5014a0f242b8856f0ab616dc02180a70c9652bc26a81a9291a4a243e587450a5219d474985268dd70a843758f710542474c7cf46eb80ca3764ace90208d073fcc4778fb48cbf16dca2542a180ca135454282a08a5348cc2db84d50c96074ca0b80c905c2156ca0683c9014a2a0448342a18542019426a864b289616dc2878a1d12a206bc2eb86830fa10a8603282a1017e14a42ed827d8c96135405083c90ab6512c2db923b034a24942eb8b6d0cea0b54059827d07ea4b1427c8c648bb702fc032923b01d6)))) (q (q (ReplayFast.packedGroup 6 0x51bc3e5923304c620cc7fd42639e3e12ac8fd413d827a05cc05f826305df1ef4a57817484c7010c13182bf285e1f2c3e8923324e20bbc78f84ab231d0bbe72396491f99098e0218469297e1f2c3e8923324e2092c78f84ab23fe2814b24424b8352391c34184e31445086e91981a91c8e1624341874b09c601a4a0f8fbc82eb03f43de83bb036e05d41de86a31b9e184c9b2893312521b5c33894290a2e141a0bac3b9088e060a09ec1730086029c05f828d025e548c3d985d70216142424196c310d5042e161834d00b2092c10d895b13961a7c0b09365028a115cb5640c9831a142496640b58cae0b6482b9043095649ba033c06729de02d403380c900ca02fc08580a10a4a04848b68529235d042e13180b580ce03248e9906f016a41842ae81ab20ea11443ae40b58192019c03291d320de139c713864b295e135450b82cb16da22d483a85bb0dee0b2408585cb07921b5c72085170a0640dc0ca939d02a2059c5288f7a80cf02fc0ba8067027a0bba033c17501920bbc8d88067061202d2196c46109f220da05ad147235e2c7c0cb4067a3620c2403280bf016a03947748ee5235e3f440338196861302fc18481eb130201940dd91b124a6451c8d78fd1032a18fc030897328150c268d8806500a606ec90f80bf0282156c03281bb09ae494c67a80bf235e3f442738f1f0fb232c42358b2f23590bbe0ba8263819241520bac0c9017e474c83882632dea3dec030832d20c205d4064806523a641c41779047065a418415e82631c4e38a407e856d061241b4369880b109e045c83a432d8192098c8e996f51ef6018483880bf069e40dc196906d08d6138c203434f819201948e982ef208e098c7138e2920e215b418481b72b462c1c836835f075a071c9fa821514aa1f62177c0c904c6474cb7a8f7b00c241c405f843720c20bbc0bad037065a05d4271906c85df032403291d320e2098c21b82ef0c7e17047138e290ada0c240ee88fd069e41b40f186d304fe230c33585d7065110de064806523a618fcb7a8f7b00c217047138e29017e10a481b832d20da11ac2718a9888530164b0a80a501fa15b40db8f5f03ba4ce4221851d070205144fe870884c703248e9906f04c601948e9907120c2389ca82889b24663c7c0b28f7a84c7032403291d320de41c41319037086e3dec030863f085110de8e98e2702c9098e064806523a6098c823906f03a6139c83880bf0f7a0d7c2dd855d0c7e085421b8f7b00c23c7c91687dd05c220ec33e443781d227c2131c0c900ca474c83790710c7e098c81b82f11ef60184214c4e708824dc2131c0c900ca474c838863f20de02fc09790612a0a578c44d906d24663a3c78f8f7a825f571c7af89f70a922aea064c0c929de04ba0d8c5f1130d04be064812f04c606c2136c75f08c200ac27c8a6484c702fc09ecc6116810366a57813d07022b5c13180d924d609b21b0d3b71e8d06c609780c90362019405f8b4102ce013489d8a850eea1704264835d07b20a4c1b08493294e0704afc43d982ce013489d8a850eea130c2e084c907b20dac1bd8535294e264c2ab436180ca02fc5a08167009a44ec54287750986170426485d5052659641b0834d0926008c038922f04961d3420184190c4a24dc1ae8228836302fc03280c90ada04bc2e08b41150a44ec26481dd0eea06c40b983d982ce013455294a70e461c84b3741b1950a44ec3ba84c300ca02fc5a0856d0b8207748819659004601c40d84361852658042c041b18526013417e82db11fa27d4aed81b0825f474c097432d8b8213d427693d50eea130403d81e9193d0c262b685c12c2a14cc3df92110b5e1c8430f8a28825f03240978173061256941969079207a072423e432d950a44ec3ba84c30982170426480652c2a0d8425586f308fa0cb40e381c90bae1784acb8b0b20610d86ad284c92c2a41f481c85bf039206547a3889b114a48cc4088c5f04120b840a886a70d4a1dbc3098a9d08510c260648a8522761dd426095a50b821324097817303ba0a1419485d7065a0c2483c432d807a12ac3698dfe861301942e084c902e644ec54284c103ba1dd41428329027e175c26195a5007a0c2424088610da6516483e43098bae56940b984ab20fa16fc3a583092db641243a582b3055633f41d695a305b90c2626496150baa083c50586d7198a1dbc0438dcf26ca302a107c51d1ebe1d7c8e7413f8dee282a097c0c92b4a05cc032812f02ca3e047be8f730da63e1444d8f46825f5694032961501fa15b42e08a8502ca44ec26481dd0eea3e047be828506521b4c7c285d71186202c427874b025e3dd409f8f79057a045a09fd5a3075a0aaa097c5d70baa17f436b863f0776460c33540c980ca04bc09f830923a6192c26a80a1079202fc09081eb0a4a0204a858b2f08c22afc30d852509f203248db84ab155e325a064c52509f2512c2db864b09aa02841e4855b010202fc27381d31e3e032464b87dd101620ec107859f010e1d9464783d928190c2609f812f0c9652bc04080bf247603ac0b9911b03262a7c184847d20ed0c2654f80bf03d6512c2db8081247603ac2738f1f0fb21f6c3ee8871101e0c240e08a8d183e12ac831813520f90c2626a8469059622d4164860b064e40e45028195177d064e91d84d50c9652bc05283c90ade15c455f8ab30a4e184c18b86fc827f) (q (ReplayFast.packedGroup 6 0x3f41e485710ade2afc29386eb0cea1d8487a409389aa118403284f1017e019c05380eb02ce0134a778093019207ac0d481c1130213e460e40c989aa192ca5794ef00ce019405f80a508820f243e58571157e1e64a9f86ea812701a42718167009a135432594af014e03240d481c128de1f2c919886d15ee0b84a0686a50c16184c24e852101264a4c24983c92662049c39d940e8193135432594af29de02fc052844107921f2c55f946f031a1baa055c02509aa13c405f8067014e01fc07580ab108a019c05f806529de192ca5781750276451a055c02509aa53bc32580bf00ca019c053807f295e05d405583c9157e156c27880eb02ce010c06487d1285d032693881a909aa13b42db9383009a135432588b50cea175c31392cd0926279a055c4d509e203ac0b3864b253e0a1c3a6862716da2bfc33a84151bc1024e31486270aaa19d428b870e80ff009426a84ed0b6e53bc325806700ca02fc1d492c9032601fc0d4809313020d3c1dc84e30c1d024e0d4804328de1f2c91988850126281439580c1131a47fa049d233008601a476e9353159501fe26a864b295e53bc50b82cb16da22d455982c90a2e189c312892701b2155493b8762804b009489d8a850eea13042e0899900ce029c03280bf00fe0cdc19883730d8a042c0f485b101562d0402681670d1a1024092853d01260704b3780c9077502ae0d481731d5a02aa085c333017e5044a93818d038e04e4055d6f515aa05cc30784e31e4901fe012913b150a1dd42e084c900ca585405f807f01562d04026816707b2175414985810bfa529c36b89570ede2dba055c0bf00ca009403f913b150a1dd426184c10b822664264961500ce029c06c80ab01f614d4acb85af0aae15440e381490ede1c7c28486d70eb2175430986a507860c4418683130c62175c2e78123023e0f2c20e81a9208a184496691ca81b305840b49365028a2c82055d13b150a1dd426185c1099207a41428b6f06521dbc0559647045101fe89d8a850eea130c26085c11332132407e81dd00fe2d04026816707b2440c55280d906961184b2a407f8b822a1426081dd01fa44ec3ba84c313321324b7a8285065204fc05586350c36184c9b2807f0452242c3b7893700b208f45b7817d024902ae3918625044900960128139027a009403380a7017e02ac0f581a90382042c07584f509e22d545ac85b70986260410d82628217019c053813d015607040d480bf03d600943af810b15d6074c5438c228217019c05581a9004a0ae405687cb246602fc085898127ea46b2085c681021502ae09e802500ce029c03280bf01fa02ac0a380eb069e5a4c27884e30986059415c95570f9648cc57b93f505c2071cb5986a6828f01940338025027a02ac8d8813d004a019c15c806502ce02ac05280bf235a06ccaab87cb088219440a387eb061106ce033802500ca04f405591ad02ce03f42ea8293234e1ecc18487cb055102ae05380bf015606a47f1946f0f961f444079271036603ac278824b09863b74801862f1ff506ce0d98167246602941258af708820b843288147053a0c220d9c16701fa175414991a70f660c2412540ab80860ae405587d1101e1f4c42980fd086e06cc22384ec886f010c15c80ab0fa2203c3e9885301fa132c21b41478ca2059c02686c30a3a1c7caef8555043e051a0d9c5b7057203f405284470792156c0d98196888f130421b4441a95e21b491984e300d22bdc17086a50c16184c24e83090a4214743dd44378056045c0cb413d804a04e409e43bb9d5a0eea177c1b7282104f60328067004a04f405f82ef13020eee8d693f50fb21f34154c0a70616555a09ec0a7017e04f407584f509e216dc17784c303d6086c13182a915d5086e021948d0f961f44919927107762c4c78f821a87773b7410d413d8d0202fc177810b821620d44e4410b80d2138c021934f003a452a064c04d014e0d341498a070926175c09280c90d3d00960338065027a0ea41a784e3029e042c03384e302ca029c05f875f004a07ac0d481c11302308461186610c2105968f7885f1fd9009603280fd00ce138c0b28e99077226e43e89271101e1f4c429885f018247cc012811687733f0c02085fe82cb019c271814f00ca1754146820f05721ecc18486e8829f2b5442f8f288217019405f82ef00ce04f403283a9069e2ba405f898100ce01941d4834f014e05940a7850902150d3e8f396ef1fd1059627193f50fb21f34a248a4b1f85042e14687b30215053e0a796c723cd053e05f898100d24fd43ec87cd28623fac0d493b8827b019c053806502e6059409e80bf01f2053c0d48fe328de1f2c3e89233101e092c25593f503a63fea125d1fb112a480a0a7c75f017e03e41dc828d029e1ecc1a7414f835251bc3e987cb0f6a48cc918824b09563c7c8af814f0181092e0d4946f0f96010c234824a87730eec2558a49297e1f2c9198f1f23fe03041dc918e877711a43ad94bf0f9648cc44283bb162a101e31c872a87773f1c7ff80c1077306a42df85e108890d3e07e81730baa473c720834f09560ae423494bf0fa61f2c3e88853101e5aa48ff835f822e03021a7c2b9297e1f2c1848ff3135e3fe2184c86d246603f4271806927ea2bdc0e382e12cf61dec35386a913fa182c28b8b310a0d04f603380a700ca05cc0b280bf01f204f417782638352) (ReplayFast.packedGroup 6 0x25443e89271034206cc59491b8836708a44a887d124e211e401281a10a1e06cc1258a5927be511c8ca424ba402511c8c941b38a1e08a44a887d124e211e401281a1036648049ef9204836708a42878a1d0bae092c4a887cf0fde3a7443287cb24661f5401f89e908d23fd46f889db036617642ef855f0ac2495a125c0e923560a2ca62809d06722d82114c9510f9648cc11484e9049605f4a7791b713d20ba42d08ff3018e23648c7424b8452254449087ca847b0ba4a0b422992a21f44938957908f20094a77810323fa47045458f9b0bae3ff410dc0e9052e027c4b0963a838703a4a7d41b3895e11fa0bec2e90de905d62eb82b90cd5040628a810082d33b7c060416580ba17cc28a8a90829f06bc5db41498062400209ec55b0a363af209dc40307da06f2091c563048d043e27381d305423c7a086c2b314c5041610a8afb0f521924a3a4031806256a401240f18ac606a42df874b2c924a2444d800324624dba018c0f1035200c2078c025006203c49bc8105021a452c0e481c3221d0436082803101e2029c01280bf02920294012937909a651549ac85f70a12145428c810d226648247a78f4b0b7e27f42d2949a821b00949bc810d12a2443a086c02526b2142405284d30fa249c49ef8f591512043a082c03101e2009427396c70a124d645488035003a50bc0a787ca81e3009426984ed0b6e531c01880a726f202fc08281eb037a03c409e810d024604eca1887cb0fa248cc918880f24e205a40b290f882d3072477994071841059603080bf2a9221342fb8d4082773e9c3a08fb68247134c24480170275043626984ed0b6e4de408694310fa249c409185d70e963d1c30382bf2b8a450a09ed1690e8244da091c4d309da16dc02d848929f2005c0874105804a134c27685b700b6531c9bc80a501e2041409d8123028e44cc9048157144a04f4a1884870fa214242a3854924e205864b4858c827b44cc0ab802500ba465c088813d1fc5051e32594af0e8504f601a942f0fa2203c02e80190bae016c8998f4f232e055caa4941d042a0ac451281c704de48dc22682e10bd617ec18e8929080659ea091cdf702463fea09dc4d309da16dc02d848929f200d428485150a3250bc3e892710b0e156c1e4864b1e9e27f2082c02501e2029426984ed0b6e016c9bc810d28621f4c3e8891f101e49c40878a9129f201742eb84450572181c3a591371eb63d5c8cd81572a9250743338a2503a20734139827108ca0412087c5090a2a14642c393df0ab63d742f3410d89a613b42db94c71f4e3ffc4a8874b0fa249c49ef8509129653e2078c0252d8e04ec28487cb152200d4a1740aba9f2151c31b4031804a4de401880ab01e2069414840f1a3a65282055c031004a4de405580f12b3a04345738fd4821b0094ace816081e300949bc8031015602fc0f58a9f037a04340789058821b02fc57c40f1804a4d64284810c815702fc0f5802509a6531c8e984ed153e06f42db8c21015640ec81480f11efd02ae273855d027a05143ae80ab1e3e246c3ee901d205e20ec3c8961a81573e147b88f730f2237b2018c02526f202ac01881a50bb500c605f80ab031a50440129379034a06ac0a3816500ae494ca2988d30a121454018810f1fc63a2c300410f821e4442018cf9f00623c7a0b2c0bf031a5044a898147834a139c01294c723a61b5470a902f1ee23c7cad687d90a42051c0a2864b05961d0c5b64147938a15745e08cb10a1211ac5488b4b204d048e3258742815700949bc8123028e05940b4802528a6146428a937902ea514c28c851511a64bac05284d31e963d3c0554175804a234c2eb94530a12029426981751eb23d740554175804a16fc9ef88a3114a247c4088fd502ea13e41088157221d05d63a581b91406205a0b4c025017e05220b2c02526f2048c0a391d3099e05940c9907e82cb009426984ed0b6e048c9bc814723a63dfc8419029099e05940e3802521061d2c71880a509a605a428a851913fa09f41e441699c622a44a7c801900ba175c82582ab075a11da0b2c1572a922b2440684b314fd051e012814723a60586a298509259e4ee444d814fab6252b20a3c025017e051c0a4c0eb29e5051e052802509a6133c09e81450c964c54a57856f0ae2180447095b929f105167c0891b205504f62dd81d30276202c44d82090e5a40bc0ab8f84827748cc4428407146d048e01294c70246567482c4123804a4d6428494c72b3a04362dd855d2772161c034889b2b62415a055c9fd12be0f22033c1b924a501962738c9d0fc5009601295a5021a01948d78067021a019401280ab0b363f42032c10d004a01940918f290215048e0338025021a02ac03284e7029e042a08fcf21071e1b9419e410d804a02ac033810d017e029c4e7410d804a01940b9810b9a4a257430c92191112008400a89a505ea22ec4d589fd09da2da438f85430c5a1bfc09540c9a91a1f4493881a90b7e4f7c533847b0966156c222860f25b60302055d3e30049024e7e996ef236d01fe3a585bf0c0d00960338065017e0094a77807f06de0dc436883bd281a0bf41d481731e52139c0a7407f804a135427884ed0b6e53bc3258067014e019405f807f01d601340b380ab0126032442280a7038206a4026946f0fa249c450285870b1214243a28127025219d408684928193192ca5784d5014a))) (q (ReplayFast.packedGroup 6 0x158c8f887d124e2030c28481ad0b1616dca25920702a71d2c90540c381e600c401b8061045605f48f8819d0e3a1f4440787cb24661f4c48f816f014e02fc061919915da17b400484b502fe481c91d944b01d616dc07c81ad02a611ec043941c82ff0afc2f0863311ca489c33580870afa0822061c03700c208ac7a9871d0fa2203c3e5923124660674053817f044205bc05d806115da4dbca8180c301da03d421782590d3e05441c6820682ff00dc030871d0f9e0f043e5923102de029c04481510d3e03b49b7417d81e600c40498061006e4de40bacea3003a44d2079c0311ffa024c7d593791fde010c273942f003a1f2c03495b11fed024e079803103a205fc0ba80932b523fba049c03102ea25443e5923301264f5402f9231109a17040bf80f30342074401f84e902fa4d2c5268fb282eb05fc079803103a200fc0ba817d0d363faa0bac0f3012600c40e8817482ff05fc0798093006207444a887cb0422282400295b11ff9084601889510fa249c43e59231246611a40bf80f3012606840e8803f0a6617049ea805f109a0844274934b246a071c31d869d1f7108460d081032002599c53a417f83a2029c05f859102fe25443e8927103a253bc07981a1289616dc1088fff0656143c4e1849105965a42108c093164605fe018821102fa074404994ef01e600fc0bf8fea8423074404994ef01e600c40bac03f02fe3ff2079c0f309aa2a1404980f3017e029c0e882630062055c0d0923b289603ac2db816312a21f4497c880f241647c410889c30596114406040f384c600c44a887cb246603cc0ba89e9240d05d6079803102ae25443e8880f0126068454284c1193e071c307820909d2296a079c2910062055c030803f12a21f3c1e0808904de06843f782c50f9648cc918884d0fa249c440787d3123e024c0ba85330b824f5403d807d052e0a7c0e3860f0186081c25984b505c210ac12c844d150a130426985af08960c7415680f30e4632cc3bc40f3a422182c13787ef007e534c31b85090bae044c966866b001a03bc79a87490b9203ca14fc5c1193e1a742ad8a6722d50a5e04981a109d2183c0e38a850982327a0bac9510f9648cc4f4803104c6482c018826312a21f4493887d3123e06843a5964927be12ec284850f23e205d4a7c429192a21f449388291052e098c01881a1238205f459491ae852f02fc05381d101d644ea148c03104c606840498291098246fc64f81c70c1e13a48e24291817e029c0e880eb04c653ec8df426380c221220e8c03101264f940d081d1054a1484040848d0206027c13189510f9e1f443f7886524e22004415850f25fa2874257887905220a5c55b81d122e50a5ea2585b71742270a148c50f23323d4c9fb85dd0bc6481c13d944b0b6e0caa131c09327ca089c0e882a50a42098ca948b32813f03a404f963a84f7157c2b0887e83a3024c9f181d11d1e4f948e0809310aa0a92131c093044e0a94290880123e109460528ace83a3024c57181d0849f093c1ab825083a3024c9f280931d1e25443e5923305d20014a0b91be839b143c8d741b3a59a268c08a417d89a611e40498d25014e02fc1d794f302fa03a402d95a909da16dc0b181b30a4214c429d85410a8628ec54886bf002e2af44d881cd10023fec7e38ac31ffd073639284e90342024c246806102ae4d7c56487d703a212b443b887b120a23ec0e68263053e2892131c76d0dbe305a0e6cbfb17fe1c9c5fe41b3812602fc05394f302fa56a426984ed1556058c2db805b01d20ebc23c8d2509d2068424684a3002a007c02f8a9113ca4e544d883f50a1215242a386270366055c9af8ac90fae0734256887710f64a5447d852d180230145ef86db180506ce4248a111f8d05f611380ea813f0a942a1809e82d7130427e934a82c756dcada80152b85053e14b809f063e0c940b1816b0a9a10ec13d88a6820b5a8407c40f3807e10c4089814f070e03cc3738ab4812706cc08284e9012605f40d0803f04c650bc3e587cf24661fbc490895900be001c0308ff301d24d6402892c1012d098e01f82910209092e31d82c124b10416049817d0366092c018803f269e01a4271805b09a60684a17801d26961f4c3e587d11eaa459c0e387b524e204147fe93590a12482c9ef8491240e03041ad92d7142d041623584d3007e040c0ab95c52332127c496920705720412125c1b302fa00c413141b3ab5205f604981b3049605f4012803f269e456c03484e3034250bc00e934b0fa61f2c3e787d123e2071c48f923310da0f0440785c10ada2bdc2d882e10a421274305827d1fde055c044826f289618c48fa85d70cc647e20bec17d049706cc049803f285e1f2c91987d30f6a00948f584e905d24c644f480c7230a23647f440938366024c12591ac8127024c125c17d04950a46a21942e812756a404993590a1256a4b6391b6849700c412591ba84c747f44898af115e5092e01f942f0f9648cc57b8031036602fc1e8803f09c601a400e95a9238108a62e692d4836708a40d984e31f36092c131829112a21f449388479004a068428784c5288e4f7c7e6429192a21f2c9198af705c206843e8880f04fb03a414b963b0b6e2c92131c229049606cc7cd89510fa249c423c802503422744287817d14ea0522125c9510f9648cc0d981a104521f449388479004a2ca430241b38452) (q (ReplayFast.packedGroup 6 0x7447c281d3034d07462748061018e1f743f0883b0fc613a400081d31236054c817937920e9069e0a981a7115d06b64d687e91309001e003800b09d206b4003c5630c7613a454c89db000e20249b741ad801e4dc20d3c7e1282d05ae255848082572b1c248411f81fa06dc99c857281e30af4b3640c39a4a5a02002c00100624172000c005000253bc06140938b82349400480eb1a7d023e00484c1150900a6a1487231dc50016014808f000a00a427480010186024c6fe8dfb1f524de47f6804301e2071c095856d03524d2c034811e825700040498fa926f23fb402180c30b8237ec6fe8fb909da4d3c260811f80123fd2078c00101e23ee400080931f524de47f6804301861704276934f0982327c7fa40f18002024c7d4811f0185023eb768029806200a2039d27327bd00a605f80a7000200a4075913b018500a600080c300e656a40a4812b138e2a142608009240a05ac03980930002030cad4812b0292271c54284c1001247aca4687d124e21f2c91981a929de480404785c1005216fc078964927be458430184b308f60774307894d088a0a140e382e105d6475a0b5c0730002030c09595a90292271c54284c1001253bc90085c1240a03c48b081e31c9d00262e08533193e2094004414982e63cca095c0930002030c03985c1005200dc0308ea3225e13b40d4816a80e7000406195a90002030c2e08029006e4d3c2718061012602fc0398335224e456c2b681a92696071c72740738002030c2e08029006e4d3c8a791b30ada12ac03940298002030c01494ef029101ceb6f948c805300040398ff7035200a2039c001018617047018e0101263eac00483670f7e3eec0789004801314cc99a8008805300040498fab26f23fbca3787cb2466010c06185c1269e4fd47848fba803b4de48d94009ad024d94b204001801203a40188093000200749f2883f054a215489a401d800200a40188009012601cc8938ea3225e010c034801d2dea44d208fc56d11b606b2000c02900125bd40048093000206a40399123291a1f2c3e89233101e027c13e9439225501ce1d4800880030024049869b0002010c020807322520bc48c6407389d2074c9a9955d02a500a600480e900620144a2a96b715350096174863d048d002608f8029001211e401280932226168487f40098052002408f807329de04ac23c8025291a1f2c91993f527ba05660e991c0825711e40128a1a80e7002426a81670052029c03983d31a2a54b40bf82a5276614c441e944b0c2a233c314853b0d1a049c16b81c119e604a2093c12726521b5c3aa8674824f0d44381402980522b8c0044029824e013c004811f08f2009414985f90c6e18c409587230e3e0b441278029005a174c311412b8bf20a4c0278a3920a6340432689d2824f049c08f804308f200940cb81592376138c03482b5269e069c095934b229e47040e381ac82b305640cb41ad8b8223f20acd3e7023d049e52b8009824e0ae4004811f00861a6ca4691bf0f964f9491993dd2371049e0048217023d002608f8479004a002415c91c48013047c23c8025024e04ac8e0811f08f2009409391bb023e11e4012800922ee047ca5f87cb24664fd40e38043269e056423c8025229e059c2e095c711f904ae23c80251c2e46ea093c11f001211e4012815902ce0a9429093e513e620048cc4009823e11e401280090bc24712004c15902ce013408f8479004a049ca5f86b3244e1f4c3e58509001220641188339025603f48a7412784de05640b3804d023e52fc35987d30a1220642498127031a08544144159823e11e4012809315b2444a08fc093023e06b40e8937928aa4d6428a835d221e3a1c0f9815915b107460e891b109aa047c54291ae83a300140d6c031236600c4049817da6f2444a08fc0310102024c0e9817d26f246cc0d496c70b761a6c49080011016226ca9593bf023e08320bfcd150c4e54b20bec093221647749ac4175836e236c221867103e20dec4be40f389960f9a061c0f3006e030c97c942e82a715749b140f382ea030c27480f3291a1f2c9199231086a3edc0a980bf145e4f9c7e3812f018105d607980430d36030a0a9c0f30086030c049869b1f4d03ce06180050186024c0798fa91f4e3e8c35b8f9d00821a6a079c0c326f23fac7f8876709d2074c2de855d0d36167c00093f0818703cc018803700c2024c0618174819311a457d40c381e60184a9880c302fa03cc018803722ce47c407e8153233206a4a3787d30fa2214c40780c901820aec0d6817f240d03260d4946f0f9e0f04030803703a20544044934304de47041588215246e0b840ff80c9240d07fea2582cb0b6e0c742268a2483a306dc0d4946f1ea602ec0d69207056208548e0923705960b941718bd11872056c0aa8a6b0d5906b647280c98192482a0a9c1a90062030c8b38153240e135405380bf09e203ac09792c9051a581c86783930c9e1d820bfd44b241616dc4c6855b022d054e079803102fa47c4a3787cf10ca1f4c48f80c322ce00dc0bf84830a123d7c060815305824eaa0bfc0f3006205f48f8946f0f9e21941e080590186459c07e8061014e02fc0bf80f913d606dc0cec0eb0b0505fea3787d124e21f4c42980fd017e11ec0a9858b0966156c30781c713ee062c06083ad05820fbc0ff858c818705f40798031006e0184115819d0e3a) (ReplayFast.packedGroup 6 0x177c31d85c101260a4c0d2850f09d2043c2348081018e00c400080bf1c423874015905f0b7e5a9413d830105d2208413b8caa821f009404980c7000203a410d83a90bae58ec89d85b720fe29c481440c383c63c12012c093018e00c4000855d0b76009406185bb0aba163c23c821b0752175c4e889252db6242c815902f0eee1aac3a58d3a8187086c1d48a96804b00c4000802520b9024e061810f025a03040e18751000205b404980c721061d7c3558451178e35d418982e91a4d04b60a280010186043c837816d029e07c40e190830d561d2c2df81f3025a083c814850f02ae36942a48c10841f000405f812f042104b608780010186031c0e18093029e05b40a2906f21061d2c0f8812d1416083c108c2e92566412a096d0830b7e1aac837902904ae143c53881a502ae19945d68c7b0bae2fec825812d27c2535a0f9c1c30002030c063814f02da051483790830e961aac0f88aa3017e36b46c284ab20ee13b426081752052095c118410f838605b431d81f1028a00042ae806514ee043a0b6c0c303e2070c0a28031000241cc3b89080829f030c0f88061038605140188001029e4204323903f06c24d4a0a7c0c30456070c31d81f100020194003903a818707c400081451546070c06385c1150a13040a787230e3e05b4108822b03e6085c2998983104a030a115c1c3028a0004003903682db053c38f87230b822a144da84c103e200040a28aa30386031c01887bf02da08ac0f9907d0d561d2c2df8dad0e0a282c28f90270463143c6cf422ba0ea1aac3a585bf1b5a27545058545204a055c60341f389d200f425594f70f822184a55816b08fe09bc2eb86310c160c9c36c886f038e09145b785790aea4a8c6c4416da0e6422483d84ab278e1d2c2df902d141636220a7c0930b822a144da84c103e200040a28aa3018e00c40f9822b046205b4771824f0bae41cc83d803d0956053a0b6c5c1150a13040f9913b06ea0d9c0f1831516de0c6c18b828d279e549c513816d0ab2095c11f841c849f00c40a2809300022a8c11582310b822a1426081f3136a0a1477183150bae0da412781c70b6214bc78292491e39093e27481f10386051400085ed0fb2165c7a0907508fa41f2118c5c1150a13040f989b50a66260c04794d30b5e078c3bc8ee30d9e4922115c5c1150a13040f981c3017e084411582170a661df44c1422b842217040f881c3028a00041159041206e1aac2df84ab1b0908ae00381c2842f000400390388423170454289b503e200040a28aa3006241cc844903f10620724816847d011e41ea0f9c53504ba565a0f8c001028a024c0e180c700623e0c7bd81f303e23dfa0f9c001028a3dec23481c300623e0c31d84e90aba074c42388a902a63e120f8c0071ee62a1426085c11f0618ec7c286ab0e9616fc6d68d8513aa07c42eb85e108f63dd46cf828d0a7a18da0f8cf850e9636b45098da7027e3dc2049c0011eee0514000905500c2070c000800509d218ec0f981c3000a04e431d84e908d201840f88001017e170429980932042544c91a850f1459081e1b5837700f6259203ec07d0c3a12920f9d0590fc61f8498241f180023ddc0d3820703e2182c27184ab064e21bc0e180310002417401581f309b64162103c001028a41520f8c1f1000252e401e82070f82218410885d70c6209bc0d384ab0119081e0d384ab08d200c40008206842300f4000816b20ad081e82e81c3000218ec01595a120b207ce05f85c101d616fc5cf41c3828a031c0008f8120e2416c0308001018e00c484284e91c6638d40e1907903e617049ea8533150a023c03d84c12056260c2d781c70896031406182850fb21c8c4f6863683e700040638031210a41fc2ae810f0ece421a0e1c001018e00c49e3902b08fa071c0e981c920fe40f42e08b6f279e549a0a2d5a9018e00040e19379028a41fa0e1c1c3006200047c195a9000200c49bc902d123642020e1d5a9038507c60008f7683a3226c4618f4117622f020e1c1c300023dfcae282752095070e00089211136070c0d2891b0e5a3e120e1c55d26f200047b892af021d04de2b193bb1e8d031e01880c7000204dca779058834f000482b4137834e031c09b800120aa4de4810891b25e23dda09bc0c7004b11a42ae84e9000219140e98065004a55bc09b8f76834f031c000905c829f28640b540c7800200c406381a71f06053c83984691c7638e426a94ef2102139c2ae85bb03a63c7cad680650fb21f74290863910c6203c844813520d20b2c50b8d01177e07fc57741a7818e0004018814f20e613540e180e9211242042de855d0436509454b414f818e000401893792b5240b4840891b1bb23e0a063d4ef034e000406390771c5a38c471784e9029e3dfc9ee87d90fb6497c1e0887103a241bc35b8fe72aaa412a0a7c681000203a410d8281284a58ec0a785d7209640a4165828f01810746431846b007a12ac0b58327290a0fcc263847f0b86055438540c78002069c7188e2f0c8a0ba427484d509da376427890831efe018406387d90fbe1f8443188d702c641bc2348a990f8a40ec2ad80a51202193c0e8860b0d2a1a643c4879103e6128c01081ff03e2151c38f891683ff175c29381710a12141a0f9c4d509e213b42a085310a4e07c631b831b062234420e8c9a50942149c3dc41a78c8a0ba427480011bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x46bc234802b003a13a400091bf0c761aac3a58137229601540dc84f908c21d7c6ba4055806601ac015801d0002135c9298fd5012202f40298055221e45cc0e681570cc90246019806b235e00049298fd5007a11a400e863b09d200ac09b914b017e0ab4b5788c3118e48cc42187ef0bda156c0e38141030a443c07681a5039a01c60ab811280c300cc03591af08d200ac00e84e9000202fc2eb8061237e18ec355874b026e3d04509914b1186443c4218053036a156c0a0921e80c300ac019801d0062000405f80611faa0394a90925326ee19ccaac819709f20c043a782e91a2501862fa85e90bae00cc03591af1dee04e4000806f2296390403091b7278e50248ed910e80df0004019804700d646bc015801d09d2158c0e488311082443c09a85250181018603085f50bd200cc03591af1dee04e400e84e90002135c12893290c9e14c447481fe80d700cc015801d00024de44699453221e175c28481a500d24bac8df4069954e4f7a023c1ab034a0304292910e806700ac0e9801d09d2054c45787e104790076018809b000200747ec80e509ae011c889954b229e5a3c0378033238228840ec91ba808f026c018800100d600747ec8033238201a48d99253031a28848dd9521055a16ec2ae84e702b23c0405d947f2af2208caee914f1146226c44f80671032214c91988850fde065c06582cf008e148c27c88b305460fba034d253031a28848dd952101ca4de4a839455222614245ee91c526ee1adc11c8673032e45dc230833b005613e49a0403389ae31847ec80e729f5007603580310002135c0508061003a17040198157007202243e187c1100648cc426807101ce3c0c09c914f14f2024403491b3278e46ec299802480d3135c0344091803a00c40358033007201840ab80890f86200c3e09233109a000403880e7229e15b426b80a10b8200143f685b30a66071c9fa91ba80e3007452280008067000426b95cb003a00c400084d7222600cc8bb8cf529de1704032ca8704d900ce0189379236600f400e806b29de471401585e1143d007600e80310002246c8e08033116e4662019c91b00624704000806b007201840ab80890f86200c3e09233109a459c78d80c1102a02440d281031d420cec0068115046a142428785d7091600ca00ec09b00e200c48898065003901be8e9819680d7026c037806b0062000426b80a123663c0c09c93792226069448d815705ce47048a785c114f215b403480050fda16cc29981c7237645441ac406f80d600c400080c700de474c0be91b2818f31847ec8fef0127039cabe406f820601ac018800100de039c0498ffd1fde16ec9748b3d20023c6c2688fe481271414000406f80d609bc018800123663f64a8380e5013a152427a406b84de00c405d800100de026c7808fd901ca28846309253013a54e48dd8159238206340a891130b7655e444d889f114a48cc0358811019636cc105406f80de024c032809ba3a60002032c0310002470448d8f1f00ca444c3ee880f0136065c09a802a8137149431f91c4812734b4000406f8392071c018800101264f1c03784d729f6039c8a785b52375024e0e481c70062000426b80710126572c8894093a3a650d48a7407180620004037d1d302b101a602b84890452514a019c031224e246c8f8402594f215b41fc85af000b15ac39c83c88003001404980c700620004012803320e641c483a906f09d216fc3b3855d03a6167c454824520da027c82a4033804a024c06380310002089c54d905b01264d642848031044e4de40009059006641ec4f1902c806713a404993590a12134c9bc800103a600cc81789e320f900ce0e8888502a5009604996f5000a0004ad49054800b043c002810f004a00040969059012600c405f85c1028a030c019837306de1b440f4877916dd00ce04985c1028a059c6a1804d006201a4038837b0a6a01bc07d88ff13322a1401984c10b5e1de4366821e80d3024c0b385c1028a01340638031017e026c034814f06020ba40af951f1b19057e6158cd704062f920a7c09b0126059c0a2804d018e38ac2498a0d024901a6049816727ca031c01188ff00d1026e04985c1017e0514061814f013501a60d3806905b2084c2e08093018e00c405f830105d2363466b8be503fa26520a7c093052617040638031000202fc16c830105d2363466b85bf210e001c820409b8126051494e8023013602fc04985c1028a030c9f281a7253a017c01181670926013427480c70062000418082e915ee1f64431814f05b2104c3b98a070a12175c241800326e240ca0a7cced1b1a335c1028be48137024c9f281a7013617040638031017e0c04174814f083233b46c68cd2829f031c0188001017e0c041748af71a2634343ec85bf0aee1a1204dc3750126031c0188001017e10342088dd519da053a038c093009a059c0638031000202fc552929d0926529c03894790e460d1c18283ab081a026c208814f9b1a0ba482f8cd88187059c6a1804d01fa057c06182ef036e2a3a0a2c5c10126031c01880010ebe11840a2815f029e0cc41998e3d1c4a16fc1e6414f8b82030c0b38d4327ca013455294a706d22a4a0a2c4f9018e000454681c120be2cfa096c10f004a04b40009058825b043c063800120b6043c0009021021e04b458d8869123e29ea096c10f0002178482185d90bc2) (q (ReplayFast.packedGroup 6 0x8440ba82e30266003c12b846b025a12ac89d81f709be157491d892b03f905d6108812d0092003c12b8175042e12ac0ea821282eb5bd491d84f503fa16dc2f08a70813f084404f8217042616fc0ba82e304365bd42eb8a8303ed07560d2850f274e07dc45085c123b207f20bac211013e04ce1d48216813f027c2e085b7025a0124109800f04ae07dc25581dd0a164e9c172855d0ece018c270846b042a091c37687c90f6e22a4046808b0266054cb0d827304e20754197409f813e512c0fe409f801e095c09684ab0bc249b4434891f1e82084a018c1b70251003e0ba8205013e085c09682fd03fa084c108874b0bc211a401d80bd041e085431f82b3103619ac4d080310106230c463850f0f620b8c04781f70216003c10f42fd842e48ec075944b0b6e48ec102803b017a083c10985c103ee073c10f864b2235073e3b384e50aba11a42468a69042a19143e284bd1076054c2cc961b039e1484251805f0f6e13fc3e3852a83bb11a4b1e847e82eb134c05e82110a0213b410f817502c607f20bac1750425003e0079628833b2aa42c2417589a613b454286ab0c76134c0fb8aab09ca07443b3860b2bd5027e04f8210812b07dc2db855d03ba09d49d382e3017a025426f825727c605d4085819c812b084c2db855d03ba09d405293a705c602f410780950a2e14744fe83c909aa13ac0fe8a0b16090256109855d08f216dc6bf80950792135427581fd0e96328c108803d284a0bf204ac4690c72192c1f08095285507760ca93a9000651f204ac65d03f900ce26984d7040a06a426980330b7e074a019c4d309aa0ad404a803309a60b9c15184d7040a135415a84eb09820c6c0e480eb006e50c494487cb0fa212cc2b1855d10da49c413b817d0b1a077428485510ab21484299814f00c61274305872303a608940e686ab161d089626182248067134c26b8205006605f42ae81a90b760c749448037007e07240b38202863b134c26a82b5012b1d2c0e9403382a2134c26b820509aa0ad427584c10352074c3a5831b0b7e072401b9431144a4a243e587d108a212cc2b1886d101e49c40ec827704124f7c0ee81c70a12260c2d888db029e151404a806300650c6e07481c286272f6c639808718510c468d48c56861b2b44b57430992a2470c3e843058b764f440e5844e860318fc529856306a505de00784b702ed0006000890885fb000440e42418002090217ac001091d0bc60008e6a85df000473342eb800239a2174c0011cd90b9e0008e5c85cb000470742e38002401a167c00121510b160008f94858300047cb42bd8002398a15dc00121c10ad600090d88557000486142a980023e32151c0011cb50a86000909c853f000484c42978002390a149c001212d0a46000908a851f0004847428b80024242141c0011c890a0600090e284fb0004868427b8002428213bc001214509d6000900884db000484f426380023e2212ec00121490966000900e84af0004809425180024252127c001215508f60008f8e847300046e54235800242ba118c001215908ae0008f8a84530004846421f8002406210bc0011edd084e000901a84230004806420f80023842105c001214d081600090108407000484941ff8002426a0fec001202d07de000901483e7000487441f1800243120f4c00121e1078e00090ca83b3000486441d3800243720e6c00121b507260008f908387000485e41b98002437a0d3c001218106160008f9282fb000486b416d8002439a0afc00121d5056600090be829f000486a4145800243920a0c00121d904d60008f86825b00048054125800242da08ac0012171044e0008f98821f000485940fb8002395a065c0011cf1031e0008e72818b000473240bf800239ea05ec0011c1902ee0008e70813735c46af847b1ac502463b384e50b7a37b2038c1e11e0901be01c807080d730443c08c0e80c3000431d917f108611a486a4055800243ba00dc0e905e24744145804f058e008c53e801b2641011e07084f480672c5c2a740318bc258ac9fb40258cd24a1423f40078f3e362a000c00123a6001a00ec4691e29001e02a8047000200cc630802b0b7e007427480250ac606540e4800710823f5caa49110804b00cc2e08047005616fc00e8031017e0c04012914d0d560ba468d4025806617040238065000200ac2df801d0062135c05080bf14f215b401281b900d616cc037806112f60da41d182e9127901be55e83f51865018601880330002028426b85c1004a011c03281b900d600ac2df806107bd01ae2d6856480c300040198c610142135c01885c1004a14cca56804700ca06e402a802b0b7e00742748545050607dc212841f018a0ab49e787d919aa165c0d296af2221015601985c1008e01940008c61005616fc00e803109ae028405f8053037633d490f805500c20094a1a80fd2b460fdc2d6840507fa0f7c2a2812480c33ebc8a682752279015605f803100661704023806500020c040dd802b0b7e00740ca82e9188d011ea778033805616fc019801d09d200c400084d7014202fc03591af00c20154023830105d201bc9298c47188631247ea847b129a31143ec8547138a26c46258c4d0b1901be00e803300c2015400082e9008e01ac01585bf09d20244a9086771faa1d144a6806f0fb2452c4e281b50b1a07348874091816648ea02ac03300d6) (ReplayFast.packedGroup 6 0xec04f80b1a3a6069a04fc4dd150902568e981c280cf192ca5780b1036100ee01d80670127474c02b406780764bac101403b8076019c041d1d303e1019e2c7808300ce474c78982a8810706ac0ca808305ea048414540838c96137405083c9295e0b5429288b516da0a5c1488abf0dee172c7204067807a16ec32584dd01420f242ae858f00ce0b5429288b1095624641284067a476039c147923b01ce014c090950b032e163c0f5826d049e072c157832c80a748ec07381f1007700ec073923a809332ec3c28cb880770124127803b29ea1d1497581c32676063400e80668093012497581c2809301242928083051d01260cb803b009209b4478828f25d6020c0e140499e9a20b4402961900cd00ee789804900a60564a2585b725d6070c154803b29de069c0e7802a810729a4033d4ef034d014e97581c3055212ac16a8197247602cc15681ab09f25342024c2d3049d009601291d30552014c0ab80490106070c2878066810700948e982a900a6055c02494530a12019e332802a80af4de40e14053a3a60a3c0298d2d034d014e8e980490c764de40e18053032e1d44a82897101e1014e02491d326f2070c2f0846909ca014c01282a9007618ec0dd921f055a08548da87e31026218473f926d1456020c3db404980ce024c01280570092135c45b81c304da025467a828f22a21fd204ac8b7012609b426b819709620792049c067116e01240e184d72d06065c3a88095051e00940498056812b22dc26b9683032e06ac05081b501e629e400e81a68127065c0d581570a1e00ac27c85bf1139019e8e9824e8093012403395c5049d019e0739106809318ecae28231049e1d440738093021e15740244057855222dc1154049a5060ab402b89e528a6175c28496d10339009601284d701ca141402480672d1e0a3a033c0490a0a494c03381b5051d019e2828c61034e141451084e500ce171c0ac406780ce11a431d827b026e447a033c5050385012628281c32a420ab4929818d18c229a40be850f061a057a012d4530a12494c0c69521055a18ec6309379061a009488f83dd0b76057a012c0671b8609b414796c1034d003e0dd9252801302540078009042e274410840098012095c2358095043e01240fe800f004a07dc06c8205095600f49d3809f05c609d4b1485c710c2117412c4025801e00940048257012a087c02481fd095600f404f8275025e21bc43180bd048904be04f82750ada17040048257012a087c02481fd09563104290821313aa516205ec5c10092003c977847f05c614242bc85751ebe1d7c6c4409f8012095c04a821f009207f4270846b0c7604dc1094009801e0024012d5c50409002604a821f004a14cc0fb84e50a4211a4004804903fa18ec00785bb274e58141718275025e3d8c12c402580120a9410b804903fa084c3a58095043e1aac01e84a3001e027c23f802510d221ac156891f0f925a5c2eb9310813f1284305809f03ee02f4107850f011e0b8a04fc04903fa084c04a821f0d5611a431d855d09ca1d9c135400982ca1284305804903fa025410f863b04261aac3a5817509a6081400481f709ca1d9c349809f11a100260ba84d3040a130402481fd04261d2c04a821f0d560594251807b00460054010863b001e02f410785c10012327c2d782e3279e112c50987f304aa175cb0181c482eb084c0b284a10c1605d454281f682eb01240fe874b012a087c355863b09ca1d9c34988d1110e27142cb81d117825a5c23d820482cb036429981f70a4205942dc821282cb025410f804903fa08140fb8213025b13942ae874b0ece1664454809f938a165cb4e8bc0812b025404f85c103ee0364102804903fa003c05e8211051a0d8c31f82570956577410b83a905c5025604f85c103ee0364102804903fa084c3a585b7001e0884a4482e3025a02543af83c5025e0d3413a81eb039632844bb8c94812b04b404f85c101b2081402481fd04261d2c00782211b3236543c487a3042236746ae828d087e29bc31a8cbd012a1a8447c8d16825b027c2db80d9040a01240fe82130e96522417185c103ee11a400785412432095c26f863f2bc604dc12c812f04e90366ae2800e813f01240fe800f017a083c04f820509a6084c3a585bf02ca4de4329896305c62c340d283c918fa15c40de409f813e085cb1d8210813f01240fe809f0e96084a04fc09f04ae04b4234804903fa003c10985bf29120b8c06c81f709be36243af812f04ea04ce31f813681b304b410985bf29120b8c0408049001e02f41078a85168244ec6c484c30eea0a343af80d92d96548c214834d099a53542eb8275031a14241a1409f810202f4107809e825b020405e820f0956095c04fc4ed09ea130c88d80ea8093135400780bd041e17e4108828d219e0b1c31b93072ce24a5ca25400f84220124102937905c60694007825700920814269809f150a07dc26f81fd08d6084c2ae93e914cd027e04f8049040a53bc0fb821726f20b8c09695b5125a09640e28d8106762f4c2dd8a3e813f012410294c70421012604f821f042204b4024800f04ae04cc0748217095605d40fe864b09aa02f4a77944b03ee064c2db855d04ea07ac0ca81cb183e50544584175801e095c099821101d2085c2558063013e04b4024846b05ca1784936870710c221ac13982710f92022c0aa82408267))) (q (ReplayFast.packedGroup 6 0x4e3c0ce82c1137a061202dc211041e0b0402d817b29de06144de819c80b700342d3805b04721824adb8017042200342d382c1033a4dec26a957b25721d141658135047a0cec0d08221040a07140d6819b1e2a052c53c81848423083c089819d00820034108823d0596084a108c20f033a08440894213916a1d148d485bf0352275c779818508be052a108d6e3135216fc3a787d1030a49c422f8ef30295083e62d800c836313940a9418f87ea20ba0aec0a30791051e0d481212b6e56d430480350a1255ec347942e81eb0dfc1b6837906fa1b2c38687b3178617e414d400d8552028c26a82051eee051c0bd81b11f5e51c43e587d5001a0f2423886391fb22a847ea8563048e4f5c7e9400d828e05ec1028f7703623ebca3887d124e21f3c3f787cb24621eb40c7814702f608147bb81b11f5e51c43e592312c32065c02194eb01ea00340e5855b09961f44938880f0fa620640d484d5236a3c842dd8fd90e8a183410688b50cea0e3c15682d10bae05747df87fb046e25fcaa741b1828e05ec26a81391bc608147bb81a9291a1f4493881b1099615b42b8856f1faa3c843a28df283630aa40a3817b040a3ddc2388fd9137a063ea778fd4828f53bc15481b11fa611ac0a38fd91faa08147bb81a910a21f2c44d80ad259e291c0c74205abaa474c15441fd8b1a04243354033806613b20fbc74b03d102ce02180370165079e5368380807700ec17f41dd8002468a0eac15f03aa47cc2d3802a83ab00ac0ea91370a1e06940ee919b02be03848e9923b210618cc90441dd8056057c0f395d52106038447581c703ba3ffc0ea913709ea099c2db9209057206bc0ab84be83cf47fc0f3908303ba3ffc0ea91372b8a3e6c8f941e7abaa057a0eec6e302bd07560af8f5d1eb20754b318ffe83ab280484181dd241207548ff937923e612ac4dd41dd805613549c7815e83ab07540af80e1005507560af96611ffe01e405188eb28b65914b0b82e12baa420ca1887d30f6a00aca9d923b24164824322921d0572466c15380590afd074626a8a16809301243cf879319a1073e26983c907c64fe20a5c14b1ee63ebc78582628297073c0bd846904c606a47d780e124763ee427a814b1f6a44ec7de8fb71c8e1cb426f93e8829701e447594cb2c8a052c93d41cf84c653cc0708fae8393028c97584d92b6a17dc28c87370e0106c6a6584d90bee53e429d84ec828f051c0cfc64b014613642fb867529f2145423a4147828e0054adb4147a476064407d81468323136424484d90c9619d45b6871318b64bac00c805d05ae2db457a8405289e060c066940c831f0ac47df417b8166072462d8fd0816705ec0e4819101b606ec7d1819f1f6602cc7f593d12462226c0c78ad31fd906460cf8fb31ef606447f680b31fd6159c0bd81b11fde07247e880e105ee54eca9b80d31fd201d4884846b09be0c8451182c32271067e7e8817b03623fbc0e48deb1bd2038417b899701a60c1c558417b8392073c7ee84f109ae13547bd8fed016627ec7f540b38392073c6f48deb039206c47f780b31fba3bf40688fd105ee068c1838380816707440ea8fb3076253bc7f682b703921d440bd819f0166213c44d83ef0ad21e9c7f841d583623fbc0e481e103a2034c17b8fd083a307240e7c0e11fa106c60d88fd08377135cb4741b1839206c49eb8fe909c211ac0e4868101c206c40dd81bf1f663fc48ec8fed0c7604da0dfc3ed279e0fa20ddc5c10363072407084f10392038427a84d71ef63fac2ae84d51fda06c47f4917f113659247f841b19fd613940e480e10b6e516c47582e1038e19140d884d709aa3dec7f694cb0572157429095452ade22a4008968a83634e3c0e441a383ce39520cec001042d064e26b81e107da5a641df80d280cf1de40f3806682eb4c5c2cc416581464fb427589b0829332146ba95591a0904beaab92731e41048607d95a9227604e40708173054503ee07d86d106de016c09c81730546038417b84f1077a596a07dc0fb02e6016c15140fb80b60dbc368877f01f604840b98f388243052409c817306ba1d9c0708de92922389ca18893b1dad03ee02d81731e5103ce0ab8a2481e309541b140d98956056205ec001004a05b2059c3b10601028626f84e52375027e22480b680cf112406940539fc2000201dca15275d000626e80a100763c4c029864b295e0f242ad809f01b20f6c2b8856f00ce000411e80fb018207640d885bb034a4e9c41184ab0bae474c58481e280cf014c26e80a10c960f2406c856f0ae2027ca5780bd258a22d433a85ef247602cca084001a3a600ec0d1805309ba028432583c901b215bc2b883db013e3c4c0818067049e0aa400081a70386055cabc850f05f10366a77809f1e2600ec08180f101b24cec1669323049e07ac081819703460cec60d80f317a627e2079c45b09f23142078c09f0076040c0df40d981421374029809f0c964bcc3258264817b1374a41409f817a027c01d805305aa2db42eb864b09ba02841e4855b289616dc49240bd80a60b5445a875716da1374050864b079252bc1ed95011c82172c164409f813e56a4029864b0142137404f83e305aa22d43aa8b6d295e0a8c293409f817a00ec04f805305aa56ca05ec05305aa2db42eb88b50e8a192c26e80a10792156c789803b034a207c2fb81c8813f09dc182817c8077) (q (ReplayFast.packedGroup 6 0x5c28484df08d6157405680090002474c155802b051e06949f493de815b02b4a639223051d02b6001808f806e0c42041d59d001101762db84ee802f03ec9ac800b002e137c23584d30aba0a8424294531522175c004805d0bee08a414f82bf0e96298a00bd35909a61214a298a91002e002400185f709be11ac269855d28620c143e587d1108649c431c83c9295e257c1679649041501ee550889080470f1c48880b6801702b405d802b001602ec0af8115000601ec0048037285e1f4493887d3123e06a404180232b8a0a340e98173066a1ecc04787510496175c08486370b16158c39181450f7e0b3a047c00300f6002419a828d011e175c88f82c314724f540a2408f800601ec0048173066a287414687b3028a023c15040bb810601ec00482b90046020c355874b0c76000c03d8d0f001102b6011808300f60024561807b0012020c15f800b000602b40b985e12c9a075401580bf05420cd40478144815b002c01985c102bd00ce01984f48017000c011807b0012020ca188009015a002400581d311ce1f42005c7d124e200242ae937900165924150400b801218ec3e595a108da002c23787d124e215748bf87d31032247c0d7872d0176142428894f91522175c02e8115057e247433587490196238c97f8877095902ee9118008815b139431d95d90fc5020e056858f0106000c03d8009006e008c26a80fb0cbe02ec27880eb137a13942ae858f05ce074ca1781a90ece26343e587d12512076444292710e8a0b2c0a9859918ae19dc33d89810a4214242fa8507265102eeada85f709aa512c278854701d618dc31683170e223f9a056c08300f600240118003015a02ec270865f018a00dca1787cb0f9e21b41e08865028e05f4b27832715c205aa05dd4ef010502b6a7781b9289616dc91d84d5000601ec00480370046058c0be81d501d603e4056810f058e4b2486796071386193c95b834d052502b626a81a90c8a50bc3e8880f0fa6214c3da87cb08d20ac474d8a5d075a02ec343868910865a9c2ad825d014a26c448080c7138630fc14981b70159031e16583190cde03043a784511af902eea1787d124e202ec1658319062e0304098874f131a12442288d750ab611ec0098d6c817750bc3e8880f0fa6214c0d484d5027a1ae468389c30d220a4cb53825d1ec202b607e835e810701ec0118003010605b4272855d05e20bbc0048037285e06a42dd87cb0fa21f549448885101e49c462b85090dca02b415d80bb056a11a43f1850b04a619044568893018e179429581550411031e0b684e50b321d9c02a40bb89ca2a4402a80150ece223425140ad806e19fa041c2ab000601ec00480832b520ad2041c2e905d60cd415d807d0b8214cc54282070982023c64f85af053e112c50e828512fa175c9c5407b8046009400091d30555008e01180830011008e0f88003018e008c03d814109aa02b40e6833f26f204940ff8157022224b413e40ad83e2000c011807b028213540f98037018e02ec19a8281289616dc0f4855d285e06a48bc898d25121f440ff827d0e8a49c41658c570cf63af4284864f26162b1203dc1f3006e15742dd81a903ee4a22011c1f1000653bc01195a90399008e0a080ad03fe25443e788650fde055c0d085c1018e02ec19a8281150a14cc9ea84c10b6216bc00a802300f6038c287844b024a09fc0d940ad818e02ec9bc81cd066a023c140400d8aba2632001c113000600340a5817b035202b43e892711faa1c647eb4183aaa2060a0d1c36d06fa0a6c3d9417b8006003415c8fd6829708140018f76822708140018f7702260ae400182a90226000c0068a8509a605ec059802b03521d2c2df80af25a61f4c3e8814b123e49c4b2493df0976143c3358f9f08f61704a8c8552823f0da41cf83148227000c0068fd68007003400182c501c2044c89d8ffa822700340018113200213942ae82051f020b142d3817b08d202cc07084f520065a4c2db87670c8a4b945348e191fc63ea40e381cb11b63ee2089c00d000615741028f81058a169c05980e11bfa37ec17b953b0492034c7fa82ad035216ec0e384df015e1f2c2788885098619f2001c1130b4e05ec2348ad501c2265c001800d040a068c6e38f7f1f0a15743a585b9035a3e0c31d84e50ece1aac455801500f201d47be84f52d2605946de81372bba1d7c7b9811f1ee106b610281a31f0a1d2c0018f7f0aba371c08985a702f611a456a80e12a7609247be82ad09be298c2eb85e1043a3dd20d1c63f0346044c07085a702f613d42db800d0166000c0d4819b2ac21d2c3e581d5200a56fca9d8ff88347044c07085a702f613d42db800d0166000c0d48469033655843a587cb2c5207520c2c1a9175d044e00181850b76081400481a9001a068c0bd80b302261d2c0cd41a3840a00240d48003030a571411582bf008202bc3e892710e5a044a001c003026a0b041028009057248ac089413581c244ea001c135035a038417b80d10346034c14e81c703c2000c0a541ad826a00341028009150a134c0bd80b30e9606762df81a9033718fc15c95610fa61f4448f927103f904d608980e105ee034c9c784c30d4e16a427a4003840a06542df8f4703ca226c45292310faa542400195611b8a3de4183827880b7193c0ae400d89aa016c09a822b271e003209ac00d09aa2a54a7786b702f6) (ReplayFast.packedGroup 6 0x943a2801b0cee0ab4aab87cb09aa19d43258639002e002c1d495a103e1007ea778038803753bc26a801b004a1d1400b800b075200040048027116a19ec0bf8639003e11a4a3787cb034e56fcad08280804f175ca77801b001e00943a780010012005c9bc82ad005a05f40608dd30a12009a016c2ad0bf253bc00b800b075200042ae802d0a12009c16b402d801e16fc00094e70011009e00b800b02ce01343b9802d0926189c315952d004e1552012c001001206a4012801700160ea401980390b8200fc0618064807f002c0008009003e010c00b83a9001e09b42df8c788073005c00583a9034d00ce0008009003e010c460800e804b007ca778025003611a400b800b075207c478a81a68037000400d4025a9de197c26a80010012007c021864b2596156c2ae85630792029412e401f802e002c1d480568017003c0008009002e4de40018037003e53bc91d80eb035250bc3e89271001600e44eb833502f9002e005801f247600040048003006e0484075942f0f9e219432594af008a1354007801726f21d143a788b50cea0b2c2eb81e302d6076200fc0010012000c01b800f004a1d2c00f80eb168213d42db8185034d007e007874b000200240018037002e4de401f801f006616fc2e092890aba05f201fc00f0e9600040048003006e067201cc0010012000c01b800b001e048400b810b007206e2012c00b00060004004801726f2048415a82ab066a042c15d400f804a00fc00784d500a900fe01f8016804b005c012803f875200aa012c00f0986000c32b80010012005c9bc81d3004a051419a802a804b002ca57801726f2048403e95a50216186410386a3117603c41de890b1611003e00580030002002400b9379024213c40e980eb066a042c0a24001a3a600ac8e980010556005c0128121001e002c69691d300ba135c67a874b007e11a40d3824f02b2157426f85e1021900fe0498016804b34b400b9379007e009404a403f802e474c23080010ebe05b47f181dd29be1d3c59f81b5007e082a012d1d308c200043af81210e9600940f8959d09f2000c02e80d91ab900fe0f581cb193500e60d488c0803f474c00dc1a90011003e0078017803600e400b801f2dea0aaa00fd4ef002d006e00f803f001200e400d806126b2531c284830880c300e400b80612dea00aa030c039002e0184b7a81c280c300fc004801f0072006c28790fa807f00e463080168073005c0058003003e1704a778d2d2b4a2d040198009066a143c0d78951028a01cc15d401f802e17046968009003e2b34101401f851e005c2e0829705062a14b7a84f501f2130c001800b0956446c128401b831a06bc9298008802f005c00d80ad02fa080c2ae81a5003e0ad40008009007e02a43e8927103a616e44c689d703b21d1445a82cb0385007e00b80ad040606940be801f029e137c235855d0072002401f8a22807302b401c80e700c100e600b80ad02fa007c0a784df08d6157410180b10012000426b82b503a616e43a5959d000600e403180bb0b0a16240c6810713ba44fc11a40bb802e02b40be801f029e11ac26f80b1001200049f582b48163053c26f846b0aba080c01f81af2476288c15a40ad803e11a40568009008602c405d864324761574128829f09be06a451140bb817a000c05680e9017502f605880ad0012007c05e83350c86094205ec0ad017700240588643051d02c60568009003e0a4c0dc80b11f36000a058c0ad00120a4c0d78043016248ec0b6815f034e1d2c2df819a816303a40d340ad803e02b414981b92b3a4f1c00140ad815a5244073828e815b02fcace8003010712ac9d34061802e070a00fc0610036474c00486211a4a005c07d93e312ba18641038045111228d4059801f134a0d9c45d8397037a06a4112865113fa13c438f95ff0c5a02a414683172ad6063c3e8843907aa49c40b48fe280c3006c581801b01f6288402ec4d70c42349430c9219165e13b44d2874d0a8224ba022d3e30002192c91d911b0b21006e00d8017008a017404181cd00c2002400080250569018600581d3039a13942ae80ad056a18ecb2486ab068a226c15f80611d1e08d2056cdd90015020e005855d0b76020c492405d808a006c00b820303fe01740048001004a0a7a02ec00b054207fc6ec8105053d011600d8017008a017410181ff053e1394012863b0d6a002202ec1c300161574321800909ae2884072925300ba0634195889b236a11a42ae814113fe0a02022c01b002e0a3c0e180010c86002200dc01701f60a4c0d381f3017a00240d7800b02fa143c074815f003605b43198069061a043c2eb82ad27b1006e00580c50036043c02280838bae086a022c1f3017a00243fb817c802f03ec00b80c50526020c00581f326b2515405e85090bae00240d281a702be01a40b686b706b64b5c08781d1008a0302041c017163206e404180b10011020e14981a502be16fc2358681018a0af401f81a7298e000c0318157286203cc3e587cf08a60f043f795c5028e0224087816d04e2088c0778240802f005c041800b044e0a0405680090002009415d40ad84a2002c9ac85092445020e00b80bb00064d6428480ad04a2488c04140ada6b2142451080ad001102ee58c801704a202ec00480bfa3a6056205dc1450b76069401c855d09a6488c94485090e9612142fb82ba802f)))) (q (q (ReplayFast.packedGroup 6 0x8b41e28c3103920b7a021cc6300be08fc021405f823a0e6cb758a3129f10146000805100da134c06f935909de152404b404397aa021c61240318f0601aa012d4310005007e27287670b7a586a00bc0010b4e000400f8025015a005c07080bf01ba000c04980370172021427884f5098616dc2a0854d0a8e02a405187cb0faa4fb444280430062017c03d9201095647d203dc093002e26f427291f72c3a456202fd165240e048c8fd4031800203740018093006e02a43e8880f0fa6247c070805f03aa00c43558bad169e2f245da80872c622dcc44b80a5121a0ae45ca94972d1100c604991f1006247f202fc00101ba000c049803701521f44938805f0e5a481425591f880bf000406e8003012600dc31d807b2ae6000400b80dd0006458c255915c8087000406e8003012600dc07084f101521f4440787cf078213d405684c301464fb43e585b7132e005c05f8121014e248c5d18ba9173a2d645a6805f0382056c17983c5008601d406781c7041a1e44216845503aa21742c9859511ba210c358863b0d5d017e00080e10126037402f8002810b02e4058405fa4fa021402f946c817306a404940b18002005c07080bf015a007c4cb84f10986028c18a828d052a09bc27a93ed0b6e03740018093004a048401b80a90f9e1f441e0880f24e2029449881d501620bcc1c080750286033c1f596870aa902c600080dd0006024c01b80a7002e49f419080d300be01d416e81c703da02241e29243041a109c0ad845510b612a447a926903ae104c20c8bcb2b022e3a052c00101c2113418795470419028e00082f701460292012c00101c248ec1bf83790d921af43d980b9004902b609a800081270004070913b0002024c07082f70146029426184f0812b1c54644955b1905024e00080e1247600048e980950126038489d907e812b000478580010126038400b8095003e02fc83c40958002024c07080952476421204ac00109be11ac04980e1002e02b426a903d0ac613d42db8095210d02b69c78000812b19140e580ba8127024c0568001002e038405f94f3012a474c06e8003227613d481d906f210241dc2db8563017a138405840ad8002038417b913b051a0212049c001002e038405f94f3012a474c06e8003227602b483780bd012502fe0008537299502f6255913b20ed02b689d904a814b02f400040858002038400b8084812b000407080170b1e025403c88eb14c2215a04ac00123a6038400b80a5015a13c404a84c3017b0bdc35340bb8ece3862056c00109be11ac05685a723a6037400180bb095602f205dc00109be11ac05685a723a602ec05ec13320e902ee00080e109ea16dc8e984df015a159c058d63700020374001803d08d616ac0b5926d0bae18fc4038137223e40bc8ce9050815b00042d3858f23a6005c06e8003207240dc23584df007a12ac2ae93a7203a18fc0498afb2bc640c44309035051a5aec0b540a58002163c05182f72ae9028e00080e1002e0d54b744095a07241ec0e581950c761394588889b0e5a41f2049c001056608540708017104e4994170826f010b5ba419180d300ea442203ec085000101ce678800080c30dac9c3405d9e22000202dc74b13bd015e4cd80571b3a1e246cc40578f061e546cd40559292254c02a879f0f2e35ca02ac9531aea1e946dc404787ca259a022d2bb041100fe32281748063000406e9433000500a6000836b06ee076c6ed40258002048407089970de21eba00bc00101c252440008047008a04840708033003e00944cb803f002e129ca6588eb28b654ec1c0853b0a861504aba85a7050a00a4018805508b246941d583492cdd0156b73875f148100c607e8021027e272cb7382dd170a15ec23395770d5625aa010c3470061005e000805506da00fc2db8045024203840198025132e13c414287230982130c02186372a6e0bdc35380170492175c01080d3060e1c6c1d082ad2be65b9c0c48555031a142491f858c80ab000409080e10066007c012899707021c4435e86c90e1a169c3d980b90c59011e00080e103c20fb42e083e901a61cf417b92e0808b0004070949100020484070801f004a265ca79804527ae532c27a897d11d6516ca9d85210a8216dc0e395750002037400180470aba0154842908700ae41c202ac00101ba000c02a920d046647da02ac55d00a9015e322876709ca11a40ba40558002037400180371262263422c8fe2808f075483f943103521f445218930808b000407094f3024200cc00f8025132e0374001803f0b6e1704022953705ee0a7401080d307020a14278832915fa071c39183070982130c2eb86a7299a3f8c47b87652be615540c48509031a011c0ea907f23de00dc09540478aba161c44d889f110a21942cf817109be47a2022c00101c253cc090899700860db435e86c90e1a1ecc05c8bc280870e041428a92807f011c0004039800217040df4033800201d40ed80ce805b002426184cb0b9a062c39f8654804f000426a857100b5009600080e105e6077c069401f98b6000200bc0170001006e6068c0b0f0e2faa00bc2f70645004600080db0325003ea748d5520b5002e9eb80008013028c000c017001e002c1d480250e960aac0128745002e002c1d4800100124de426a801b0cee19d415686390c96555c3e987b5003e11a400883d1054d007e00f80010012) (q (ReplayFast.packedGroup 6 0x1574a82872d2c9205640d28107037603aa029c7cb006a000ca188107010a02b444d8f4700a6037c00880f0815b48ec086405389ae014444d872d031a4a2c0d280ea806b03ec09080bd032605ec075923b01ae00d40d2810d2ac2041a020c01500a6041c06f80b3002a0ab416880ad0206010400a85bb0339010600a8053020e067c0d48041015e1f449388ef32bce1b943a280bd00061f2c91884d5002a03b4077815b02aa53bc07881cb02f24e140bb83b501ee214428980e311162ce43fe85d704e250720cfc0850b7e06a426a8015097e072c54280f0833b53bc07840b3a4760214156801501f60484086819d006a05ec059419d835202bc3e892711e8e1cb406f814301e106560d4819501b505967a3808480b307140e080590cf1012602488c4802f031400580e8801f005c0074009801224e2000c1650001019e033800081eb005c07a419b802e58fc000419783ce00020a4c017029105760ae8000831f00240c740a1802e0282038c0710001064eb318000800b002400240b5802e02d2032c01700c904ee09d80008323005c4bd418b802e2b6a0c4c00913610616af7800083071bbc0004181802e2b020bfc01709f1035e06b8000816f002405b417d802e0c2a0bdd245000105d600b8914802700240094173802e45d20b8c3b7000105be004847282db005c4b64169802e25120b1c01720bd057e238800082b3005c0cb414f802e13da0a5d0b10001051eb068000828b59140004143aa3200020a0d4cb000104fe48180008273522c00041378012106a09ad51b000104ce00b9558826300241fa40d181a20002095ca730001049650780008247077c000411d802e471206ac0d50001045600b8e8480eb01d40004113802e4522088c01720b5043e00b9110821b005c8d8410b802e46e2084c017237d041e00b9054820b005c7114101802e3bea07dc0171dd503e600b91c081e3005c8d740ef802e3b92076c0171dd103ae00b910a81d3005c88740e7802e3a02072c0172225038e00b91b281c3005c17f40df802e451a06ec0172299036e00b903281b30bec00040d3802e1182067c01708c5033600b82da8197005c8dd40c7802e46da062c0172219030e00b91ac8183005c77840bf802e0a6a05ec0df000101b603680008177005c82140b9802e45ca058c01722ed02b600b916e8157005c8b840a981a60002052c0cf0001028e93e8000813f07840004091819a000203fc01720b101e600b905c80df005c8104069802e415a028c0db000100ee03c80008057005c1ff4015802e00ac00b80010272024c01d85f700a2000c269801500d2416c77d91c5006e50bca8d87cb23724de45429111237e0c14adf914d0c72257c0ae4069802e000400a8093007617dcae285d7005a2b34a8d85b72b524de48ba80170bae1d2c56d860720b2415c2ae846b09be298a016c01722ee417415f81a900fd0056000801700121a0409c803b0bee014400185d709a616fc0348037035250bc3e987d1123e235c40792711e823bec01685092dd6121c888801501e655240e380d505c256a48df876709ca0244790914d0f3a257c3368696805b00240008017007617dc77d8051000600dca1787d124e21f3c3f781a90272023c2c6942d237e2a1c8a681cf2a320784888806f01da00b2034c017000216fc049803b0bee175c82d8f411192203c9388f472066027c284806917820634a8989bf20b1027e00b8001012600ec2fb905f1c4604e42fd85eb00a2000c26996eb090e544c81080191e42552482c8101038e17044e083e881275754000407b80122af200dc01b00f630643cf8bf480f71e143c98bf280ef000403b825f24f901ae00b81ab032d018600b8369127d010e00480011272027c069403b89a62a1400b84d329f2146401d80430a2a5434469937928aa45d416c8009157a142409084ed0a8e018400b8001034618b430989fd1c820572030c1bd294252dc61c8c3b187a1e540ea89e1210d010e000803b09a6122400a923b150a06440cf403b8002002400b803b29f2145428c84d32a1a4de4090945509da2a142a3816500c208fc4a281a30c5a072496b932704c20f14abd84750832101414d816f070600aca7c84d309da15242a3804300d6024c03d8201182501ee3c68d45181e36dc03d8d5681272fbc6b68d331ae635241ca92c3071101ae03587890f2235bc5f88d351a9601ee1c49589086501ae0358d4f1af635c45fa8d3907121b74176406b8f46080460b4043a9f2134c2768547008608bc3c887a31915018626980ab09d900eea7c84d309da151c31b80090002005c2698489002a024c06a94f90a3213b455e8a8502ca151ca7985150032543446993790242515411f8945034618b401d826105360184035807b05be0f3a049c01709a653e427685472a1a515431b84f7142900a600b93db0051021600b802a80d7000400b806b01aa077c03d82d9002e10846e6842280f7002439f81810ba21b5a035c001002e0334134818280bf005c16c403ba9f2151c31b8009002e134ca7c937911a606f40e28519157a151c28a8489002a54340909455128a13dc11f82d90012000400b8711083a3b0439f80d5107200ea021d4f909a6010c2ce8c6c808731a4a7c950d11a651549bc84d30006010c628805f136e2f5202fc01700021cbc479897f07161b740ab86e103de) (ReplayFast.packedGroup 6 0x66a006c0930019004e00280668023168c2d4813701510036009801f00d200ac03f855d09be12ac008800d007a48ec04281630222328c28480350e5a06340ca806b1ebe02d201ac01f08d24fa2015c00d22750046008801300de135c00684f0802702140088013005603a42dc855d001a48ec02d810e8057004c00880c500c6007c25580e7014e00f40c5943109724cb43e587cf0fa21424285850d10da0f04938808b2c9e054401540138026004401c800d2475004e00680132476042a009d4310fa249c432b8040801b004401a800d002600e4a1887d124e201060d4810b008202147a3872d0226050c063404182160564a8280c70b82019201cc063003e12ac01e8469286206a43e587cf0fa20d0425c932d10da22141e092710a161434b2783f30722055401c84df0b7656fc7908495064e171432d87290d76096c45c82191106212c3b487a92c361f9a01cc01f28621f3c1e083f302aa0544b27826f095606a499685d709721434285850900c60d04020810911ca02e4042928100720d340ac404182a250c43e892710f9621b40d4802b80c6007c25585c10aa2021429087471882126a009c00d006a0144008801f018a039c08a810f0956018c0c5943111ca12e499687cb0f9e1f44284850b10da0f04938801307e603a40a885c10aa2021429096490966125a006c01f006a014400884d5001a0314255818b28624cb43e587d10bae49c4a7780e92b7e1fe47904013a8621f4493887cb10ea56fa006c013003e09bc01a94310f9e0f04b2780c10fa249c43e58885010a16fc0d484d5007a020409094ef018e003479081590e8a0e740a7802b02d202dc01187230c52065c6d181c70362032a009c035003e01042558013157226cc3e140418026021426a801f006a00f409080c1286206a42df87d124e253bc27680c7001a023c79081590a121d141ce80ab119a18dc33a871f0a82132c9849328807306a4a1887d124e21d1c3e5886d00c612ac31788df064e125c2e1870a8027021401a801f007a512c2db803902b2004c0af855b1319004e00f803d006a0214a77944b0b6e056400684ab010203d400080130a9a151c39180410c62175c2fc92a52c264cb2006c00d018d00e6a778035003e00e40638053137a032a029c55d289616dc01a801f007a06a4944874528621f3c432808101ea1354090815f1672175c2f485f507663904043860d022500e6a258035003e12ac029803902a215341f986370f86175c1cc4053803e12ac04080f5289653bc04280350002004c02090d30c61010638f944b0a82151c00f84ab010203d4a7784d5006a0484305862501fe0ab4a5f87cb10da1264a9780a101f1004e0908635062a18dc02b837b06d20dd413486170bea004c720807c8073512ca7784d5003e057c55f803921a618da01cc5470c4a2bd459c960f16d900d60288011003e00f40908069020a01bc2558063006a0fcc046815104de00e402084d529de01fca2584df00e218c431b860b0a8e150438f832701fe21cc41d805315ea583c59c4071a9de01fc26f944b04de007c255803d0bae05ac430886d110a1264305863500a62afc0af405380fe021403c800102a61d9c08d81fb1abd01060288111007201440348063003e12ac01e8035011a09bc1f98151002201bc042804102d6219c9388f4701b606dcae380b48083007c2eb85e101760d34ae39281032a1424450403980a201a400f84ab02b200e4088875101a605fc3af8d5c80730144035815900d2007c01e80390bae05ac433927129de010403f403980a201ac0ac806900c6007c255803d006a023401c94ef00fd00e6137801f0956137c020889b10da2b7201ac05100d2007c255801100de00f404087c30f822714431886d02d632bc284803500fe137c2dd84990c1600e40ac806b00830fc4042403980fe15742eb8885020a048401c811109aa0104318862d010a053c0158723016e065c6d181c7036201e2020c4d5003e11a461b82d11ebe063452f80da8073032400f40358f862714028801100de00d406d94ef02ca044201ac5c100e1009666e95750151004600f80110106004400f850f011e024c0344011803e143c01280c7034a53bc0858035002201a4a1887d124e24f7c0424035804a031c00f8d2d022601a497b933728e100969e3801f802a009400f913a804b03c4012810709ae007c2784025804a00e40014025824a071c0128885010a06c402080e3114a1f5401a40418aba007cb2480ac807306a4a1887d124e2010401c810c808348ec00fc01f0082014408380bd000600dc0d490b5010901060718041026a030a020c01f0cae014408380bd000650c43e89271101e1f3c1e087d3123e00dc0d4802510da03bc031804101e2170404280652c924f7c3a38f470966157c06f814b02861484075849d0a22055c04488b90cc501060d480398e5a021200fc10d0072038c0ce80850b7e13540288107017a000ca1887d124e206a4012888501f604842ae84e50ece007c62b8f210b32037c28487450a42009c0a08507018656fc31c8df28073043404285bf09aa014408380bd000650c43e89271006e06a407d812102be156c09e898d0b120ab40ac8745167253bc0788abf0c2617d472080df0082072c57280ea804b1f2c01c8051017a00940834039810a014c44d923b021a3d1c06f803901e2))) (q (ReplayFast.packedGroup 6 0x1bc345807e8013000c2d484eb001100460c883a1000e004401780870086253c3cd87971b25010e0c883a1005e021c6c48191074200bc0438d870f2a06441d0802f010e3612017c02f181630243ca8c06805f00bc60a87a1182100be3cd8797181d00460038011087a00bc0c883a102ea034c00a8043013e1dec1de8f61029a1562021c1ed0b5a155a01fc3a3032100ae0c2800c800f001c012c00300e204d40064007800601c400384eb00560124012803f012a007c0068141028e1514312808c807f000c01f8070804b00ac003800300e2009401fc7170746064400d40258f361e9c0018071012a0094047402b8006001c275802b1982010c664816d117d00ae001800709d601c40158d85010e0094603402b800e135400184eb001e00ac038804d0f3e00fc012c5450049013626a800f009a05246ba83a3032207e4653404d800601c43c2804d012a021c5f7854b0afa3582026c3a302da06440998ca903f2321a015c02b1a0a33e43cf878519ca05b4683402b800601c4028802b19fa0472023c0470005012600180710a7a0092015c6ab022216fc01e40078056001a00dc13f0019001e003801b00061c5c21e813f008f00340384043999633243c28cc08037011c00d8042808f027400dca850311001e0018071006600140158049001a001c0a080870a8a006a021c943008d001e0038d5d0136357a003c0071b121e4c6ce40078f0e001a01fcc111b2a021c6644005816e00143bc40338746033a015c00300e21504012c14100190066a51824c8007000c91d800e802325e43d54003802200ac0014011809a006400a80110066009405483bd0d9e05344aa817500a60e842aa81350a7100ce00880190232014c01f83a11282022449a808716a200c45a9401180321c3402d872300fa004405580730a9a00cc0a2802b00d900ce04981bd006604841c0807700560222008c07d0e46016c386804d0032004405980930242010c01284d501a202a402f808b070206f403a806901460294121823b02dd01f6391870d009a024c09094a100fa0094054808a80fb024ca50803300b61c3400c812101561534015806d0112051403e4069883e1dec039405b8746014a026c0190022024c2e080690256528405a8b5d00a60e8c4b74019802202cc049840f083200642e0812b29422d5c5ae87930f4a2d9c5b180a7119500660598011080a10642078093015a13c426084d5016200ac090806d0102029402d8019009a2e32059c0b324761d7a059c0b30172135c6968042817302cc06980110daa071405a804309aa033205ac5c112e902ce06980930daa071403940b18d7a1b1c3ac40a98896036405440adaada235405440ab81562e6c5cc8785172502ae0558bcf0f3e2eea055c7870f262ee2039cb6716ae1e1c5b2404d831a0662001c073009a000a009cce70f1500460088b8700262dec3c88b808027014c01f8012802302ac008804281572e0426a80ab16f61e8c3ce8b8311962e12055c04100a6004e1d08b4916d62df404380888023004c00884f2814f1354009801123b102861b68379019d027604e80470f3e1e4c6de409d808e35dc3c28d7481371e146ac40838c2a051a03ec07d01060e0204cc1750e2e442406a405382e2033a01fc171007d013e3a585b90aba11a427293cd0c765a7a025c36506de033a01cc13103e9003e00782ad00a2014c015804a801f05cc00a817d001e0ae40908101009e00340058109026a26f408e400f82220414090863f002a05f4234800f02e6013c006800b028204d403f852100f213942dd960514d2036c01c806e809f01b40388081009e016c052409589d6025404285bf133d0256038800d028213ac04c85ad0896026c04a8084813701c40068731026a1dfa04cc071001a051c09f826908921a840704095812a478204bc629028e003204ac9470f4e1e6c6ae408f97e6021c65c408d811a1e74a528da8811b2fac0438cb4811700cc0688380810301b403880a280b7016c1d2800280c7020405f400380c6000a02dc05b0005022604e800281070a64001407d850e000a039c1670005012e0258002809b01340014071817a000a027c04f000501b6036800280d716e4096406982760712018c7450061019e1d1811e80cb06a4097401380260622014c3730051018e036809680b701b404c4059813e519a029c0512451010621f803f873e033a01ed4310fa249c43e58885035200340a0800b0a4200ec4ae8035003e00f401f8df9216a042201fc11d0e5a03e201ac02b00a20034692803b003e048426a803512ba512c03c8141028e197c0d494310c2a1f44938800b0a620174039854101f202140c480530c5e03940ac8041024d00d6006800b001a0504290865f28961a0426a801f00560144234805d00e615040428189006a056402c807f09ca15743b3803e80b30034042944b02821504039805d0a62051c30a865f09aa3494246801f024206a4020812700a626f400b4053a8621f4493881a902ae143c0b080f28083021400681470c2a135469281210bea063c99483c7012a04cc3f840358d020624042802b00a2007c01e83c503561144069803502624b7495b809b18ca1d9c0e081c500b201fc07e8181286226343e987d10ab6214c407811680733d7c29f95c6806b0f1c042402d803e047405885e1005900ae006803b12ba) (q (ReplayFast.packedGroup 5 0x1d142df80651de6037402c81088013001400382ad0006006c038800b006e02bc3e89271000200240fa8419002a1d142df96490c0e4f7c00f84bb08f613ec4c5400b800a024c001807100021d1400f800d026a002c03c801d00fd001600d80050126000400487590df2003c7af8194801f024c0c54009800e000c00a8001026213ac398801300e2106420a8093001a0504004853d0a8a04a40c583130b7e319c3c88c7e800f00940008005000e006c00886fb0eb21cd43998731001e024c20b834d08020cc4058800302ba13ac00b94a1051200a40c3812304a9005e61a8c390f1e30fa009c00309d60f5a008c005000e518400080190022005c3ff40118036003c0018071000a001c1268013012e0042009c0150036003c000813103ea004a00cc003004201c200bc183289d001e00d80010dee1d6400787310e661cd40ae80110c4a001a00ac01b002e00040588705000a000c208840b081e0fec09080230032009c37b818f098213ac0078187228a22f400a862b149e0262013d461049a0e1406a40198002103c205801b000a1cc4020801880470484000840f0816006c00b80b10e0a00140c8803f073e003c12686f7031e1d6439880108037000c03880010eaa1d5c0068d250035004e0098ceb1a121e8c68340158142048400087050eb201ec4fe87310022263c0194011800613ac45e4005804a000c038800500021ecc00887550eae006c0064011800a005400096db00460044010800300a2007c01685bf007a0444027807e8047000400184eb007218da00dc1210035005e3608000802300043ff8303027200ec0064005800200143ff830302720dd41b3806300d90016008836506da005c00080050eaa1d5c006801b810656bc0a0400580220e9c002800300a2005c00f800d005a050429083d70b6e13ac01e81110d562a144ce806b00fd004600b806304c2001e0a38046800b0e7c0308063002d00060028001073e064400b8385003500160018071001a001c000803b00120f1c09a818902720012004c629028d001e0018071000213ac04b80548003000c0388007002201540038011078e000c00484eb0b82008c01580008043002c0064011804a000c0088017001a1c5c09f401780e2000a008c00301220204008800903220e84003802f002e2f8c0188be0802f001c008800903220e8421e8003012205d4069804b0142015c02181ed002e5034013863700ce149c2988140802f007c00684ab00ba04d40ab802101ca005cb50810e8087000c2758a84805f00440048007005e021c02b402f801a000c02885c1003e16dc0c883a1087a071c0ba80d303da0174010818b008a) (ReplayFast.packedGroup 1 0x42800300e2000400280350ebd00160048005000e0ab4001801b00e2002c01b80af0fa249c400084050832)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41524 : (runProg 6 (evenMask 217) (s41524,get4 s41524 0) p41524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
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
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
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
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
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
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h46 h52 h80 h85 h103 h104 h108 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s41524 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3441,Z6881,(R u1 Z3 1)⟩,⟨(R u16 Z789 16),Z4320,Z7794,(R u16 Z789 16)⟩,⟨Z1533,Z5033,Z1533,Z1533⟩,⟨Z2584,Z6022,Z2584,Z2584⟩⟩,⟨⟨Z141,Z3663,Z7029,Z141⟩,⟨Z1018,Z4486,Z1018,Z1018⟩,⟨(R Z1735 u38 38),Z5181,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2806,(R Z6185 u24 24),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z450 65),Z3873,Z7205,(R u65 Z450 65)⟩,⟨(R Z1197 u85 85),Z4646,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2093 121),Z5497,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2982 121),(R Z6487 u24 24),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z660,Z4136,Z7519,Z660⟩,⟨(R u91 Z1393 91),(R (R Z4809 u8 8) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 Z2345 46),(R Z5760 u100 100),(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3265,Z6728,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3512,(R Z6905 u24 24),(R u65 Z25 65)⟩,⟨Z883,Z4366,Z883,Z883⟩,⟨Z1550,(R Z5069 u120 120),Z1550,Z1550⟩,⟨Z2639,(R Z6055 u24 24),Z2639,Z2639⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3746,Z7057,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1051 21),Z4526,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5274 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2850,Z6227,Z2850,Z2850⟩⟩,⟨⟨Z504,(R Z4008 u8 8),Z7248,Z504⟩,⟨(R Z1251 u120 120),Z4690,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2170,Z5571,Z2170,Z2170⟩,⟨(R u108 Z3094 108),(R Z6531 u128 128),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u16 Z682 16),Z4170,(R Z7633 u24 24),(R u16 Z682 16)⟩,⟨(R u91 Z1426 91),(R (R Z4862 u8 8) u100 100),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2407,Z5800,Z2407,Z2407⟩,⟨Z3281,Z6753,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R Z6931 u128 128),(R u1 Z41 1)⟩,⟨Z924,Z4410,Z924,Z924⟩,⟨(R u91 Z1590 91),Z5102,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 Z2712 37),Z6101,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z320,Z3792,(R Z7113 u24 24),Z320⟩,⟨Z1115,(R Z4560 u100 100),Z1115,Z1115⟩,⟨(R u101 Z1891 101),(R Z5399 u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2932 121),Z6357,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4052,Z7310,(R u91 Z544 91)⟩,⟨Z1330,Z4726,Z1330,Z1330⟩,⟨(R u108 Z2255 108),Z5636,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3150 121),Z6591,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4212,(R Z7680 u24 24),(R (R Z721 u80 80) u110 110)⟩,⟨(R Z1498 u85 85),(R Z4892 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z5882,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3351,Z6795,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,Z6982,(R u1 Z89 1)⟩,⟨(R u91 Z971 91),Z4446,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5136,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2768,Z6150,Z2768,Z2768⟩⟩,⟨⟨(R u104 Z389 104),Z3832,Z7142,(R u104 Z389 104)⟩,⟨Z1148,Z4602,Z1148,Z1148⟩,⟨(R u37 Z1970 37),Z5443,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2950 57),(R Z6450 u24 24),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4106 u120 120),Z7368,(R u108 Z595 108)⟩,⟨(R u27 Z1369 27),(R (R Z4764 u8 8) u120 120),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z5721 u120 120),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R Z3209 u110 110),Z6702,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z765,(R Z4274 u100 100),Z7730,Z765⟩,⟨Z1514,Z4950,Z1514,Z1514⟩,⟨Z2560,(R Z5982 u24 24),Z2560,Z2560⟩,⟨Z3390,Z6834,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3449,Z6885,(R u1 Z10 1)⟩,⟨(R u16 (R Z799 u8 8) 16),(R Z4330 u100 100),(R Z7847 u128 128),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1538,Z5039,Z1538,Z1538⟩,⟨Z2592,(R Z6027 u128 128),Z2592,Z2592⟩⟩,⟨⟨(R Z162 u8 8),Z3670,(R Z7036 u128 128),(R Z162 u8 8)⟩,⟨Z1026,Z4502,Z1026,Z1026⟩,⟨(R Z1761 u100 100),Z5190,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2816,Z6190,Z2816,Z2816⟩⟩,⟨⟨Z471,Z3883,(R Z7227 u24 24),Z471⟩,⟨Z1228,(R Z4660 u120 120),Z1228,Z1228⟩,⟨Z2117,Z5507,Z2117,Z2117⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6491 u24 24) u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z669,Z4144,Z7528,Z669⟩,⟨(R u27 Z1397 27),(R (R Z4816 u8 8) u100 100),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 (R Z2353 u38 38) 46),(R Z5772 u100 100),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨Z3269,Z6732,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3519,Z6912,(R u65 Z29 65)⟩,⟨Z896,Z4378,Z896,Z896⟩,⟨(R u27 Z1554 27),(R Z5084 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2682 116),Z6064,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3752,(R Z7067 u128 128),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4534,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z1817 u103 103),(R Z5309 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6246 u24 24),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z508,(R Z4022 u8 8),(R Z7256 u128 128),Z508⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4698,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2193 u44 44),Z5587,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z3110 57),Z6550,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u46 (R u16 Z686 16) 46),Z4180,(R Z7641 u24 24),(R u46 (R u16 Z686 16) 46)⟩,⟨(R u91 Z1430 91),(R (R Z4867 u8 8) u100 100),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2418,Z5841,Z2418,Z2418⟩,⟨Z3317,Z6761,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3578,Z6950,(R u1 Z45 1)⟩,⟨Z929,Z4418,Z929,Z929⟩,⟨(R u91 Z1597 91),Z5109,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6106,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3814,Z7118,(R (R Z324 u5 5) u8 8)⟩,⟨Z1135,(R (R Z4574 u100 100) u120 120),Z1135,Z1135⟩,⟨(R u101 Z1899 101),(R Z5413 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2936 121),Z6366,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4066,(R Z7334 u24 24),(R u91 Z555 91)⟩,⟨Z1346,(R Z4736 u8 8),Z1346,Z1346⟩,⟨(R u108 Z2262 108),(R Z5659 u120 120),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u46 Z3166 46),(R Z6600 u128 128),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨(R u16 Z726 16),Z4242,(R (R Z7687 u24 24) u128 128),(R u16 Z726 16)⟩,⟨Z1502,(R (R Z4900 u8 8) u120 120),Z1502,Z1502⟩,⟨Z2511,Z5958,Z2511,Z2511⟩,⟨Z3359,Z6803,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,Z6990,(R u1 Z101 1)⟩,⟨(R u91 Z980 91),(R Z4456 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5142,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2777 u38 38),Z6158,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u104 Z398 104),Z3839,Z7165,(R u104 Z398 104)⟩,⟨(R u21 Z1164 21),Z4610,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1974 37),Z5462,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2954 57),(R Z6455 u24 24),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4114,(R Z7391 u128 128),(R u108 Z607 108)⟩,⟨(R u91 Z1380 91),(R (R Z4774 u8 8) u100 100),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2313 101),Z5736,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3231,(R Z6709 u128 128),Z3231,Z3231⟩⟩,⟨⟨(R Z771 u80 80),Z4282,Z7738,(R Z771 u80 80)⟩,⟨Z1519,(R Z4969 u100 100),Z1519,Z1519⟩,⟨(R u116 Z2568 116),Z5990,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3410,Z6839,Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3475,Z6891,(R u1 Z17 1)⟩,⟨(R u16 (R Z803 u8 8) 16),Z4344,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1542,(R Z5052 u120 120),Z1542,Z1542⟩,⟨(R Z2619 u52 52),Z6032,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R Z167 u8 8),Z3716,Z7042,(R Z167 u8 8)⟩,⟨(R u116 Z1030 116),Z4510,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1773,Z5211,Z1773,Z1773⟩,⟨Z2826,Z6213,Z2826,Z2826⟩⟩,⟨⟨Z480,(R Z3978 u8 8),(R Z7235 u24 24),Z480⟩,⟨Z1233,Z4670,Z1233,Z1233⟩,⟨(R u46 Z2136 46),Z5539,(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6514,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z673 16),(R Z4152 u100 100),Z7536,(R u16 Z673 16)⟩,⟨(R u27 Z1402 27),(R (R Z4849 u8 8) u100 100),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2389,(R Z5782 u100 100),Z2389,Z2389⟩,⟨Z3273,Z6738,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3525,Z6918,(R u65 Z33 65)⟩,⟨Z905,Z4386,Z905,Z905⟩,⟨(R u27 Z1565 27),Z5091,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z6084,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩⟩,⟨⟨Z284,Z3763,Z7086,Z284⟩,⟨(R u21 Z1101 21),Z4542,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),Z5361,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),Z6274,(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩⟩,⟨⟨Z512,(R (R Z4034 u8 8) u120 120),(R Z7264 u128 128),Z512⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4710 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2198 108),Z5601,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3132 121),Z6561,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u46 Z690 46),Z4186,(R Z7649 u24 24),(R u46 Z690 46)⟩,⟨(R u21 Z1455 21),(R Z4875 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2430 u103 103),Z5850,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3321,Z6768,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3602,(R Z6958 u128 128),(R u65 Z65 65)⟩,⟨Z933,Z4428,Z933,Z933⟩,⟨(R u16 Z1622 16),Z5116,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u101 Z2738 101),(R Z6121 u24 24),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z349 u103 103),Z3820,Z7126,(R Z349 u103 103)⟩,⟨Z1139,(R Z4584 u100 100),Z1139,Z1139⟩,⟨(R (R u101 Z1904 101) u103 103),Z5417,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u121 Z2941 121),Z6391,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z565,(R Z4082 u100 100),(R (R Z7342 u24 24) u128 128),Z565⟩,⟨Z1352,(R Z4749 u8 8),Z1352,Z1352⟩,⟨(R u108 (R Z2271 u100 100) 108),(R Z5671 u100 100),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u46 Z3178 46),Z6682,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R u16 Z732 16),Z4256,(R Z7696 u128 128),(R u16 Z732 16)⟩,⟨Z1506,Z4906,Z1506,Z1506⟩,⟨(R u121 Z2525 121),Z5963,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3376,(R Z6819 u24 24),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,Z6998,(R u65 Z117 65)⟩,⟨Z992,Z4464,Z992,Z992⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5150 u100 100),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2796,Z6162,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z411 1),Z3858,(R Z7172 u128 128),(R u1 Z411 1)⟩,⟨Z1181,Z4618,Z1181,Z1181⟩,⟨(R (R u104 (R (R Z2060 u100 100) u103 103) 104) u120 120),(R (R Z5469 u100 100) u120 120),(R (R u104 (R (R Z2060 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2060 u100 100) u103 103) 104) u120 120)⟩,⟨(R u121 Z2974 121),(R Z6460 u24 24),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z621,Z4122,(R Z7503 u24 24),Z621⟩,⟨(R u91 Z1384 91),(R Z4793 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2322 101),Z5742,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3252,Z6714,Z3252,Z3252⟩⟩,⟨⟨(R Z775 u80 80),(R Z4298 u120 120),Z7761,(R Z775 u80 80)⟩,⟨Z1525,Z5009,Z1525,Z1525⟩,⟨Z2574,Z5995,Z2574,Z2574⟩,⟨Z3417,(R Z6847 u128 128),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z6899,(R u65 Z21 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4358,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1546,Z5056,Z1546,Z1546⟩,⟨(R u116 Z2626 116),Z6040,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R Z190 u100 100),Z3724,Z7050,(R Z190 u100 100)⟩,⟨(R u116 Z1035 116),Z4518,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1788,(R Z5264 u120 120),Z1788,Z1788⟩,⟨Z2832,Z6223,Z2832,Z2832⟩⟩,⟨⟨Z485,(R Z3990 u8 8),Z7239,Z485⟩,⟨Z1241,(R Z4680 u120 120),Z1241,Z1241⟩,⟨(R u108 Z2157 108),(R Z5550 u100 100),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R Z3074 u52 52),Z6523,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u46 Z678 46),Z4162,Z7559,(R u46 Z678 46)⟩,⟨(R u91 Z1422 91),(R Z4857 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2403,(R Z5786 u100 100),Z2403,Z2403⟩,⟨Z3277,(R Z6747 u128 128),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3564,Z6923,(R u1 Z37 1)⟩,⟨Z909,Z4402,Z909,Z909⟩,⟨(R u91 Z1580 91),(R Z5098 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2700,Z6094,Z2700,Z2700⟩⟩,⟨⟨Z296,Z3780,(R Z7094 u128 128),Z296⟩,⟨(R u21 Z1105 21),Z4550,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1883 37),Z5371,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 Z2928 57),(R Z6290 u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4044 u8 8),Z7290,(R u27 Z528 27)⟩,⟨Z1307,(R Z4718 u120 120),Z1307,Z1307⟩,⟨Z2222,Z5607,Z2222,Z2222⟩,⟨(R u121 Z3142 121),(R Z6566 u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z705,Z4202,(R Z7657 u24 24),Z705⟩,⟨Z1476,(R Z4887 u8 8),Z1476,Z1476⟩,⟨(R u46 Z2438 46),(R Z5869 u120 120),(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3331,Z6776,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R Z6977 u24 24),(R u65 Z69 65)⟩,⟨(R u27 Z941 27),Z4436,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1643,Z5125,Z1643,Z1643⟩,⟨Z2755,Z6128,Z2755,Z2755⟩⟩,⟨⟨Z382,Z3827,Z7134,Z382⟩,⟨(R Z1144 u85 85),Z4592,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1937 101),Z5429,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2946,(R Z6397 u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z577 16),Z4094,Z7359,(R u16 Z577 16)⟩,⟨Z1357,(R (R Z4758 u8 8) u100 100),Z1357,Z1357⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z5710 u100 100),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z6686 u128 128),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z739,Z4264,(R Z7704 u128 128),Z739⟩,⟨Z1510,Z4914,Z1510,Z1510⟩,⟨Z2547,Z5973,Z2547,Z2547⟩,⟨Z3384,(R Z6827 u24 24),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3656,Z7006,(R u65 Z127 65)⟩,⟨(R Z1013 u52 52),Z4472,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1712,(R Z5156 u100 100),Z1712,Z1712⟩,⟨(R Z2802 u120 120),(R Z6167 u128 128),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z429,Z3862,Z7183,Z429⟩,⟨Z1193,(R Z4636 u120 120),Z1193,Z1193⟩,⟨(R u57 Z2067 57),(R Z5490 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2978 121),(R Z6482 u24 24),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4128,(R (R Z7511 u24 24) u128 128),(R Z642 u5 5)⟩,⟨(R u91 Z1389 91),(R Z4798 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 Z2335 46),Z5750,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R Z3259 u128 128),Z6720,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u16 Z781 16),Z4306,(R Z7768 u128 128),(R u16 Z781 16)⟩,⟨Z1529,(R Z5020 u100 100),Z1529,Z1529⟩,⟨(R u116 Z2580 116),Z6017,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3432,(R Z6855 u128 128),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3443,(R Z6882 u128 128),(R u1 Z5 1)⟩,⟨(R u16 Z790 16),Z4324,(R Z7795 u128 128),(R u16 Z790 16)⟩,⟨Z1534,Z5034,Z1534,Z1534⟩,⟨Z2585,Z6024,Z2585,Z2585⟩⟩,⟨⟨Z151,Z3665,(R Z7030 u128 128),Z151⟩,⟨(R u116 Z1019 116),Z4488,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1737 u38 38),(R Z5187 u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2811,(R Z6186 u24 24),Z2811,Z2811⟩⟩,⟨⟨Z459,Z3875,Z7206,Z459⟩,⟨(R Z1198 u85 85),Z4648,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2102 121),(R Z5503 u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2998,(R Z6488 u24 24),Z2998,Z2998⟩⟩,⟨⟨Z665,Z4138,Z7520,Z665⟩,⟨Z1394,(R Z4810 u8 8),Z1394,Z1394⟩,⟨(R u46 Z2348 46),(R Z5767 u100 100),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨Z3266,Z6729,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3514,Z6906,(R u65 Z26 65)⟩,⟨Z885,Z4368,Z885,Z885⟩,⟨Z1551,Z5071,Z1551,Z1551⟩,⟨Z2646,(R Z6056 u24 24),Z2646,Z2646⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3747,Z7058,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1057 21),Z4528,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5276 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2853 u103 103) u120 120),Z6228,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z505,(R (R Z4011 u8 8) u100 100),Z7252,Z505⟩,⟨(R Z1252 u120 120),Z4692,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2181,Z5578,Z2181,Z2181⟩,⟨(R u116 (R u108 Z3098 108) 116),Z6533,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4174 u120 120),(R Z7634 u24 24),(R u16 Z683 16)⟩,⟨(R u91 Z1427 91),(R (R (R Z4864 u8 8) u100 100) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2411,Z5805,Z2411,Z2411⟩,⟨Z3282,Z6754,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,(R Z6947 u24 24),(R u1 Z42 1)⟩,⟨Z926,Z4412,Z926,Z926⟩,⟨(R u91 Z1591 91),(R Z5105 u100 100),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 Z2714 37),Z6102,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3810,(R Z7115 u24 24),(R (R Z321 u5 5) u8 8)⟩,⟨Z1132,(R Z4564 u100 100),Z1132,Z1132⟩,⟨(R u101 Z1892 101),Z5400,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2933 121),Z6358,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4054,Z7315,(R u91 Z546 91)⟩,⟨Z1331,Z4728,Z1331,Z1331⟩,⟨(R u108 Z2256 108),Z5641,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3155,Z6596,Z3155,Z3155⟩⟩,⟨⟨(R Z722 u110 110),Z4222,(R (R Z7681 u24 24) u128 128),(R Z722 u110 110)⟩,⟨(R Z1499 u85 85),(R Z4893 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u57 Z2490 57),(R Z5907 u24 24),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3352,Z6796,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,Z6983,(R u1 Z92 1)⟩,⟨(R u91 Z973 91),Z4448,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5138 u100 100),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2771,Z6151,Z2771,Z2771⟩⟩,⟨⟨Z391,Z3833,Z7143,Z391⟩,⟨(R u21 Z1160 21),Z4604,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1971 37),Z5452,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2951 57),(R Z6452 u24 24),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4108 u120 120),(R Z7369 u128 128),(R u108 Z600 108)⟩,⟨(R u27 Z1377 27),(R Z4765 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z5724,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R (R Z3210 u110 110) u128 128),Z6704,(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨Z766,(R Z4276 u100 100),(R Z7731 u128 128),Z766⟩,⟨Z1515,Z4951,Z1515,Z1515⟩,⟨Z2561,(R Z5984 u24 24),Z2561,Z2561⟩,⟨Z3403,Z6836,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3469,Z6887,(R u1 Z11 1)⟩,⟨(R u16 Z800 16),(R Z4332 u100 100),(R Z7848 u128 128),(R u16 Z800 16)⟩,⟨Z1539,Z5040,Z1539,Z1539⟩,⟨Z2594,(R Z6028 u128 128),Z2594,Z2594⟩⟩,⟨⟨(R Z163 u8 8),Z3707,Z7037,(R Z163 u8 8)⟩,⟨Z1027,Z4504,Z1027,Z1027⟩,⟨Z1763,Z5191,Z1763,Z1763⟩,⟨Z2817,Z6192,Z2817,Z2817⟩⟩,⟨⟨Z472,Z3884,(R Z7228 u24 24),Z472⟩,⟨Z1229,Z4664,Z1229,Z1229⟩,⟨(R u46 Z2122 46),(R Z5532 u100 100),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6492 u24 24) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z670,Z4146,Z7529,Z670⟩,⟨(R u27 Z1398 27),(R Z4820 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R Z5773 u100 100),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨Z3270,Z6734,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3521,Z6914,(R u65 Z30 65)⟩,⟨Z898,Z4380,Z898,Z898⟩,⟨(R u27 Z1558 27),Z5088,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2688 116),Z6066,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3754,(R Z7083 u24 24),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4536,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1822,Z5333,Z1822,Z1822⟩,⟨Z2861,Z6250,Z2861,Z2861⟩⟩,⟨⟨Z509,(R Z4024 u8 8),Z7260,Z509⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4704,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2194 u44 44),Z5591,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z3112 57),Z6551,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u46 (R u16 Z687 16) 46),Z4182,(R (R Z7642 u24 24) u128 128),(R u46 (R u16 Z687 16) 46)⟩,⟨Z1446,(R Z4869 u8 8),Z1446,Z1446⟩,⟨Z2424,(R Z5847 u120 120),Z2424,Z2424⟩,⟨Z3318,Z6762,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3579,Z6954,(R u65 Z62 65)⟩,⟨Z930,Z4420,Z930,Z930⟩,⟨(R u91 Z1598 91),Z5112,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2729 101),Z6113,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z326 u5 5),Z3816,Z7119,(R Z326 u5 5)⟩,⟨Z1136,(R (R Z4576 u100 100) u120 120),Z1136,Z1136⟩,⟨(R u101 Z1901 101),(R Z5414 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2938 121),Z6382,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4070,(R Z7338 u24 24),(R u91 Z557 91)⟩,⟨Z1347,(R Z4737 u8 8),Z1347,Z1347⟩,⟨(R u108 Z2265 108),Z5660,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u46 Z3172 46),Z6678,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R u16 Z728 16),Z4246,Z7688,(R u16 Z728 16)⟩,⟨Z1503,(R Z4901 u8 8),Z1503,Z1503⟩,⟨(R u121 Z2516 121),Z5960,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3372,Z6804,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,(R Z6991 u128 128),(R u1 Z103 1)⟩,⟨(R u91 Z982 91),Z4458,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5144 u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2778 u38 38),Z6159,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z400 u80 80),Z3840,(R Z7166 u128 128),(R Z400 u80 80)⟩,⟨Z1167,Z4612,Z1167,Z1167⟩,⟨(R u104 Z2052 104),Z5463,(R u104 Z2052 104),(R u104 Z2052 104)⟩,⟨(R u57 Z2955 57),(R Z6456 u24 24),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4116,(R Z7397 u128 128),(R u108 Z611 108)⟩,⟨(R u91 Z1381 91),(R Z4784 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2316 101),Z5737,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3233,(R Z6710 u128 128),Z3233,Z3233⟩⟩,⟨⟨(R Z772 u80 80),Z4286,Z7739,(R Z772 u80 80)⟩,⟨Z1520,Z5005,Z1520,Z1520⟩,⟨(R u116 Z2570 116),Z5992,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3412,Z6843,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3488,Z6892,(R (R u1 Z18 1) u5 5)⟩,⟨Z830,Z4348,Z830,Z830⟩,⟨Z1543,(R Z5053 u120 120),Z1543,Z1543⟩,⟨(R u116 Z2621 116),Z6034,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z173,Z3718,Z7043,Z173⟩,⟨(R u116 Z1031 116),Z4512,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1774,Z5216,Z1774,Z1774⟩,⟨Z2827,Z6214,Z2827,Z2827⟩⟩,⟨⟨Z481,(R Z3980 u8 8),(R Z7236 u24 24),Z481⟩,⟨Z1235,Z4672,Z1235,Z1235⟩,⟨(R Z2141 u44 44),Z5540,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6516,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4154,Z7537,(R u16 Z674 16)⟩,⟨(R u27 Z1403 27),(R Z4852 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2394,(R (R Z5783 u100 100) u120 120),Z2394,Z2394⟩,⟨Z3274,Z6743,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R Z6920 u24 24),(R u65 Z34 65)⟩,⟨Z906,Z4388,Z906,Z906⟩,⟨(R u27 Z1566 27),(R Z5092 u100 100),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6090,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨Z287,Z3769,Z7090,Z287⟩,⟨(R u21 Z1102 21),Z4544,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1879 37),(R Z5363 u100 100),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2917 57),Z6282,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u27 Z515 27),(R (R Z4036 u8 8) u120 120),Z7284,(R u27 Z515 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4712 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2201 108),(R Z5604 u120 120),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3136 121),Z6562,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u46 Z691 46),Z4188,(R Z7650 u24 24),(R u46 Z691 46)⟩,⟨(R u21 Z1456 21),(R Z4877 u8 8),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R Z2432 u103 103),Z5851,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3322,Z6769,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3603,(R Z6971 u24 24),(R u65 Z66 65)⟩,⟨Z934,(R Z4430 u100 100),Z934,Z934⟩,⟨(R u16 Z1625 16),Z5120,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u101 Z2740 101),(R Z6122 u24 24),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z350 u103 103),Z3822,(R Z7127 u128 128),(R Z350 u103 103)⟩,⟨Z1140,(R Z4586 u100 100),Z1140,Z1140⟩,⟨(R u104 (R u101 Z1932 101) 104),Z5420,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u121 Z2943 121),Z6393,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4084 u100 100),Z7343,(R u16 Z566 16)⟩,⟨Z1353,(R Z4750 u8 8),Z1353,Z1353⟩,⟨(R u108 Z2272 108),Z5691,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3180,Z6683,Z3180,Z3180⟩⟩,⟨⟨(R u16 Z733 16),Z4258,Z7700,(R u16 Z733 16)⟩,⟨Z1507,Z4908,Z1507,Z1507⟩,⟨(R u121 Z2529 121),Z5964,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3378,(R Z6820 u24 24),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,Z6999,(R u65 Z118 65)⟩,⟨Z1003,Z4466,Z1003,Z1003⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5153 u100 100) u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2797,Z6164,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z415 1),Z3859,(R Z7176 u24 24),(R u1 Z415 1)⟩,⟨Z1182,Z4620,Z1182,Z1182⟩,⟨(R (R u104 (R Z2061 u103 103) 104) u120 120),(R Z5470 u100 100),(R (R u104 (R Z2061 u103 103) 104) u120 120),(R (R u104 (R Z2061 u103 103) 104) u120 120)⟩,⟨(R u121 Z2975 121),(R Z6473 u24 24),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z637,Z4123,(R Z7507 u24 24),Z637⟩,⟨(R u91 Z1385 91),(R (R Z4795 u8 8) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2325 u110 110),(R Z5747 u120 120),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3253,Z6715,Z3253,Z3253⟩⟩,⟨⟨Z776,(R Z4300 u120 120),(R Z7762 u128 128),Z776⟩,⟨Z1526,Z5010,Z1526,Z1526⟩,⟨Z2577,Z6009,Z2577,Z2577⟩,⟨Z3418,Z6851,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R Z6900 u128 128),(R u65 Z22 65)⟩,⟨(R u65 Z859 65),Z4360,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1547,Z5060,Z1547,Z1547⟩,⟨(R u116 Z2627 116),Z6046,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R Z191 u100 100),Z3742,Z7051,(R Z191 u100 100)⟩,⟨Z1036,Z4520,Z1036,Z1036⟩,⟨Z1789,Z5266,Z1789,Z1789⟩,⟨Z2843,Z6224,Z2843,Z2843⟩⟩,⟨⟨Z497,(R Z3992 u8 8),Z7243,Z497⟩,⟨Z1244,Z4682,Z1244,Z1244⟩,⟨(R u108 Z2158 108),(R Z5568 u120 120),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z6524,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z679,Z4164,(R Z7560 u128 128),Z679⟩,⟨(R u91 Z1423 91),(R Z4858 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2404,(R Z5787 u100 100),Z2404,Z2404⟩,⟨Z3278,Z6748,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3566,Z6927,(R u1 Z38 1)⟩,⟨Z914,Z4404,Z914,Z914⟩,⟨(R u91 Z1584 91),Z5099,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2703 37),Z6096,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z297,Z3784,(R Z7107 u24 24),Z297⟩,⟨Z1112,Z4552,Z1112,Z1112⟩,⟨(R u37 Z1885 37),Z5372,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2929 57),(R Z6292 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4047 u8 8),(R Z7292 u128 128),(R u27 Z531 27)⟩,⟨Z1324,(R Z4720 u120 120),Z1324,Z1324⟩,⟨(R u108 Z2250 108),(R Z5610 u100 100),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3143 121),(R Z6568 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z714,Z4204,(R Z7658 u24 24),Z714⟩,⟨Z1483,(R Z4888 u8 8),Z1483,Z1483⟩,⟨(R u46 (R u16 Z2439 16) 46),(R Z5870 u120 120),(R u46 (R u16 Z2439 16) 46),(R u46 (R u16 Z2439 16) 46)⟩,⟨Z3335,Z6777,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R Z6979 u24 24),(R u65 Z70 65)⟩,⟨(R u27 Z945 27),Z4438,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1653 u80 80),Z5126,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2758,Z6130,Z2758,Z2758⟩⟩,⟨⟨(R u104 Z383 104),Z3828,Z7135,(R u104 Z383 104)⟩,⟨(R Z1145 u85 85),Z4596,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1938 101),Z5431,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2947 57),(R Z6398 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 Z582 16),Z4096,Z7360,(R u16 Z582 16)⟩,⟨Z1358,(R Z4759 u8 8),Z1358,Z1358⟩,⟨Z2276,(R (R Z5713 u100 100) u120 120),Z2276,Z2276⟩,⟨(R Z3206 u128 128),(R Z6687 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z761,Z4266,Z7724,Z761⟩,⟨Z1511,(R Z4917 u120 120),Z1511,Z1511⟩,⟨Z2548,Z5974,Z2548,Z2548⟩,⟨Z3385,(R (R Z6828 u24 24) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3658,Z7007,(R u65 Z129 65)⟩,⟨(R (R Z1014 u24 24) u52 52),(R Z4476 u100 100),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨Z1726,(R Z5161 u120 120),Z1726,Z1726⟩,⟨(R Z2803 u120 120),(R Z6168 u128 128),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3863,Z7186,(R u65 Z434 65)⟩,⟨Z1194,Z4638,Z1194,Z1194⟩,⟨(R u57 Z2070 57),Z5491,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2979 121),(R Z6484 u24 24),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4130,Z7512,(R Z643 u5 5)⟩,⟨(R u91 Z1390 91),(R Z4802 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 Z2336 46),Z5751,(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨(R Z3260 u128 128),Z6721,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u16 Z783 16),Z4308,Z7788,(R u16 Z783 16)⟩,⟨Z1530,(R Z5025 u120 120),Z1530,Z1530⟩,⟨(R u116 Z2581 116),Z6018,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3433,Z6875,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R Z6883 u128 128),(R u1 Z6 1)⟩,⟨(R u16 Z796 16),Z4326,(R Z7796 u128 128),(R u16 Z796 16)⟩,⟨Z1535,Z5035,Z1535,Z1535⟩,⟨Z2586,(R Z6025 u128 128),Z2586,Z2586⟩⟩,⟨⟨Z156,Z3666,Z7034,Z156⟩,⟨(R u116 Z1022 116),(R Z4498 u120 120),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1759 u100 100),(R Z5188 u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2813,(R Z6187 u24 24),Z2813,Z2813⟩⟩,⟨⟨Z463,Z3880,Z7212,Z463⟩,⟨Z1199,Z4652,Z1199,Z1199⟩,⟨(R u121 Z2106 121),(R Z5504 u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6489 u24 24) u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z666,Z4139,Z7522,Z666⟩,⟨(R u27 Z1395 27),(R Z4811 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R (R Z5770 u100 100) u120 120),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3267,(R Z6730 u128 128),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3515,Z6907,(R u65 Z27 65)⟩,⟨Z887,Z4370,Z887,Z887⟩,⟨Z1552,Z5077,Z1552,Z1552⟩,⟨(R u116 Z2675 116),Z6058,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3749,Z7063,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4530,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5307 u120 120),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6230 u128 128),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z506,(R (R Z4012 u8 8) u100 100),Z7254,Z506⟩,⟨(R Z1253 u120 120),(R Z4694 u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2188,Z5580,Z2188,Z2188⟩,⟨Z3105,Z6534,Z3105,Z3105⟩⟩,⟨⟨(R u46 (R u16 Z684 16) 46),(R Z4176 u120 120),(R Z7638 u24 24),(R u46 (R u16 Z684 16) 46)⟩,⟨(R u91 Z1428 91),(R (R Z4865 u8 8) u100 100),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2414,(R Z5812 u120 120),Z2414,Z2414⟩,⟨Z3283,Z6755,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,Z6948,(R u1 Z43 1)⟩,⟨Z927,Z4414,Z927,Z927⟩,⟨(R u91 Z1592 91),Z5106,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6104,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3811,(R Z7116 u24 24),(R (R Z322 u5 5) u8 8)⟩,⟨Z1133,(R Z4568 u100 100),Z1133,Z1133⟩,⟨(R u101 Z1893 101),Z5401,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2934 121),Z6362,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4058,(R Z7332 u24 24),(R u91 Z550 91)⟩,⟨Z1344,Z4730,Z1344,Z1344⟩,⟨(R u108 Z2259 108),(R Z5647 u120 120),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3158,(R Z6598 u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4226,(R Z7685 u24 24),(R (R Z723 u80 80) u110 110)⟩,⟨Z1500,(R (R Z4898 u8 8) u120 120),Z1500,Z1500⟩,⟨(R u57 Z2493 57),Z5954,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3353,Z6797,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3635,Z6987,(R u1 Z99 1)⟩,⟨(R u91 Z977 91),Z4450,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5139,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2774 u38 38),Z6152,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u104 Z392 104),Z3835,(R Z7144 u128 128),(R u104 Z392 104)⟩,⟨(R u21 Z1162 21),(R Z4606 u120 120),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1972 37),(R Z5460 u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2952 57),(R Z6453 u24 24),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z605,Z4110,Z7389,Z605⟩,⟨(R u91 Z1378 91),(R Z4766 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2290 37),(R Z5734 u120 120),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3211,(R Z6706 u128 128),Z3211,Z3211⟩⟩,⟨⟨Z768,Z4278,(R Z7732 u128 128),Z768⟩,⟨Z1517,Z4952,Z1517,Z1517⟩,⟨(R Z2562 u52 52),Z5985,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3407,Z6837,Z3407,Z3407⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3470,(R Z6889 u24 24),(R u1 Z15 1)⟩,⟨(R u16 (R Z801 u8 8) 16),Z4336,(R Z7852 u128 128),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1540,Z5041,Z1540,Z1540⟩,⟨Z2613,Z6030,Z2613,Z2613⟩⟩,⟨⟨(R Z164 u8 8),Z3708,Z7039,(R Z164 u8 8)⟩,⟨(R u116 Z1028 116),Z4506,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1765,Z5192,Z1765,Z1765⟩,⟨Z2821,Z6194,Z2821,Z2821⟩⟩,⟨⟨Z475,Z3885,(R Z7229 u24 24),Z475⟩,⟨Z1230,Z4666,Z1230,Z1230⟩,⟨(R u46 Z2134 46),Z5535,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6494,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z671,Z4148,(R Z7530 u128 128),Z671⟩,⟨(R u27 Z1399 27),(R (R Z4828 u8 8) u100 100),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 (R Z2355 u38 38) 46),(R Z5777 u100 100),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨Z3271,(R Z6736 u24 24),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3522,Z6915,(R u65 Z31 65)⟩,⟨Z901,(R Z4382 u100 100),Z901,Z901⟩,⟨(R u27 Z1560 27),Z5089,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),Z6081,(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3756,Z7084,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1095,(R Z4538 u120 120),Z1095,Z1095⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z5340,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),Z6254,(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩⟩,⟨⟨Z510,(R Z4028 u8 8),Z7262,Z510⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4706,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2195 u44 44),Z5596,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z3116 57),Z6552,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z688,Z4183,(R Z7643 u24 24),Z688⟩,⟨Z1447,(R (R Z4872 u8 8) u120 120),Z1447,Z1447⟩,⟨Z2427,(R Z5848 u120 120),Z2427,Z2427⟩,⟨Z3319,(R Z6763 u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,Z6956,(R u65 Z63 65)⟩,⟨Z931,Z4424,Z931,Z931⟩,⟨Z1606,Z5114,Z1606,Z1606⟩,⟨(R u101 Z2732 101),Z6114,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z334,Z3817,Z7123,Z334⟩,⟨Z1137,(R Z4578 u100 100),Z1137,Z1137⟩,⟨(R u101 Z1902 101),Z5415,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2939 121),Z6389,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4078,(R Z7340 u24 24),(R u91 Z558 91)⟩,⟨Z1350,(R (R Z4741 u8 8) u100 100),Z1350,Z1350⟩,⟨(R u108 Z2268 108),Z5661,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3173,Z6679,Z3173,Z3173⟩⟩,⟨⟨(R u16 Z729 16),Z4248,Z7692,(R u16 Z729 16)⟩,⟨Z1504,(R Z4902 u8 8),Z1504,Z1504⟩,⟨(R u121 Z2519 121),Z5961,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3373,(R Z6805 u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,Z6992,(R u65 Z115 65)⟩,⟨Z985,Z4460,Z985,Z985⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5145,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2784,Z6160,Z2784,Z2784⟩⟩,⟨⟨Z406,Z3841,Z7170,Z406⟩,⟨(R Z1173 u24 24),Z4614,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R u104 (R (R Z2058 u100 100) u103 103) 104) u120 120),(R Z5465 u100 100),(R (R u104 (R (R Z2058 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2058 u100 100) u103 103) 104) u120 120)⟩,⟨(R u57 Z2956 57),(R Z6457 u24 24),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4118,(R Z7501 u24 24),(R Z612 u80 80)⟩,⟨(R u91 Z1382 91),(R (R Z4789 u8 8) u100 100),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2317 101),(R Z5739 u120 120),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3234,(R Z6711 u128 128),Z3234,Z3234⟩⟩,⟨⟨(R Z773 u80 80),Z4288,(R Z7740 u128 128),(R Z773 u80 80)⟩,⟨Z1523,Z5006,Z1523,Z1523⟩,⟨(R u116 Z2571 116),Z5993,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3413,Z6845,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,Z6896,(R u65 Z19 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4354 u120 120),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1544,Z5054,Z1544,Z1544⟩,⟨(R u116 Z2623 116),Z6036,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z184,Z3721,Z7044,Z184⟩,⟨(R u116 Z1033 116),(R Z4514 u100 100),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1786,(R Z5237 u100 100),Z1786,Z1786⟩,⟨Z2829,Z6221,Z2829,Z2829⟩⟩,⟨⟨Z482,(R Z3982 u8 8),(R (R Z7237 u24 24) u128 128),Z482⟩,⟨Z1238,Z4674,Z1238,Z1238⟩,⟨(R u108 Z2145 108),(R (R Z5547 u100 100) u120 120),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z3052,Z6521,Z3052,Z3052⟩⟩,⟨⟨(R u46 (R u16 Z675 16) 46),Z4156,(R Z7538 u128 128),(R u46 (R u16 Z675 16) 46)⟩,⟨(R u27 Z1404 27),(R (R Z4855 u8 8) u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2399,(R (R Z5784 u100 100) u120 120),Z2399,Z2399⟩,⟨Z3275,Z6745,Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z35,Z3539,Z6921,Z35⟩,⟨Z907,Z4396,Z907,Z907⟩,⟨(R u27 Z1570 27),Z5095,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),Z6092,(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩⟩,⟨⟨Z294,Z3775,Z7092,Z294⟩,⟨(R u21 Z1103 21),Z4546,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1880 37),Z5366,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2918 57),Z6283,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4040 u8 8),Z7285,(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4714 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2203 108),Z5605,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3137 121),Z6563,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z702,Z4190,(R (R Z7651 u24 24) u128 128),Z702⟩,⟨(R u21 Z1461 21),(R (R Z4879 u8 8) u120 120),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2434 u103 103),Z5852,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3326,Z6770,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R Z6972 u24 24),(R u65 Z67 65)⟩,⟨Z935,(R Z4432 u100 100),Z935,Z935⟩,⟨(R Z1628 u24 24),Z5121,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2748 u85 85),Z6125,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z352 u103 103),Z3823,Z7128,(R Z352 u103 103)⟩,⟨Z1141,(R Z4588 u100 100),Z1141,Z1141⟩,⟨(R u104 (R u101 Z1934 101) 104),(R Z5421 u100 100),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u121 Z2944 121),Z6394,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z570 16),Z4086,Z7348,(R u16 Z570 16)⟩,⟨Z1355,(R Z4751 u8 8),Z1355,Z1355⟩,⟨(R u108 (R Z2273 u100 100) 108),Z5696,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨Z3193,Z6684,Z3193,Z3193⟩⟩,⟨⟨(R u16 Z734 16),Z4260,Z7702,(R u16 Z734 16)⟩,⟨Z1508,Z4910,Z1508,Z1508⟩,⟨Z2537,Z5965,Z2537,Z2537⟩,⟨Z3380,(R Z6824 u24 24),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,(R Z7000 u128 128),(R u65 Z125 65)⟩,⟨(R (R Z1011 u24 24) u52 52),Z4468,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5154 u100 100),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2800 u120 120),(R Z6165 u128 128),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u1 Z417 1),Z3860,Z7177,(R u1 Z417 1)⟩,⟨Z1183,Z4626,Z1183,Z1183⟩,⟨(R (R u104 (R (R Z2062 u100 100) u103 103) 104) u120 120),(R Z5471 u100 100),(R (R u104 (R (R Z2062 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2062 u100 100) u103 103) 104) u120 120)⟩,⟨(R u121 Z2976 121),(R Z6474 u24 24),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4124,(R Z7509 u24 24),(R Z639 u5 5)⟩,⟨(R u91 Z1387 91),(R Z4796 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 Z2330 46),(R Z5748 u120 120),(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨Z3257,Z6717,Z3257,Z3257⟩⟩,⟨⟨(R u16 Z778 16),Z4302,Z7766,(R u16 Z778 16)⟩,⟨Z1527,Z5011,Z1527,Z1527⟩,⟨(R u116 Z2578 116),Z6010,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3420,Z6853,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3508,Z6901,(R u65 Z23 65)⟩,⟨(R u65 Z866 65),Z4362,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1548,Z5062,Z1548,Z1548⟩,⟨(R u116 Z2630 116),(R Z6053 u24 24),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R Z192 u100 100),Z3743,(R Z7052 u128 128),(R Z192 u100 100)⟩,⟨(R u21 Z1044 21),Z4522,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1791,(R Z5270 u100 100),Z1791,Z1791⟩,⟨Z2845,Z6225,Z2845,Z2845⟩⟩,⟨⟨Z501,(R Z3994 u8 8),Z7246,Z501⟩,⟨(R Z1249 u120 120),Z4684,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2159 108),Z5569,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z6525,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u46 Z680 46),Z4166,Z7564,(R u46 Z680 46)⟩,⟨(R u91 Z1424 91),(R (R Z4860 u8 8) u100 100),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2405,(R Z5788 u100 100),Z2405,Z2405⟩,⟨Z3279,Z6750,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3568,Z6929,(R u1 Z39 1)⟩,⟨Z918,(R Z4406 u120 120),Z918,Z918⟩,⟨(R u91 Z1585 91),Z5100,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2708 37),(R Z6098 u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z298,Z3786,(R Z7108 u24 24),Z298⟩,⟨Z1113,(R Z4554 u100 100),Z1113,Z1113⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5380 u100 100),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 Z2930 121),(R Z6353 u24 24),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z534,(R Z4048 u8 8),(R Z7308 u24 24),Z534⟩,⟨Z1328,Z4722,Z1328,Z1328⟩,⟨(R u108 Z2252 108),(R Z5616 u100 100),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3144 121),Z6582,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4208,(R (R Z7659 u24 24) u128 128),(R (R Z719 u80 80) u110 110)⟩,⟨(R Z1494 u85 85),(R Z4889 u8 8),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u16 Z2445 16),(R Z5871 u120 120),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3337,(R Z6778 u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,(R Z6980 u24 24),(R u65 Z71 65)⟩,⟨(R u27 Z954 27),Z4442,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1654 u128 128),Z5127,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2764,Z6132,Z2764,Z2764⟩⟩,⟨⟨Z385,Z3829,(R Z7136 u128 128),Z385⟩,⟨(R Z1146 u85 85),Z4598,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1941 101),Z5432,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2948 57),(R Z6399 u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4098,(R Z7361 u128 128),(R Z589 u44 44)⟩,⟨(R u27 Z1362 27),(R Z4761 u8 8),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R Z5715 u100 100),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z6688 u128 128),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z763,Z4270,Z7725,Z763⟩,⟨Z1512,Z4943,Z1512,Z1512⟩,⟨Z2551,Z5976,Z2551,Z2551⟩,⟨Z3386,Z6829,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3660,(R Z7008 u128 128),(R u65 Z130 65)⟩,⟨(R (R Z1015 u24 24) u52 52),Z4480,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨(R Z1733 u38 38),Z5176,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2804,Z6178,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z437 65),Z3866,(R Z7187 u128 128),(R u65 Z437 65)⟩,⟨(R Z1195 u85 85),Z4642,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u57 Z2074 57),Z5492,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2980 121),(R Z6485 u24 24),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z647,Z4132,Z7513,Z647⟩,⟨(R u91 Z1391 91),(R (R Z4803 u8 8) u100 100),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 Z2341 46),Z5752,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R Z3262 u128 128),Z6722,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u16 Z784 16),Z4310,Z7789,(R u16 Z784 16)⟩,⟨Z1531,Z5027,Z1531,Z1531⟩,⟨(R u116 Z2582 116),Z6020,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3436,Z6876,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3447,Z6884,(R u1 Z9 1)⟩,⟨(R u16 (R Z798 u8 8) 16),Z4328,Z7846,(R u16 (R Z798 u8 8) 16)⟩,⟨Z1537,(R Z5038 u120 120),Z1537,Z1537⟩,⟨Z2587,(R Z6026 u128 128),Z2587,Z2587⟩⟩,⟨⟨Z161,Z3668,(R Z7035 u128 128),Z161⟩,⟨(R u116 Z1025 116),(R Z4500 u120 120),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1760 u100 100),(R Z5189 u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2815,(R Z6188 u24 24),Z2815,Z2815⟩⟩,⟨⟨Z466,Z3881,Z7213,Z466⟩,⟨(R Z1200 u85 85),(R Z4658 u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2112,(R Z5505 u120 120),Z2112,Z2112⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6490 u24 24) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z668,Z4140,Z7526,Z668⟩,⟨(R u27 Z1396 27),(R Z4812 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z5771 u100 100),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨Z3268,Z6731,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3517,Z6908,(R u65 Z28 65)⟩,⟨Z894,Z4376,Z894,Z894⟩,⟨Z1553,(R Z5078 u100 100),Z1553,Z1553⟩,⟨(R u116 Z2677 116),Z6062,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z247,Z3750,Z7065,Z247⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4532,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z1815 u100 100),(R Z5308 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z6245 u24 24),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z507,(R Z4016 u8 8),Z7255,Z507⟩,⟨Z1254,(R Z4696 u120 120),Z1254,Z1254⟩,⟨(R Z2191 u44 44),(R Z5582 u120 120),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z3106 57),Z6535,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z685 16),Z4178,(R Z7640 u24 24),(R u16 Z685 16)⟩,⟨(R u91 Z1429 91),(R (R Z4866 u8 8) u100 100),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2415,(R Z5839 u120 120),Z2415,Z2415⟩,⟨Z3284,Z6759,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3577,Z6949,(R u1 Z44 1)⟩,⟨Z928,Z4416,Z928,Z928⟩,⟨(R u91 Z1596 91),Z5108,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6105,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3813,(R (R Z7117 u24 24) u128 128),(R (R Z323 u5 5) u8 8)⟩,⟨Z1134,(R Z4572 u100 100),Z1134,Z1134⟩,⟨(R u101 Z1898 101),Z5402,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2935 121),Z6364,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4060,(R Z7333 u24 24),(R u91 Z554 91)⟩,⟨Z1345,Z4732,Z1345,Z1345⟩,⟨(R u108 Z2261 108),Z5656,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u46 Z3161 46),(R Z6599 u128 128),(R u46 Z3161 46),(R u46 Z3161 46)⟩⟩,⟨⟨Z724,(R Z4238 u120 120),(R (R Z7686 u24 24) u128 128),Z724⟩,⟨Z1501,(R (R Z4899 u8 8) u120 120),Z1501,Z1501⟩,⟨(R u57 Z2499 57),Z5956,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3355,Z6801,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,Z6989,(R u1 Z100 1)⟩,⟨(R u91 Z979 91),(R Z4454 u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1659,Z5141,Z1659,Z1659⟩,⟨(R Z2776 u38 38),Z6157,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u104 Z395 104),Z3837,Z7164,(R u104 Z395 104)⟩,⟨(R u21 Z1163 21),(R Z4608 u120 120),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1973 37),Z5461,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2953 57),(R Z6454 u24 24),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4112,Z7390,(R u108 Z606 108)⟩,⟨(R u91 Z1379 91),(R Z4767 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2291 37),Z5735,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3219,(R Z6708 u128 128),Z3219,Z3219⟩⟩,⟨⟨Z770,Z4280,Z7736,Z770⟩,⟨Z1518,Z4957,Z1518,Z1518⟩,⟨(R Z2563 u52 52),Z5986,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3408,(R Z6838 u128 128),Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3472,Z6890,(R u1 Z16 1)⟩,⟨(R u16 (R Z802 u8 8) 16),Z4342,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1541,(R Z5051 u120 120),Z1541,Z1541⟩,⟨(R Z2616 u52 52),Z6031,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R Z166 u8 8),Z3713,(R Z7041 u24 24),(R Z166 u8 8)⟩,⟨Z1029,Z4508,Z1029,Z1029⟩,⟨Z1770,Z5197,Z1770,Z1770⟩,⟨Z2824,Z6197,Z2824,Z2824⟩⟩,⟨⟨Z478,(R Z3974 u8 8),(R Z7233 u24 24),Z478⟩,⟨Z1232,Z4668,Z1232,Z1232⟩,⟨(R u46 Z2135 46),Z5537,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6496,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z672 16),(R Z4150 u100 100),Z7534,(R u16 Z672 16)⟩,⟨(R u27 Z1400 27),(R Z4835 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2382,(R Z5778 u100 100),Z2382,Z2382⟩,⟨Z3272,Z6737,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,(R Z6916 u128 128),(R u65 Z32 65)⟩,⟨Z904,(R Z4384 u100 100),Z904,Z904⟩,⟨(R u27 Z1564 27),Z5090,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R u116 Z2695 116) u120 120),Z6082,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3757,Z7085,(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1100 21),(R Z4540 u120 120),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z5350,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),Z6258,(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩⟩,⟨⟨Z511,(R Z4032 u8 8),Z7263,Z511⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4708,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2197 108),(R Z5598 u100 100),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3118 57),Z6558,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u46 Z689 46),Z4184,(R Z7647 u24 24),(R u46 Z689 46)⟩,⟨(R u21 Z1449 21),(R Z4874 u8 8),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R Z2429 u103 103),(R Z5849 u120 120),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3320,(R Z6767 u24 24),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3598,Z6957,(R u65 Z64 65)⟩,⟨Z932,Z4426,Z932,Z932⟩,⟨(R u16 Z1618 16),Z5115,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u101 Z2734 101),Z6115,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z348 u103 103),Z3818,Z7125,(R Z348 u103 103)⟩,⟨Z1138,(R Z4580 u100 100),Z1138,Z1138⟩,⟨(R u101 Z1903 101),Z5416,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2940 121),Z6390,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z560,Z4080,(R Z7341 u24 24),Z560⟩,⟨Z1351,(R (R Z4747 u8 8) u120 120),Z1351,Z1351⟩,⟨(R u108 (R Z2270 u100 100) 108),Z5662,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u46 Z3174 46),Z6680,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R u16 Z731 16),Z4250,Z7694,(R u16 Z731 16)⟩,⟨Z1505,(R Z4903 u8 8),Z1505,Z1505⟩,⟨(R u121 Z2523 121),Z5962,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3375,(R Z6818 u24 24),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,Z6996,(R u65 Z116 65)⟩,⟨Z989,Z4462,Z989,Z989⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5146,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2788,Z6161,Z2788,Z2788⟩⟩,⟨⟨(R u1 Z408 1),Z3854,(R Z7171 u128 128),(R u1 Z408 1)⟩,⟨Z1180,Z4616,Z1180,Z1180⟩,⟨(R u104 (R (R Z2059 u100 100) u103 103) 104),(R Z5466 u100 100),(R u104 (R (R Z2059 u100 100) u103 103) 104),(R u104 (R (R Z2059 u100 100) u103 103) 104)⟩,⟨(R u121 Z2973 121),(R Z6458 u24 24),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z618,Z4120,(R Z7502 u24 24),Z618⟩,⟨(R u91 Z1383 91),(R Z4790 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2320 101),Z5740,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3251,Z6713,Z3251,Z3251⟩⟩,⟨⟨(R Z774 u80 80),Z4292,Z7760,(R Z774 u80 80)⟩,⟨Z1524,(R Z5008 u120 120),Z1524,Z1524⟩,⟨Z2573,Z5994,Z2573,Z2573⟩,⟨Z3415,Z6846,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,Z6898,(R u65 Z20 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4356 u120 120),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1545,Z5055,Z1545,Z1545⟩,⟨(R u116 Z2624 116),Z6038,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R Z189 u100 100),Z3722,Z7048,(R Z189 u100 100)⟩,⟨(R u116 Z1034 116),(R Z4516 u100 100),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1787,(R Z5258 u100 100),Z1787,Z1787⟩,⟨Z2830,Z6222,Z2830,Z2830⟩⟩,⟨⟨Z484,(R Z3986 u8 8),Z7238,Z484⟩,⟨Z1239,(R Z4678 u120 120),Z1239,Z1239⟩,⟨(R u108 Z2147 108),(R Z5549 u100 100),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z6522,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z676,Z4158,Z7558,Z676⟩,⟨(R u91 Z1421 91),(R Z4856 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,(R (R Z5785 u100 100) u120 120),Z2401,Z2401⟩,⟨Z3276,Z6746,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,Z6922,(R u1 Z36 1)⟩,⟨Z908,Z4400,Z908,Z908⟩,⟨(R u27 Z1571 27),Z5096,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),Z6093,(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩⟩,⟨⟨Z295,Z3776,Z7093,Z295⟩,⟨(R u21 Z1104 21),Z4548,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1882 37),(R Z5369 u120 120),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 Z2926 57),Z6286,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4042 u8 8),(R Z7286 u128 128),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4716 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2205 108),Z5606,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3138 121),Z6564,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z703,Z4194,(R Z7655 u24 24),Z703⟩,⟨Z1470,(R Z4883 u8 8),Z1470,Z1470⟩,⟨Z2435,(R Z5857 u120 120),Z2435,Z2435⟩,⟨Z3327,Z6774,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R Z6973 u24 24),(R u65 Z68 65)⟩,⟨Z936,Z4434,Z936,Z936⟩,⟨Z1634,(R Z5123 u120 120),Z1634,Z1634⟩,⟨Z2753,Z6126,Z2753,Z2753⟩⟩,⟨⟨Z380,Z3824,Z7132,Z380⟩,⟨(R Z1142 u85 85),Z4590,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5424,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u121 Z2945 121),Z6395,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 Z576 16),Z4090,Z7357,(R u16 Z576 16)⟩,⟨Z1356,(R Z4757 u8 8),Z1356,Z1356⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z5702 u120 120),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨Z3202,(R Z6685 u128 128),Z3202,Z3202⟩⟩,⟨⟨Z735,Z4262,Z7703,Z735⟩,⟨Z1509,Z4912,Z1509,Z1509⟩,⟨Z2541,Z5966,Z2541,Z2541⟩,⟨Z3382,(R Z6826 u24 24),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3652,Z7004,(R u65 Z126 65)⟩,⟨(R (R Z1012 u24 24) u52 52),Z4470,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5155 u100 100),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2801 u120 120),(R Z6166 u128 128),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u1 Z424 1),Z3861,Z7178,(R u1 Z424 1)⟩,⟨Z1184,(R Z4634 u120 120),Z1184,Z1184⟩,⟨Z2064,(R Z5472 u100 100),Z2064,Z2064⟩,⟨(R u121 Z2977 121),(R Z6476 u24 24),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4126,(R Z7510 u24 24),(R Z640 u5 5)⟩,⟨(R u91 Z1388 91),(R Z4797 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 Z2332 46),(R Z5749 u120 120),(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R Z3258 u128 128),(R Z6719 u24 24),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u16 Z780 16),Z4304,(R Z7767 u128 128),(R u16 Z780 16)⟩,⟨Z1528,(R (R Z5017 u100 100) u120 120),Z1528,Z1528⟩,⟨(R u116 Z2579 116),Z6012,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3425,Z6854,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3509,Z6903,(R u65 Z24 65)⟩,⟨(R Z878 u85 85),Z4364,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1549,(R Z5063 u100 100),Z1549,Z1549⟩,⟨Z2632,(R Z6054 u24 24),Z2632,Z2632⟩⟩,⟨⟨(R Z193 u100 100),Z3745,(R Z7056 u24 24),(R Z193 u100 100)⟩,⟨(R u21 Z1047 21),Z4524,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1811,(R (R Z5273 u100 100) u120 120),Z1811,Z1811⟩,⟨Z2847,Z6226,Z2847,Z2847⟩⟩,⟨⟨Z503,(R Z4002 u8 8),(R Z7247 u128 128),Z503⟩,⟨(R Z1250 u120 120),Z4688,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2168 u110 110),Z5570,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z6529 u128 128),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u46 Z681 46),Z4168,(R Z7566 u128 128),(R u46 Z681 46)⟩,⟨(R u91 Z1425 91),(R (R Z4861 u8 8) u100 100),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2406,(R Z5798 u120 120),Z2406,Z2406⟩,⟨Z3280,(R Z6752 u24 24),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3569,Z6930,(R u1 Z40 1)⟩,⟨Z920,(R Z4408 u120 120),Z920,Z920⟩,⟨(R u91 Z1586 91),Z5101,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6100 u128 128),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z300,Z3789,(R Z7109 u24 24),Z300⟩,⟨Z1114,(R Z4556 u100 100),Z1114,Z1114⟩,⟨(R u101 Z1890 101),(R Z5381 u100 100),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2931 121),(R Z6354 u24 24),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4050,Z7309,(R u91 Z541 91)⟩,⟨Z1329,Z4724,Z1329,Z1329⟩,⟨(R u108 Z2253 108),Z5629,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3149 121),Z6590,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4210,(R Z7679 u24 24),(R (R Z720 u80 80) u110 110)⟩,⟨(R Z1495 u85 85),(R (R Z4890 u8 8) u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u46 (R u16 Z2451 16) 46),Z5872,(R u46 (R u16 Z2451 16) 46),(R u46 (R u16 Z2451 16) 46)⟩,⟨Z3341,(R Z6794 u24 24),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3620,(R (R Z6981 u24 24) u128 128),Z88⟩,⟨(R u91 Z967 91),Z4444,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5132,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2766,Z6134,Z2766,Z2766⟩⟩,⟨⟨(R u104 Z386 104),Z3830,Z7140,(R u104 Z386 104)⟩,⟨Z1147,Z4600,Z1147,Z1147⟩,⟨(R u37 Z1969 37),Z5441,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2949 57),(R Z6449 u24 24),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z593,Z4102,Z7365,Z593⟩,⟨(R u27 Z1364 27),(R Z4762 u8 8),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u46 (R u37 Z2281 37) 46),(R Z5716 u100 100),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R (R Z3208 u110 110) u128 128),Z6701,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z764,Z4272,(R Z7726 u128 128),Z764⟩,⟨Z1513,Z4944,Z1513,Z1513⟩,⟨Z2558,(R Z5981 u24 24),Z2558,Z2558⟩,⟨Z3388,Z6830,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z139,Z3661,Z7028,Z139⟩,⟨Z1016,Z4482,Z1016,Z1016⟩,⟨(R Z1734 u38 38),Z5177,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2805 u120 120),Z6179,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R Z7203 u24 24),(R u65 Z441 65)⟩,⟨(R Z1196 u85 85),Z4644,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u57 Z2080 57),Z5493,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2981 121),(R Z6486 u24 24),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z648,Z4134,Z7517,Z648⟩,⟨(R u91 Z1392 91),(R Z4807 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 Z2342 46),(R (R Z5757 u100 100) u120 120),(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨Z3263,Z6726,Z3263,Z3263⟩⟩,⟨⟨(R u16 Z787 16),Z4312,(R Z7790 u128 128),(R u16 Z787 16)⟩,⟨Z1532,Z5028,Z1532,Z1532⟩,⟨(R u116 Z2583 116),Z6021,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3437,(R Z6877 u128 128),Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41524 ok41524)
