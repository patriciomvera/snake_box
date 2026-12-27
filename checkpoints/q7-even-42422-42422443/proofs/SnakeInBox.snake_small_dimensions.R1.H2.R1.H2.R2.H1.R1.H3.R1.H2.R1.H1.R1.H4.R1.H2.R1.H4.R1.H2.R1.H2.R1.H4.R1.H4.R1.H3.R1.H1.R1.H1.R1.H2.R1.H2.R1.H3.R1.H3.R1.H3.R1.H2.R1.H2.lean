import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s26948 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913529116033048) (lf 57349) (lf 57349)) (node (lf 131403519221927) (lf 882783596854009870) (lf 131403519221927) (lf 131403519221927)) (node (lf 134154714497220) (lf 8707745992987516633114) (lf 134154714497220) (lf 134154714497220)) (lf 974935)) (node (node (lf 11544002692) (lf 1026927929504596020) (lf 11544002692) (lf 11544002692)) (node (lf 4362543129) (lf 12013928576) (lf 4362543129) (lf 4362543129)) (node (lf 12913153249393756520478) (lf 999907980739330118) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 70926889590881)) (node (node (lf 1286173) (lf 1117019164512288870) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 7674539163777948139528) (lf 12819325087) (lf 12819325087)) (lf 16175112393) (lf 3506485)) (node (node (lf 8412526040113757855876) (lf 8412526040109193527340) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490495625) (lf 8781388847497343172622) (lf 13490495625) (lf 13490495625)) (lf 140203907735783) (lf 3178861))) (node (node (node (lf 1597575) (lf 878307491057238046) (lf 1597575) (lf 1597575)) (node (lf 132503030849705) (lf 891811142845382682) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101255881) (lf 882802294994272292) (lf 15101255881) (lf 15101255881)) (lf 17114833147)) (node (node (lf 927837191354310790) (lf 1144021520219095098) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 4228341787) (lf 1071960077420576828) (lf 4228341787) (lf 4228341787)) (node (lf 8657838161) (lf 8191237177614407335996) (lf 8657838161) (lf 8657838161)) (lf 3482023)) (node (node (lf 12819095707) (lf 123155772080156) (lf 12819095707) (lf 12819095707)) (node (lf 581699) (lf 891809492369981448) (lf 581699) (lf 581699)) (lf 7315742819) (lf 3547567)) (node (node (lf 97318121824393) (lf 9298239971626505338924) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794243) (lf 846754803861651470) (lf 1794243) (lf 1794243)) (lf 16175194349) (lf 3506547))) (node (node (node (lf 13221798021) (lf 1035935127954047016) (lf 13221798021) (lf 13221798021)) (node (lf 1532083) (lf 1112496871106445348) (lf 1532083) (lf 1532083)) (node (lf 1008923978503880856) (lf 8191237164420267802660) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 114852675792889672658419772)) (node (node (lf 5838675991) (lf 1080973874818842696) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311925) (lf 1112503470458011718) (lf 68723839311925) (lf 68723839311925)) (node (lf 13134604257418382426148) (lf 1062952874743267388) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3277077)) (node (node (lf 15101075609) (lf 131953073193006) (lf 15101075609) (lf 15101075609)) (node (lf 8412670172895966150788) (lf 8707745983091911983112) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 68727060930667) (lf 3178833)) (node (node (lf 7181033507) (lf 9298239987019668127816) (lf 7181033507) (lf 7181033507)) (node (lf 13893165199) (lf 8707863079980758712334) (lf 13893165199) (lf 13893165199)) (lf 2007219) (lf 10469531676))) (node (node (node (lf 22541666164743) (lf 878300895061114926) (lf 22541666164743) (lf 22541666164743)) (node (lf 1515687) (lf 107764153450564) (lf 1515687) (lf 1515687)) (node (lf 1126021967331868826) (lf 1062939680603734052) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1148555360443678942)) (node (node (lf 1269787) (lf 1135024766928781398) (lf 1269787) (lf 1269787)) (node (lf 7084401006900703232156) (lf 5682236760618164142088) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504007367) (lf 8191291226307494019142) (lf 15504007367) (lf 15504007367)) (lf 3309861)) (node (node (lf 55528894308389) (lf 125358687682646) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120437257) (lf 6051225688587089690638) (lf 44535120437257) (lf 44535120437257)) (lf 9298240007368016167084) (lf 3162463)) (node (node (lf 130304812916909) (lf 882803942382665736) (lf 130304812916909) (lf 130304812916909)) (node (lf 1080987069898653896) (lf 891809493577941018) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 7852564565) (lf 15033983072)))) (node (node (node (node (lf 286727) (lf 1135014318682636312) (lf 286727) (lf 286727)) (node (lf 131403384938639) (lf 936847138313863182) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248573974) (lf 8191246166121964421146) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2023639)) (node (node (lf 112161730035844) (lf 1144021519816441908) (lf 112161730035844) (lf 112161730035844)) (node (lf 8120639513) (lf 882808893070671932) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612375) (lf 999913478297469008) (lf 140202699612375) (lf 140202699612375)) (lf 70926889394241)) (node (node (lf 499741) (lf 1135039060579942512) (lf 499741) (lf 499741)) (node (lf 17114325151) (lf 693629117995892744) (lf 17114325151) (lf 17114325151)) (lf 16712081609) (lf 3506487)) (node (node (lf 11745435815) (lf 7379535393577343860780) (lf 11745435815) (lf 11745435815)) (node (lf 1646729) (lf 891809492772634638) (lf 1646729) (lf 1646729)) (lf 9372026984762366017742) (lf 3309933))) (node (node (node (lf 1089541) (lf 1080971123556745246) (lf 1089541) (lf 1089541)) (node (lf 132504104607913) (lf 1062947928685772826) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711868569) (lf 1062946280089419812) (lf 16711868569) (lf 16711868569)) (lf 17114816747)) (node (node (lf 945853788618670227) (lf 1008913531800387648) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 855787295844221082) (lf 891820490371940420) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101321425) (lf 7674737350748855124028) (lf 15101321425) (lf 15101321425)) (lf 3211529)) (node (node (lf 12819095695) (lf 136349911810076) (lf 12819095695) (lf 12819095695)) (node (lf 1630403) (lf 1071953477465128968) (lf 1630403) (lf 1630403)) (lf 8255299691) (lf 3260741)) (node (node (lf 11879653541) (lf 8412553066105004310580) (lf 11879653541) (lf 11879653541)) (node (lf 14027432133) (lf 8707745986390446866446) (lf 14027432133) (lf 14027432133)) (lf 16175194289) (lf 3375481))) (node (node (node (lf 4764852231) (lf 1144021519011135528) (lf 4764852231) (lf 4764852231)) (node (lf 4094074917) (lf 999897534573559844) (lf 4094074917) (lf 4094074917)) (node (lf 1117015867118911640) (lf 7674737337554715590692) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 1139548161054703804)) (node (node (lf 14429642899) (lf 963886881576763476) (lf 14429642899) (lf 14429642899)) (node (lf 106115557187765) (lf 999913478498795600) (lf 106115557187765) (lf 106115557187765)) (node (lf 15906676933) (lf 8781541999571487998020) (lf 15906676933) (lf 15906676933)) (lf 3490073)) (node (node (lf 123158188507288) (lf 138550545711156) (lf 123158188507288) (lf 123158188507288)) (node (lf 12027664485213765386246) (lf 8191246156226359771144) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 68727060930605) (lf 3293521)) (node (node (lf 1342130966965370924) (lf 9372026976508780085344) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1712209) (lf 1071934785230585870) (lf 1712209) (lf 1712209)) (lf 2056371) (lf 13087604776))) (node (node (node (lf 9740205152082650513412) (lf 954870335063883822) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466519) (lf 108863665078342) (lf 1466519) (lf 1466519)) (node (lf 8389402709) (lf 936852088397889596) (lf 8389402709) (lf 8389402709)) (lf 9408965512754617893054)) (node (node (lf 10404224882845128286226) (lf 1080987068958376032) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362592315) (lf 7231763262812585050120) (lf 4362592315) (lf 4362592315)) (node (lf 131407143297191) (lf 8707863110767084290118) (lf 131407143297191) (lf 131407143297191)) (lf 3457321)) (node (node (lf 88255274378863047984037892) (lf 139653278580836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514274869385) (lf 7305604285601620901902) (lf 110514274869385) (lf 110514274869385)) (lf 9298240007367613317292) (lf 3342687)) (node (node (lf 15906218149) (lf 936847137911209992) (lf 15906218149) (lf 15906218149)) (node (lf 14698586323) (lf 1071953478673088538) (lf 14698586323) (lf 14698586323)) (lf 16712114405) (lf 16107724912)))) (node (node (node (node (lf 548899) (lf 810733699330375708) (lf 548899) (lf 548899)) (node (lf 1071953480082833550) (lf 806234503587856410) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14967038103) (lf 8707800036183045177370) (lf 14967038103) (lf 14967038103)) (lf 2040053)) (node (node (lf 148436083138566) (lf 963877535123947578) (lf 148436083138566) (lf 148436083138566)) (node (lf 16711622837) (lf 1112497972228702268) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194654) (lf 1062971569662165086) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926084087873)) (node (node (lf 1548445) (lf 1144052856904466556) (lf 1548445) (lf 1548445)) (node (lf 12953575613) (lf 7305649318299359805448) (lf 12953575613) (lf 12953575613)) (lf 1117024664420122824) (lf 3473723)) (node (node (lf 8486285992611741450374) (lf 7379562415175108132908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 181426532859970) (lf 1071953477867782158) (lf 181426532859970) (lf 181426532859970)) (lf 9372026984762097385646) (lf 3285391))) (node (node (node (lf 303109) (lf 878297596123529256) (lf 303109) (lf 303109)) (node (lf 1080969475564880040) (lf 98418103189540) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16711852233) (lf 7305757420083579682852) (lf 16711852233) (lf 16711852233)) (lf 16846119099)) (node (node (lf 3557007385) (lf 1116999922857476160) (lf 3557007385) (lf 3557007385)) (node (lf 1548349) (lf 1062957271447273523) (lf 1548349) (lf 1548349)) (node (lf 15504023779) (lf 891816088902877244) (lf 15504023779) (lf 15504023779)) (lf 3211535)) (node (node (lf 8191210140077751713934) (lf 98967589650476) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 55531042054213) (lf 7674692286165279014920) (lf 55531042054213) (lf 55531042054213)) (lf 16040960235) (lf 3211591)) (node (node (lf 11879653513) (lf 8855464075059188760628) (lf 11879653513) (lf 11879653513)) (node (lf 1679557) (lf 8191246159524894654478) (lf 1679557) (lf 1679557)) (lf 132507057660081) (lf 3187075))) (node (node (node (lf 13355786375) (lf 878307491996762156) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424759972) (lf 1071946878650048548) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1007707) (lf 8191291207615796346916) (lf 1007707) (lf 1007707)) (lf 139104597409980)) (node (node (lf 1677910025) (lf 1080980471888609364) (lf 1677910025) (lf 1677910025)) (node (lf 106115557138605) (lf 1071971067906097203) (lf 106115557138605) (lf 106115557138605)) (node (lf 15369543845) (lf 8781587035567761784900) (lf 15369543845) (lf 15369543845)) (lf 3277083)) (node (node (lf 303139) (lf 131954281152576) (lf 303139) (lf 303139)) (node (lf 7896134315035445444742) (lf 8191291192222633558024) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13429788193594314407980) (lf 3473751)) (node (node (lf 4094009381) (lf 806229004821676040) (lf 4094009381) (lf 4094009381)) (node (lf 184725470322760) (lf 7305649328194964455450) (lf 184725470322760) (lf 184725470322760)) (lf 9224480056518695862450) (lf 13087703092))) (node (node (node (lf 756688309476966532) (lf 1116999921649516590) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1368215) (lf 122057804611678) (lf 1368215) (lf 1368215)) (node (lf 1567305452923551772) (lf 103365905219644) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 70927023841345)) (node (node (lf 87421711769747) (lf 1144037459110920259) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341791) (lf 8707502788712033533960) (lf 4228341791) (lf 4228341791)) (node (lf 15504023753) (lf 8781650092559614853200) (lf 15504023753) (lf 15504023753)) (lf 3244331)) (node (node (lf 99517413531813) (lf 138555109113976) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646791) (lf 8781343811501069385742) (lf 1646791) (lf 1646791)) (lf 69826572574823) (lf 3391845)) (node (node (lf 3154436111) (lf 1071931485487259656) (lf 3154436111) (lf 3154436111)) (node (lf 14698569875) (lf 7674692296060883664922) (lf 14698569875) (lf 14698569875)) (lf 16980549845) (lf 17047249022)))) (node (node (node (node (lf 1335429) (lf 1026927927893983260) (lf 1335429) (lf 1335429)) (node (lf 97318524526761) (lf 882790193923776538) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101255893) (lf 8781650062872800903194) (lf 15101255893) (lf 15101255893)) (lf 8389615675)) (node (node (lf 95668115988614) (lf 1035935129162006586) (lf 95668115988614) (lf 95668115988614)) (node (lf 12416524441) (lf 1112511166368432188) (lf 12416524441) (lf 12416524441)) (node (lf 1843297) (lf 129754184286316) (lf 1843297) (lf 1843297)) (lf 3260675)) (node (node (lf 52228882915343) (lf 95667980976156) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526449) (lf 8781388844198808289288) (lf 12953526449) (lf 12953526449)) (lf 1117024664419893416) (lf 3309885)) (node (node (lf 10920724715757726105608) (lf 9150485875051465343020) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925325) (lf 7674692289463813898254) (lf 1925325) (lf 1925325)) (lf 62129856946257) (lf 3482023))) (node (node (node (lf 11074084997) (lf 954870334661230632) (lf 11074084997) (lf 11074084997)) (node (lf 483379) (lf 1112492473059868708) (lf 483379) (lf 483379)) (node (lf 15101141145) (lf 8781496945983028166692) (lf 15101141145) (lf 15101141145)) (lf 70926889492541)) (node (node (lf 10182836931263069306884) (lf 963880284506996808) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 33539064504365) (lf 1071964470836232243) (lf 33539064504365) (lf 33539064504365)) (node (lf 59930162520133) (lf 936852085176664124) (lf 59930162520133) (lf 59930162520133)) (lf 3326223)) (node (node (lf 15101075615) (lf 125355869110316) (lf 15101075615) (lf 15101075615)) (node (lf 11953940565910645915652) (lf 846751505326768136) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16846282987) (lf 3244363)) (node (node (lf 3959791651) (lf 9298167921729048674362) (lf 3959791651) (lf 3959791651)) (node (lf 16040730831) (lf 8191291195521168441358) (lf 16040730831) (lf 16040730831)) (lf 111830139851395718072385586) (lf 3383707))) (node (node (node (lf 13355901063) (lf 1035935128222482476) (lf 13355901063) (lf 13355901063)) (node (lf 466983) (lf 135800692932644) (lf 466983) (lf 466983)) (node (lf 16846151899) (lf 8707863092075386617892) (lf 16846151899) (lf 16846151899)) (lf 115457138711704186634747966)) (node (node (lf 1253527) (lf 1008923977362178134) (lf 1253527) (lf 1253527)) (node (lf 103915996946589) (lf 1071986461069115443) (lf 103915996946589) (lf 103915996946589)) (node (lf 61029808365639) (lf 999906878006476868) (lf 61029808365639) (lf 61029808365639)) (lf 3490079)) (node (node (lf 55528088969251) (lf 125357748158536) (lf 55528088969251) (lf 55528088969251)) (node (lf 1646665) (lf 8707863076682223829000) (lf 1646665) (lf 1646665)) (lf 132507057823917) (lf 3244381)) (node (node (lf 103915728511141) (lf 98418102960136) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322191048) (lf 8781388854094412939290) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8121131061) (lf 13423370312))) (node (node (node (lf 900812294652502150) (lf 878307492533633076) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3825639465) (lf 135805525164140) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 1062957276011003972) (lf 1826911) (lf 1826911)) (lf 70927023743073)) (node (node (lf 981871590655615122) (lf 1117018065000661092) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953575599) (lf 792718205939564552) (lf 12953575599) (lf 12953575599)) (node (lf 16175128745) (lf 1071971069114302544) (lf 16175128745) (lf 16175128745)) (lf 3440943)) (node (node (lf 8412526040113757855906) (lf 7379481350381815316524) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14027399365) (lf 7231862345302922264590) (lf 14027399365) (lf 14027399365)) (lf 13503584177088541573222) (lf 3408231)) (node (node (lf 61026049777679) (lf 806234502782550030) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852433477) (lf 846761400931418138) (lf 7852433477) (lf 7852433477)) (lf 16443416757) (lf 878300893584719896))))) (node (node (node (node (node (lf 286725) (lf 1026927927625547800) (lf 286725) (lf 286725)) (node (lf 105015240155279) (lf 882803942785318926) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 8781532969282489057306) (lf 1761367) (lf 1761367)) (lf 2040055)) (node (node (lf 13691486340) (lf 1080971125033140276) (lf 13691486340) (lf 13691486340)) (node (lf 8120705081) (lf 11812208759) (lf 8120705081) (lf 8120705081)) (node (lf 12913288357932669026334) (lf 1062958375522631750) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 70926889590849)) (node (node (lf 4093878299) (lf 1135033563021803622) (lf 4093878299) (lf 4093878299)) (node (lf 17114325179) (lf 8191047997842755108872) (lf 17114325179) (lf 17114325179)) (lf 16175112361) (lf 3359031)) (node (node (lf 3154452519) (lf 8855247897879028072492) (lf 3154452519) (lf 3154452519)) (node (lf 1712329) (lf 738668412804562958) (lf 1712329) (lf 1712329)) (lf 132507192058031) (lf 3195245))) (node (node (node (lf 1597587) (lf 954870333990141982) (lf 1597587) (lf 1597587)) (node (lf 132504104607919) (lf 936847139119169562) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711950551) (lf 891809494249029668) (lf 16711950551) (lf 16711950551)) (lf 16980599019)) (node (node (lf 1204243) (lf 900827140743299136) (lf 1204243) (lf 1204243)) (node (lf 8254873627) (lf 1112519962461585468) (lf 8254873627) (lf 8254873627)) (node (lf 1585337444088922192) (lf 8707746011679214305340) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3514795)) (node (node (lf 14966579355) (lf 125354795368476) (lf 14966579355) (lf 14966579355)) (node (lf 680003) (lf 936845488643768328) (lf 680003) (lf 680003)) (lf 8255283307) (lf 3178821)) (node (node (lf 11879653543) (lf 9372026947921477763116) (lf 11879653543) (lf 11879653543)) (node (lf 1925315) (lf 7305793436785970806798) (lf 1925315) (lf 1925315)) (lf 132507192107217) (lf 3539315))) (node (node (node (lf 1105927) (lf 1080971124227833896) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 891811143516471332) (lf 1466531) (lf 1466531)) (node (lf 1117015867253227672) (lf 8707745998485074772004) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 139105067180221)) (node (node (lf 5838725143) (lf 1117002671837872200) (lf 5838725143) (lf 5838725143)) (node (lf 68723839311917) (lf 1062958370958917683) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906676963) (lf 1071960073998024764) (lf 15906676963) (lf 15906676963)) (lf 3293461)) (node (node (lf 105563720745112) (lf 102266661453876) (lf 105563720745112) (lf 105563720745112)) (node (lf 1630279) (lf 8781532959386884407304) (lf 1630279) (lf 1630279)) (lf 68726792478821) (lf 3211601)) (node (node (lf 7181131811) (lf 9372026963314640552008) (lf 7181131811) (lf 7181131811)) (node (lf 16040845519) (lf 999877191192526862) (lf 16040845519) (lf 16040845519)) (lf 2056439) (lf 13087506460))) (node (node (node (lf 40133852209157) (lf 878304193596047406) (lf 40133852209157) (lf 40133852209157)) (node (lf 1515671) (lf 107763951657028) (lf 1515671) (lf 1515671)) (node (lf 6510305365) (lf 1071946879858491428) (lf 6510305365) (lf 6510305365)) (lf 1148555360443678910)) (node (node (lf 32437673631771) (lf 1144031966183538774) (lf 32437673631771) (lf 32437673631771)) (node (lf 9298023808194401697964) (lf 6051171642093026263048) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16040911047) (lf 8707800060372300988486) (lf 16040911047) (lf 16040911047)) (lf 3326245)) (node (node (lf 55528894341157) (lf 131956428636256) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455614661) (lf 792718206342217742) (lf 114912455614661) (lf 114912455614661)) (lf 8855504637150434525356) (lf 3211615)) (node (node (lf 15906250925) (lf 1112496869227397128) (lf 15906250925) (lf 15906250925)) (node (lf 5839167571) (lf 936845489851727898) (lf 5839167571) (lf 5839167571)) (lf 7852564533) (lf 15302418532)))) (node (node (node (node (lf 548871) (lf 1144021517937393688) (lf 548871) (lf 548871)) (node (lf 131404458745999) (lf 1112503466699915278) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967038163) (lf 8707755000186771390490) (lf 14967038163) (lf 14967038163)) (lf 13872528070710259515448)) (node (node (lf 1171471) (lf 878307492936286266) (lf 1171471) (lf 1171471)) (node (lf 12953526453) (lf 882808889044140092) (lf 12953526453) (lf 12953526453)) (node (lf 140202699579551) (lf 1062963873080770640) (lf 140202699579551) (lf 140202699579551)) (lf 70926621089889)) (node (node (lf 1286299) (lf 1144046259834699888) (lf 1286299) (lf 1286299)) (node (lf 1581121) (lf 792723703497785352) (lf 1581121) (lf 1581121)) (lf 16712081577) (lf 3522871)) (node (node (lf 11745419427) (lf 8264979109117012951084) (lf 11745419427) (lf 11745419427)) (node (lf 745539) (lf 936845489046421518) (lf 745539) (lf 745539)) (lf 9372026984762366017710) (lf 3342701))) (node (node (node (lf 73733) (lf 1116999920575774750) (lf 73733) (lf 73733)) (node (lf 864788446912544936) (lf 1071941381091909658) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15101239497) (lf 1071953479344177188) (lf 15101239497) (lf 15101239497)) (lf 17114816731)) (node (node (lf 1946361875) (lf 1026927930309902400) (lf 1946361875) (lf 1946361875)) (node (lf 1126004373065261234) (lf 1112497972765573188) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1843409) (lf 8191246184813662093372) (lf 1843409) (lf 1843409)) (lf 3227913)) (node (node (lf 14966579343) (lf 138548935098396) (lf 14966579343) (lf 14966579343)) (node (lf 1728707) (lf 96766151098376) (lf 1728707) (lf 1728707)) (lf 909419) (lf 3293509)) (node (node (lf 11342749833) (lf 9297996781644673400884) (lf 11342749833) (lf 11342749833)) (node (lf 15906513101) (lf 8781532962685419290638) (lf 15906513101) (lf 15906513101)) (lf 132507191877809) (lf 3408249))) (node (node (node (lf 9597689991) (lf 878297596391964716) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593337380) (lf 1062939679261089828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 8191246171619522560036) (lf 1794139) (lf 1794139)) (lf 139105000128700)) (node (node (lf 14429708439) (lf 1008922877850550356) (lf 14429708439) (lf 14429708439)) (node (lf 106115557187757) (lf 1112511167710609488) (lf 106115557187757) (lf 106115557187757)) (node (lf 15906676901) (lf 891820486949388356) (lf 15906676901) (lf 15906676901)) (lf 3162395)) (node (node (lf 123158188490904) (lf 105565599039546) (lf 123158188490904) (lf 123158188490904)) (node (lf 12027736542807803314182) (lf 8707754990291166740488) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 68726792429613) (lf 3342673)) (node (node (lf 1342130966965354530) (lf 9372081028500401651824) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 62128917192777) (lf 792723704705744922) (lf 62128917192777) (lf 62128917192777)) (lf 1859795) (lf 11543273516))) (node (node (node (lf 79791760605869319544422404) (lf 1008913530592428078) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1564839) (lf 108863463284806) (lf 1564839) (lf 1564839)) (node (lf 8389402653) (lf 999902483181191228) (lf 8389402653) (lf 8389402653)) (lf 70927023841401)) (node (node (lf 10404368998033204142098) (lf 1117015865977405536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362592303) (lf 7305550239107557474312) (lf 4362592303) (lf 4362592303)) (node (lf 9076870067985174806694) (lf 8781650087062056714310) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522857)) (node (node (lf 88255274414894044026257412) (lf 136355548954736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14027399367) (lf 7674539167076483022862) (lf 14027399367) (lf 14027399367)) (lf 1957999) (lf 3440993)) (node (node (lf 15906349229) (lf 1112503466297262088) (lf 15906349229) (lf 15906349229)) (node (lf 14295916691) (lf 96767359057946) (lf 14295916691) (lf 14295916691)) (lf 16712114389) (lf 16644595832)))) (node (node (node (node (lf 9518817198302440767492) (lf 900827138327379996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1071961176731410574) (lf 98418103107610) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14430036119) (lf 8781587012478017601562) (lf 14430036119) (lf 14430036119)) (lf 2039993)) (node (node (lf 148437156880390) (lf 1008908577555374138) (lf 148437156880390) (lf 148437156880390)) (node (lf 12953526441) (lf 936852081955274803) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161129118) (lf 1071978768916922462) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162371)) (node (node (lf 1302559) (lf 85772107743256) (lf 1302559) (lf 1302559)) (node (lf 12953575601) (lf 7674584199774221926408) (lf 12953575601) (lf 12953575601)) (lf 1117024664420122792) (lf 3506491)) (node (node (lf 1384489) (lf 8855301941074556616748) (lf 1384489) (lf 1384489)) (node (lf 1695949) (lf 96766553751566) (lf 1695949) (lf 1695949)) (lf 9372022478413690945710) (lf 3309935))) (node (node (node (lf 565253) (lf 878300894658461736) (lf 565253) (lf 565253)) (node (lf 1080969475564863656) (lf 96768030072868) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14295834777) (lf 7674692301558441803812) (lf 14295834777) (lf 14295834777)) (lf 9372081034554964132026)) (node (node (lf 5704491033) (lf 1135014321366990912) (lf 5704491033) (lf 5704491033)) (node (lf 35738222026805) (lf 1062957276212330564) (lf 35738222026805) (lf 35738222026805)) (node (lf 15772442787) (lf 8191291220809935880252) (lf 15772442787) (lf 15772442787)) (lf 3244303)) (node (node (lf 10671595673) (lf 102266124582956) (lf 10671595673) (lf 10671595673)) (node (lf 11953940565910847266882) (lf 8191201120230085984264) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 15906726115) (lf 3227975)) (node (node (lf 12416524425) (lf 9298185932829023305780) (lf 12416524425) (lf 12416524425)) (node (lf 1941709) (lf 8707754993589701623822) (lf 1941709) (lf 1941709)) (lf 16174948529) (lf 3219847))) (node (node (node (lf 10134610055) (lf 900827139401121836) (lf 10134610055) (lf 10134610055)) (node (lf 1098981675520925874) (lf 1071955128611618852) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 745499) (lf 8707800041680603316260) (lf 745499) (lf 745499)) (lf 2089087)) (node (node (lf 3825410057) (lf 1117009268907638868) (lf 3825410057) (lf 3825410057)) (node (lf 139101174472885) (lf 1071971072536854608) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307497435301) (lf 936856483223175236) (lf 130307497435301) (lf 130307497435301)) (lf 3293467)) (node (node (lf 11208532131) (lf 136352327729216) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 8707800026287440527368) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13429788191944845590572) (lf 3490135)) (node (node (lf 7315234853) (lf 1112473779482869768) (lf 7315234853) (lf 7315234853)) (node (lf 184725470445649) (lf 7674584209669826576410) (lf 184725470445649) (lf 184725470445649)) (lf 2007157) (lf 13087752250))) (node (node (node (lf 900803497552822404) (lf 1135014320159031342) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 2023591) (lf 129754184122419) (lf 2023591) (lf 2023591)) (node (lf 1567320846489042972) (lf 891820490170613828) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 70927023808625)) (node (node (lf 102815008792731) (lf 1144037463741677664) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 8781289765007005958152) (lf 8523341883) (lf 8523341883)) (node (lf 15504023721) (lf 999913475076243536) (lf 15504023721) (lf 15504023721)) (lf 3260715)) (node (node (lf 95119098552453) (lf 139654889193596) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490512009) (lf 693632416530776078) (lf 13490512009) (lf 13490512009)) (lf 62129856897071) (lf 3424613)) (node (node (lf 4228243471) (lf 1071955126732570632) (lf 4228243471) (lf 4228243471)) (node (lf 8043744303020015894674) (lf 8191201130125690634266) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980549813) (lf 878287699444989976)))) (node (node (node (node (lf 1597573) (lf 1116999920441557020) (lf 1597573) (lf 1597573)) (node (lf 106114751783085) (lf 882803943590625306) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150857) (lf 999883788262293530) (lf 14430150857) (lf 14430150857)) (lf 8523833403)) (node (node (lf 113260302033030) (lf 1080971125435793466) (lf 113260302033030) (lf 113260302033030)) (node (lf 9150449853405299277976) (lf 1062952878165819452) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338129) (lf 130853695914094) (lf 6510338129) (lf 6510338129)) (lf 3293443)) (node (node (lf 10551960982613777399830) (lf 98966515908636) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 869299194305118384) (lf 738665114269679624) (lf 869299194305118384) (lf 869299194305118384)) (lf 1117024664285675688) (lf 3350935)) (node (node (lf 1333096278779019272) (lf 9371846803936382615596) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1695939) (lf 8191201123528620867598) (lf 1695939) (lf 1695939)) (lf 70926084202577) (lf 3391859))) (node (node (node (lf 13221568645) (lf 963877533915988008) (lf 13221568645) (lf 13221568645)) (node (lf 417827) (lf 882795691481915428) (lf 417827) (lf 417827)) (node (lf 16711950489) (lf 846766898489557028) (lf 16711950489) (lf 16711950489)) (lf 8658067517)) (node (node (lf 10182981046451145162756) (lf 1008916280780783688) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 68723570860085) (lf 1112519962998456388) (lf 68723570860085) (lf 68723570860085)) (node (lf 64328745918501) (lf 8707863105269526151228) (lf 64328745918501) (lf 64328745918501)) (lf 3178773)) (node (node (lf 12953297049) (lf 131952938975276) (lf 12953297049) (lf 12953297049)) (node (lf 8412670172896167502018) (lf 7305793433487435923464) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1126030764565946594) (lf 3260747)) (node (node (lf 7181017123) (lf 9372026958916594040896) (lf 7181017123) (lf 7181017123)) (node (lf 14027448463) (lf 8707800029585975410702) (lf 14027448463) (lf 14027448463)) (lf 2023669) (lf 3408255))) (node (node (node (lf 13356032135) (lf 1080971124496269356) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123072213014) (lf 103366106939452) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070875) (lf 8781650068370359042084) (lf 14967070875) (lf 14967070875)) (lf 115457138711704186634616894)) (node (node (lf 12416393353) (lf 1026938375871692886) (lf 12416393353) (lf 12416393353)) (node (lf 139100905971885) (lf 129754385612908) (lf 139100905971885) (lf 139100905971885)) (node (lf 13208400242012121219110) (lf 8781713136357328388164) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3178789)) (node (node (lf 29140078338083) (lf 131954818023496) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535120453701) (lf 8781650052977196253192) (lf 44535120453701) (lf 44535120453701)) (lf 139104396091565) (lf 3277149)) (node (node (lf 11879686309) (lf 135801498304520) (lf 11879686309) (lf 11879686309)) (node (lf 1080978823360118984) (lf 738675009874329626) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 8389566565) (lf 14228676692))) (node (node (node (lf 900812294652502148) (lf 900827139937992756) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3825639449) (lf 130853695766579) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701911) (lf 1071964475265761348) (lf 69825498701911) (lf 69825498701911)) (lf 70927023743041)) (node (node (lf 981886983952629915) (lf 1135032463510175844) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953575583) (lf 6936669400828223897608) (lf 12953575583) (lf 12953575583)) (node (lf 16711999657) (lf 8781713150650979549278) (lf 16711999657) (lf 16711999657)) (lf 3457327)) (node (node (lf 8412490009117514285188) (lf 6862999537914772619308) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455598217) (lf 7305649321597894688782) (lf 114912455598217) (lf 114912455598217)) (lf 13503521126143666995246) (lf 3424615)) (node (node (lf 61027123585039) (lf 98418103009294) (lf 61027123585039) (lf 61027123585039)) (node (lf 696389) (lf 7305793443383040573466) (lf 696389) (lf 696389)) (lf 991351) (lf 878307490654584856))))) (node (node (node (node (node (lf 548869) (lf 1080971123154092056) (lf 548869) (lf 548869)) (node (lf 131404458762415) (lf 882783600276701198) (lf 131404458762415) (lf 131404458762415)) (node (lf 12618104422856248672278) (lf 882790197950447642) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2089207)) (node (node (lf 13691617412) (lf 1116999922052169780) (lf 13691617412) (lf 13691617412)) (node (lf 3825541145) (lf 16577331328) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862871) (lf 1071965574777389126) (lf 140202833862871) (lf 140202833862871)) (lf 70926889525345)) (node (node (lf 237595) (lf 1144040762276560998) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 8707556831907562078216) (lf 12819226783) (lf 12819226783)) (lf 16711983305) (lf 3408183)) (node (node (lf 6912548903) (lf 9297969755648862617644) (lf 6912548903) (lf 6912548903)) (node (lf 14027399305) (lf 846773496498847758) (lf 14027399305) (lf 14027399305)) (lf 140203907735727) (lf 3244397))) (node (node (node (lf 1597603) (lf 1008913529518686238) (lf 1597603) (lf 1597603)) (node (lf 132503030833321) (lf 1112503467505221658) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101255833) (lf 936845490522816548) (lf 15101255833) (lf 15101255833)) (lf 16980599003)) (node (node (lf 221203) (lf 954870336271843392) (lf 221203) (lf 221203)) (node (lf 94905178124558541550665754) (lf 103366106546236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101321425) (lf 8781532987974186729532) (lf 15101321425) (lf 15101321425)) (lf 3383707)) (node (node (lf 10671546511) (lf 126454307012636) (lf 10671546511) (lf 10671546511)) (node (lf 811075) (lf 999895883427069960) (lf 811075) (lf 811075)) (lf 893035) (lf 3195205)) (node (node (lf 11342766217) (lf 8855274920576303972398) (lf 11342766217) (lf 11342766217)) (node (lf 1925339) (lf 7674728318260832927758) (lf 1925339) (lf 1925339)) (lf 132507192107185) (lf 3309941))) (node (node (node (lf 1006706695) (lf 1116999921246863400) (lf 1006706695) (lf 1006706695)) (node (lf 1466515) (lf 936847139790258212) (lf 1466515) (lf 1466515)) (node (lf 1117010369560772760) (lf 8781532974780047196196) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 139104664527037)) (node (node (lf 10671562903) (lf 1135017070347386952) (lf 10671562903) (lf 10671562903)) (node (lf 95509714816837451367415836) (lf 1062958371697426502) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15369789637) (lf 7674737355146901635140) (lf 15369789637) (lf 15369789637)) (lf 3326229)) (node (node (lf 123155906789528) (lf 105565196386356) (lf 123155906789528) (lf 123155906789528)) (node (lf 56630687899719) (lf 882780302345797640) (lf 56630687899719) (lf 56630687899719)) (lf 68727060930661) (lf 3244369)) (node (node (lf 1342104577880981538) (lf 9372081006510169096264) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14966972559) (lf 8781713106670514438158) (lf 14966972559) (lf 14966972559)) (lf 2056419) (lf 10603749406))) (node (node (node (lf 40134926082057) (lf 878307492130979886) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564851) (lf 135802840809540) (lf 1564851) (lf 1564851)) (node (lf 8389402715) (lf 882808892869345340) (lf 8389402715) (lf 8389402715)) (lf 1148555360443547838)) (node (node (lf 50031738740763) (lf 1026943873429831776) (lf 50031738740763) (lf 50031738740763)) (node (lf 9298023808194401632412) (lf 792711608869699592) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16040911015) (lf 8781587036667273412678) (lf 16040911015) (lf 16040911015)) (lf 3375401)) (node (node (lf 88253503491431971867082756) (lf 138553498501216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512069) (lf 6936669404126758780942) (lf 13490512069) (lf 13490512069)) (lf 9298240007368015970476) (lf 3277151)) (node (node (lf 12684992677) (lf 891787497708085256) (lf 12684992677) (lf 12684992677)) (node (lf 6107619411) (lf 999895884635029530) (lf 6107619411) (lf 6107619411)) (lf 112434676557187076642734132) (lf 15436636262)))) (node (node (node (node (lf 286739) (lf 774704902311346204) (lf 286739) (lf 286739)) (node (lf 855780697969049742) (lf 1112518859862933518) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430134471) (lf 8781541976481743814682) (lf 14430134471) (lf 14430134471)) (lf 1693419988264583224)) (node (node (lf 25840603750407) (lf 900827140340645946) (lf 25840603750407) (lf 25840603750407)) (node (lf 12416622761) (lf 1112496872717058108) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194702) (lf 1071971072335528016) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926621089857)) (node (node (lf 12684861595) (lf 1135043458626453624) (lf 12684861595) (lf 12684861595)) (node (lf 1441187619047702584) (lf 6936714436824497684488) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16174882985) (lf 3391803)) (node (node (lf 11745419399) (lf 8855274919476792344620) (lf 11745419399) (lf 11745419399)) (node (lf 876611) (lf 999895883829723150) (lf 876611) (lf 876611)) (lf 8855513644349823500462) (lf 3211631))) (node (node (node (lf 2483101701) (lf 1144021518340046878) (lf 2483101701) (lf 2483101701)) (node (lf 1080961229026328744) (lf 98416626499610) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16711950549) (lf 96768030146596) (lf 16711950549) (lf 16711950549)) (lf 17114816699)) (node (node (lf 3556974611) (lf 1035935129564659776) (lf 3556974611) (lf 3556974611)) (node (lf 1126003273486450842) (lf 936856486645727300) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6913040483) (lf 8707755018878469062716) (lf 6913040483) (lf 6913040483)) (lf 3326217)) (node (node (lf 14966841503) (lf 139648446742556) (lf 14966841503) (lf 14966841503)) (node (lf 1859779) (lf 7231970428395444469768) (lf 1859779) (lf 1859779)) (lf 876643) (lf 3342661)) (node (node (lf 101716705222793) (lf 7896071253637961613364) (lf 101716705222793) (lf 101716705222793)) (node (lf 1712333) (lf 882783600880680974) (lf 1712333) (lf 1712333)) (lf 16175177937) (lf 3449251))) (node (node (node (lf 10134560903) (lf 878300894926897196) (lf 10134560903) (lf 10134560903)) (node (lf 134702859460773) (lf 1062947929356861476) (lf 134702859460773) (lf 134702859460773)) (node (lf 778331) (lf 8707755005684329529380) (lf 778331) (lf 778331)) (lf 139105000063164)) (node (node (lf 7895918115861830975622) (lf 1026937276360065108) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916399665309) (lf 1062963873282097232) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443547845) (lf 8191291225207982391364) (lf 16443547845) (lf 16443547845)) (lf 3195163)) (node (node (lf 1335331) (lf 116560715481146) (lf 1335331) (lf 1335331)) (node (lf 12027736550504384708614) (lf 8781541966586139164680) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13429788193594314408036) (lf 3359063)) (node (node (lf 1342130966965370914) (lf 12013928567) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1513271053890756680) (lf 6936714446720102334490) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 1859763) (lf 13087637548))) (node (node (node (lf 9740205152083657170950) (lf 1026927929101942830) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1564823) (lf 135802975027270) (lf 1564823) (lf 1564823)) (node (lf 8389304349) (lf 1062952877964492860) (lf 8389304349) (lf 8389304349)) (lf 70927023841393)) (node (node (lf 10404369013426501156891) (lf 1135030259721961539) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4362592287) (lf 7674485120582419595272) (lf 4362592287) (lf 4362592287)) (node (lf 16175128805) (lf 8781713137456840015942) (lf 16175128805) (lf 16175128805)) (lf 3162411)) (node (node (lf 88255274414894044227608580) (lf 138554572243056) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14027399367) (lf 8191048001141289992206) (lf 14027399367) (lf 14027399367)) (lf 62129856929895) (lf 3514795)) (node (node (lf 1062952877965025444) (lf 1062947927477813256) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14698602707) (lf 7231970438291049119770) (lf 14698602707) (lf 14698602707)) (lf 16712114357) (lf 16912449603)))) (node (node (node (node (lf 1106053) (lf 954870333855924252) (lf 1106053) (lf 1106053)) (node (lf 8781505959783715618958) (lf 846775146571595802) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976533143) (lf 936833393478991898) (lf 122609976533143) (lf 122609976533143)) (lf 2056315)) (node (node (lf 148437157003279) (lf 1008913531397734458) (lf 148437157003279) (lf 148437157003279)) (node (lf 12953526425) (lf 936852084572684348) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918370892693662) (lf 122057602891870) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3195139)) (node (node (lf 17044242358287) (lf 92369446043676) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953559225) (lf 8191093033839028895752) (lf 12953559225) (lf 12953559225)) (lf 1080990369708572840) (lf 3195197)) (node (node (lf 31338833158153) (lf 9298023798844391161900) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679555) (lf 7231970431693979353102) (lf 1679555) (lf 1679555)) (lf 1974385) (lf 3342703))) (node (node (node (lf 4630814725) (lf 878307491728326696) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 135801498533924) (lf 1466419) (lf 1466419)) (node (lf 16711852185) (lf 8191201135623248773156) (lf 16711852185) (lf 16711852185)) (lf 2072701)) (node (node (lf 5704687641) (lf 1144021520621748288) (lf 5704687641) (lf 5704687641)) (node (lf 35738222026797) (lf 1062957272185798724) (lf 35738222026797) (lf 35738222026797)) (node (lf 8634112179769926238370) (lf 8707800054874742849596) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3260687)) (node (node (lf 12953313437) (lf 105564659515436) (lf 12953313437) (lf 12953313437)) (node (lf 11953868501719538221060) (lf 8707709954294892953608) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16846266603) (lf 3162443)) (node (node (lf 6789194545579406164104) (lf 9298239976024551850036) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027448519) (lf 8781541969884674048014) (lf 14027448519) (lf 14027448519)) (lf 1085498367919390896) (lf 3416479))) (node (node (node (lf 11208351879) (lf 1008900880973979692) (lf 11208351879) (lf 11208351879)) (node (lf 1098979476296319140) (lf 1071946879254511652) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6376087579) (lf 8781587017975575740452) (lf 6376087579) (lf 6376087579)) (lf 70927023726687)) (node (node (lf 1261038683667218440) (lf 1135023667417153620) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106115557073053) (lf 114361222824016) (lf 106115557073053) (lf 106115557073053)) (node (lf 9003074083391570215076) (lf 8707863109667572662340) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326235)) (node (node (lf 1017911383462019235) (lf 138551351017536) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8486466154191170060422) (lf 8781587002582412951560) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13429788193594314358828) (lf 3178845)) (node (node (lf 7315365933) (lf 806234502379896840) (lf 7315365933) (lf 7315365933)) (node (lf 1513271053890756680) (lf 8191093043734633545754) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 8121131109) (lf 13087801408))) (node (node (node (lf 900812293645844612) (lf 1144021519413788718) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9076653869361316282518) (lf 129754386006124) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1567320846086340636) (lf 936856486444400708) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 70927023808609)) (node (node (lf 120407194837147) (lf 1035953271707844708) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228243487) (lf 639585922467348488) (lf 4228243487) (lf 4228243487)) (node (lf 16712081639) (lf 8781713142954398154832) (lf 16712081639) (lf 16712081639)) (lf 3309867)) (node (node (lf 125905692598437) (lf 9298113862040845713436) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512009) (lf 792723703900438542) (lf 13490512009) (lf 13490512009)) (lf 61030076833839) (lf 3457381)) (node (node (lf 7449600047) (lf 98415418540040) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 8707709964190497603610) (lf 1744981) (lf 1744981)) (lf 16443547861) (lf 878294296514854936)))) (node (node (node (node (lf 1204359) (lf 1134992876326379548) (lf 1204359) (lf 1204359)) (node (lf 132503030849709) (lf 882790197346467866) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711868629) (lf 8781713113267584204826) (lf 16711868629) (lf 16711868629)) (lf 8255266875)) (node (node (lf 113261375774854) (lf 1116999922454822970) (lf 113261375774854) (lf 113261375774854)) (node (lf 1531963) (lf 1112518862949941308) (lf 1531963) (lf 1531963)) (node (lf 8657838175) (lf 7305793462074738245692) (lf 8657838175) (lf 8657838175)) (lf 3318163)) (node (node (lf 10671579287) (lf 105563585773596) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 846773496096194568) (lf 1597507) (lf 1597507)) (lf 1925227) (lf 3375425)) (node (node (lf 97318121824421) (lf 9298113870836938735660) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794255) (lf 8707709957593427836942) (lf 1794255) (lf 1794255)) (lf 70926084186193) (lf 3424627))) (node (node (node (lf 1351813) (lf 1008913530189774888) (lf 1351813) (lf 1351813)) (node (lf 417811) (lf 882803944261713956) (lf 417811) (lf 417811)) (node (lf 16711753881) (lf 7305793448880598712356) (lf 16711753881) (lf 16711753881)) (lf 8389566573)) (node (node (lf 10182981059645553131524) (lf 1026930679290298440) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 68723570860061) (lf 107764153057348) (lf 68723570860061) (lf 68723570860061)) (node (lf 59930162274341) (lf 8781650081564498575420) (lf 59930162274341) (lf 59930162274341)) (lf 3195157)) (node (node (lf 15100780697) (lf 138550008840236) (lf 15100780697) (lf 15100780697)) (node (lf 7822338331541218279556) (lf 7674728314962298044424) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1941613) (lf 3293515)) (node (node (lf 7181131821) (lf 9298167929425630068808) (lf 7181131821) (lf 7181131821)) (node (lf 14966972615) (lf 8781587005880947834894) (lf 14966972615) (lf 14966972615)) (lf 2056437) (lf 3441023))) (node (node (node (lf 7305658333200028598407) (lf 1116999921515298860) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1515699) (lf 135802303938620) (lf 1515699) (lf 1515699)) (node (lf 14698569883) (lf 999889285820432420) (lf 14698569883) (lf 14698569883)) (lf 140204578824415)) (node (node (lf 1253513) (lf 1080981571400237142) (lf 1253513) (lf 1253513)) (node (lf 139100905971869) (lf 135805524770924) (lf 139100905971869) (lf 139100905971869)) (node (lf 13208400238163494748198) (lf 1062957272789778500) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3195173)) (node (node (lf 29140078370853) (lf 138551887888456) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 999873892657643528) (lf 40136939708425) (lf 40136939708425)) (lf 139104127590573) (lf 3293533)) (node (node (lf 130304007577765) (lf 846775145363636232) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069898670284) (lf 846773497304154138) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 8389566549) (lf 14362894422))) (node (node (node (lf 13758603397) (lf 954870335466537012) (lf 13758603397) (lf 13758603397)) (node (lf 8120639541) (lf 130853897633902) (lf 8120639541) (lf 8120639541)) (node (lf 53332690001951) (lf 107763951730756) (lf 53332690001951) (lf 53332690001951)) (lf 70927023611969)) (node (node (lf 981886983818403986) (lf 1144039662764933220) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114341567) (lf 7231817306008113594376) (lf 17114341567) (lf 17114341567)) (node (lf 15503794345) (lf 1062971566440939614) (lf 15503794345) (lf 15503794345)) (lf 3391797)) (node (node (lf 8412526037914533249156) (lf 7084360466799689891884) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646789) (lf 7674584203072756809742) (lf 1646789) (lf 1646789)) (lf 13503584177088541573166) (lf 3457383)) (node (node (lf 11142328850567594819598) (lf 135801498353678) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14295916741) (lf 7674728324857902694426) (lf 14295916741) (lf 14295916741)) (lf 1040503) (lf 900827138058944536))))) (node (node (node (node (node (lf 155655) (lf 1116999920173121560) (lf 155655) (lf 155655)) (node (lf 131403519221903) (lf 1112496869630050318) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104419007622332438) (lf 7674737332057157451802) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2023655)) (node (node (lf 13691617436) (lf 1135014320561684532) (lf 13691617436) (lf 13691617436)) (node (lf 8120639529) (lf 882808885621522483) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862815) (lf 108863463358534) (lf 140202833862815) (lf 140202833862815)) (lf 70926889525313)) (node (node (lf 4093878299) (lf 1117024662070427760) (lf 4093878299) (lf 4093878299)) (node (lf 17114325167) (lf 8781343808202534502408) (lf 17114325167) (lf 17114325167)) (lf 16711983273) (lf 3424567)) (node (node (lf 6912598055) (lf 7084387488397454164012) (lf 6912598055) (lf 6912598055)) (node (lf 14027399305) (lf 882802293517877262) (lf 14027399305) (lf 14027399305)) (lf 140203773452463) (lf 3260781))) (node (node (node (lf 873787397950718084) (lf 1026927928028200990) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 132504104607917) (lf 999897533902471194) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430052505) (lf 999895885306118180) (lf 14430052505) (lf 14430052505)) (lf 16980598971)) (node (node (lf 10403111059) (lf 963877535526600768) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559963) (lf 135802303545404) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843423) (lf 882808889648119868) (lf 1843423) (lf 1843423)) (lf 3178761)) (node (node (lf 14966579351) (lf 131951865233436) (lf 14966579351) (lf 14966579351)) (node (lf 1614019) (lf 1062946278210371592) (lf 1614019) (lf 1614019)) (lf 7449960547) (lf 3227973)) (node (node (lf 101716705222821) (lf 9298059828740921819182) (lf 101716705222821) (lf 101716705222821)) (node (lf 1053962173398220994) (lf 8191237152325639897102) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 16175194321) (lf 3252619))) (node (node (node (lf 4764803079) (lf 1135014319756378152) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 1112503468176310308) (lf 1482805) (lf 1482805)) (node (lf 1117015867253129368) (lf 882795695508586532) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 139105000128748)) (node (node (lf 10671546515) (lf 1144024269602144328) (lf 10671546515) (lf 10671546515)) (node (lf 95509714830349899516968988) (lf 1071965570347876403) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16443613413) (lf 8707755023276515573828) (lf 16443613413) (lf 16443613413)) (lf 3473689)) (node (node (lf 123158188507292) (lf 109963242962996) (lf 123158188507292) (lf 123158188507292)) (node (lf 47833655336967) (lf 7674737322161552801800) (lf 47833655336967) (lf 47833655336967)) (lf 62129722662957) (lf 3260753)) (node (node (lf 1342130966160048162) (lf 9298240000213807661152) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 16040714383) (lf 1062927585975828494) (lf 16040714383) (lf 16040714383)) (lf 2056403) (lf 13087522846))) (node (node (node (lf 9740205143286557491204) (lf 900827139535339566) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1466535) (lf 108863462883379) (lf 1466535) (lf 1466535)) (node (lf 8389353557) (lf 891816092124102716) (lf 8389353557) (lf 8389353557)) (lf 1148553160883421374)) (node (node (lf 50031738707987) (lf 1035951072684589152) (lf 50031738707987) (lf 50031738707987)) (node (lf 9298010295745849426076) (lf 6936615357632695353352) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15503777959) (lf 936857582734803014) (lf 15503777959) (lf 15503777959)) (lf 3424553)) (node (node (lf 88255274414894044227608610) (lf 126459138850916) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13490512069) (lf 7231817309306648477710) (lf 13490512069) (lf 13490512069)) (lf 9298226494919463764140) (lf 3318163)) (node (node (lf 130304812884133) (lf 891811141637423112) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430150867) (lf 1062946279418331162) (lf 14430150867) (lf 14430150867)) (lf 16980582645) (lf 16107044931)))) (node (node (node (node (lf 548883) (lf 878297595318222876) (lf 548883) (lf 548883)) (node (lf 1071961176731410598) (lf 1071934784022142990) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967038151) (lf 8191291202118238208026) (lf 14967038151) (lf 14967038151)) (lf 1693423836756623416)) (node (node (lf 1215997190170861574) (lf 954870335869190202) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12416622745) (lf 891816092325429308) (lf 12416622745) (lf 12416622745)) (node (lf 8265145767599913156766) (lf 114361021497424) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926620958785)) (node (node (lf 12684861595) (lf 1144050657881211000) (lf 12684861595) (lf 12684861595)) (node (lf 1441222253865320504) (lf 7231862342004387381256) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 16711753897) (lf 3440955)) (node (node (lf 15503581351) (lf 9297996777246626889772) (lf 15503581351) (lf 15503581351)) (node (lf 876635) (lf 1062946278613024782) (lf 876635) (lf 876635)) (lf 9372026984762365821102) (lf 3260783))) (node (node (node (lf 4630585349) (lf 878296496611885096) (lf 4630585349) (lf 4630585349)) (node (lf 1080969475564880044) (lf 96768029515812) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101239449) (lf 7231970443788607258660) (lf 15101239449) (lf 15101239449)) (lf 16846250171)) (node (node (lf 5704458259) (lf 1080971125838446656) (lf 5704458259) (lf 5704458259)) (node (lf 1126004372998078618) (lf 1112503470323793988) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181492323) (lf 8781541995173441486908) (lf 7181492323) (lf 7181492323)) (lf 3162383)) (node (node (lf 122606218076303) (lf 95669054717996) (lf 122606218076303) (lf 122606218076303)) (node (lf 1613893) (lf 7305757404690416893960) (lf 1613893) (lf 1613893)) (lf 1007723) (lf 3162439)) (node (node (lf 12416589993) (lf 9298059832039456702516) (lf 12416589993) (lf 12416589993)) (node (lf 15906480325) (lf 7674737325460087685134) (lf 15906480325) (lf 15906480325)) (lf 16175177905) (lf 3473785))) (node (node (node (lf 11208302727) (lf 878304193461829676) (lf 11208302727) (lf 11208302727)) (node (lf 846777897163571364) (lf 1062939679999754276) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 745555) (lf 8781541981979301953572) (lf 745555) (lf 745555)) (lf 1139548161054703804)) (node (node (lf 1253401) (lf 1035944475614822484) (lf 1253401) (lf 1253401)) (node (lf 139100906021037) (lf 1112518864292118608) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443547813) (lf 8707800059272789360708) (lf 16443547813) (lf 16443547813)) (lf 3244315)) (node (node (lf 2617548835) (lf 138550948364346) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489772093634) (lf 891787501600555016) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 13429734148749317144620) (lf 3424599)) (node (node (lf 1417261) (lf 806222407751811080) (lf 1417261) (lf 1417261)) (node (lf 184724396580936) (lf 7231862351899992031258) (lf 184724396580936) (lf 184724396580936)) (lf 1728691) (lf 13087653934))) (node (node (node (lf 9740205152083657170948) (lf 1080971124630487086) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 2023615) (lf 114361223217232) (lf 2023615) (lf 2023615)) (node (lf 1567320846489043028) (lf 1071960077219250236) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 70927023841377)) (node (node (lf 10404369013426366930962) (lf 1135030264486920288) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4228341807) (lf 8190993954647226564616) (lf 4228341807) (lf 4228341807)) (node (lf 16711999717) (lf 8707863116264642429008) (lf 16711999717) (lf 16711999717)) (lf 3195179)) (node (node (lf 95119098552483) (lf 139654083887216) (lf 95119098552483) (lf 95119098552483)) (node (lf 114912455614601) (lf 8707556835206096961550) (lf 114912455614601) (lf 114912455614601)) (lf 62129856929839) (lf 3375461)) (node (node (lf 1433647) (lf 1112518859460280328) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 7305757414586021543962) (lf 14430134419) (lf 14430134419)) (lf 16980549861) (lf 16913031292)))) (node (node (node (node (lf 1204357) (lf 1008913529384468508) (lf 1204357) (lf 1204357)) (node (lf 1071961176664227982) (lf 1112492472388780058) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 8707863086577828479002) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8523849851)) (node (node (lf 1215997190170861574) (lf 1026927929907249210) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16711688377) (lf 999902483382517820) (lf 16711688377) (lf 16711688377)) (node (lf 9371950412022486253726) (lf 1071986465498316908) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3227907)) (node (node (lf 34636696870927) (lf 94568469331996) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953559217) (lf 8707601867903835865096) (lf 12953559217) (lf 12953559217)) (lf 1117019166727536808) (lf 3277117)) (node (node (lf 1333096278779019300) (lf 8412616112101741101100) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1794253) (lf 7305757407988951777294) (lf 1794253) (lf 1794253)) (lf 70926084202605) (lf 3441009))) (node (node (node (lf 1122437) (lf 900827139132686376) (lf 1122437) (lf 1122437)) (node (lf 434227) (lf 846775147242684452) (lf 434227) (lf 434227)) (node (lf 16711950537) (lf 8707709969688055742500) (lf 16711950537) (lf 16711950537)) (lf 8658067565)) (node (node (lf 5704687645) (lf 954873085252239432) (lf 5704687645) (lf 5704687645)) (node (lf 68723839311931) (lf 1112518863486812228) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 8781587031169715273788) (lf 1876069) (lf 1876069)) (lf 3293455)) (node (node (lf 15100797085) (lf 109962706092076) (lf 15100797085) (lf 15100797085)) (node (lf 11953940559313576148996) (lf 8781496930589865377800) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16040943843) (lf 3195211)) (node (node (lf 3959808045) (lf 9372026952319524274228) (lf 3959808045) (lf 3959808045)) (node (lf 14966989007) (lf 891790800135438350) (lf 14966989007) (lf 14966989007)) (lf 811091) (lf 3539325))) (node (node (node (lf 13355835527) (lf 1026927928967725100) (lf 13355835527) (lf 13355835527)) (node (lf 1098981675319574692) (lf 98417297588260) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967070931) (lf 936838891037130788) (lf 14967070931) (lf 14967070931)) (lf 70927023595583)) (node (node (lf 10268893321) (lf 1144030866671910996) (lf 10268893321) (lf 10268893321)) (node (lf 139101174472877) (lf 135803645722704) (lf 139101174472877) (lf 139101174472877)) (node (lf 1892455) (lf 8781650085962545086532) (lf 1892455) (lf 1892455)) (lf 3440927)) (node (node (lf 1351717) (lf 123158724870216) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 936823497874341896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 139104396091621) (lf 3195229)) (node (node (lf 59927477723173) (lf 96766150467592) (lf 59927477723173) (lf 59927477723173)) (node (lf 8855446076609906966728) (lf 8707601877799440515098) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8121131093) (lf 13422362691))) (node (node (node (lf 7379454317793297612932) (lf 878304193998700596) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4362543157) (lf 129754184212588) (lf 4362543157) (lf 4362543157)) (node (lf 1567320846488993820) (lf 999906881227702340) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 70927023808577)) (node (node (lf 837756402579759250) (lf 1080989267981631588) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953575611) (lf 6051225685288554807304) (lf 12953575611) (lf 12953575611)) (node (lf 16175128777) (lf 1062963869859545168) (lf 16175128777) (lf 16175128777)) (lf 3326251)) (node (node (lf 6641602578041397330052) (lf 7379472340983537303592) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399365) (lf 6936714440123032567822) (lf 14027399365) (lf 14027399365)) (lf 69826438291503) (lf 3359079)) (node (node (lf 7449468943) (lf 806229005224329230) (lf 7449468943) (lf 7449468943)) (node (lf 5704933445) (lf 8781496940485470027802) (lf 5704933445) (lf 5704933445)) (lf 16443547829) (lf 878296495538143256)))) (node (node (node (node (lf 1335431) (lf 878294296917508126) (lf 1335431) (lf 1335431)) (node (lf 106114751783081) (lf 1112496870435356698) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150809) (lf 1062934183045595162) (lf 14430150809) (lf 14430150809)) (lf 8255135803)) (node (node (lf 113261375897743) (lf 1135014320964337722) (lf 113261375897743) (lf 113261375897743)) (node (lf 4094124059) (lf 1071960072789655603) (lf 4094124059) (lf 4094124059)) (node (lf 70925010329681) (lf 7674728343549600366652) (lf 70925010329681) (lf 70925010329681)) (lf 3326211)) (node (node (lf 10671579279) (lf 109961632350236) (lf 10671579279) (lf 10671579279)) (node (lf 565315) (lf 882802293115224072) (lf 565315) (lf 565315)) (lf 7449976939) (lf 3440961)) (node (node (lf 11342766245) (lf 8855446056262632734764) (lf 11342766245) (lf 11342766245)) (node (lf 1925327) (lf 8781496933888400261134) (lf 1925327) (lf 1925327)) (lf 1657395039200723052) (lf 3473779))) (node (node (node (lf 1613957) (lf 1026927928699289640) (lf 1613957) (lf 1613957)) (node (lf 1482931) (lf 882795694904606756) (lf 1482931) (lf 1482931)) (node (lf 1117015867253227720) (lf 7674728330355460833316) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 8389500989)) (node (node (lf 2080579607) (lf 1035937878545055816) (lf 2080579607) (lf 2080579607)) (node (lf 35738221977645) (lf 936857586157355078) (lf 35738221977645) (lf 35738221977645)) (node (lf 13134604257418382426180) (lf 999902479959965756) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3227925)) (node (node (lf 15101075613) (lf 125356003328046) (lf 15101075613) (lf 15101075613)) (node (lf 8412634141899923931268) (lf 8191237149027105013768) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129722712165) (lf 3342667)) (node (node (lf 3959808035) (lf 9371954905720602493000) (lf 3959808035) (lf 3959808035)) (node (lf 16040714439) (lf 936826796409225230) (lf 16040714439) (lf 16040714439)) (lf 2007251) (lf 13087473688))) (node (node (node (lf 1122313) (lf 1144021519279570988) (lf 1122313) (lf 1122313)) (node (lf 1564857) (lf 107763951239219) (lf 1564857) (lf 1564857)) (node (lf 16846119067) (lf 8781713118765142343716) (lf 16846119067) (lf 16846119067)) (lf 140203773386943)) (node (node (lf 1515673) (lf 1117010368419266646) (lf 1515673) (lf 1515673)) (node (lf 139100905906333) (lf 130853897240686) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040911075) (lf 1071964472044535876) (lf 16040911075) (lf 16040911075)) (lf 3227941)) (node (node (lf 55528357437477) (lf 125358553464916) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453641) (lf 8781713103371979554824) (lf 44535120453641) (lf 44535120453641)) (lf 9298240007368016167116) (lf 3342685)) (node (node (lf 12685025453) (lf 1112492471180820488) (lf 12685025453) (lf 12685025453)) (node (lf 1080987069898670280) (lf 882802294323183642) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 8389566517) (lf 15033172035))) (node (node (node (lf 13758734469) (lf 1008913530995081268) (lf 13758734469) (lf 13758734469)) (node (lf 4362543145) (lf 11812208691) (lf 4362543145) (lf 4362543145)) (node (lf 12913288357932669026390) (lf 936857585956028486) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 70926889590897)) (node (node (lf 981886983952621714) (lf 1080990367493259366) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325103) (lf 7305604282303086018568) (lf 12819325103) (lf 12819325103)) (node (lf 16712081637) (lf 1071986462277091436) (lf 16712081637) (lf 16712081637)) (lf 3473717)) (node (node (lf 8412526040113556504708) (lf 7379508371979579588652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495625) (lf 8707601871202370748430) (lf 13490495625) (lf 13490495625)) (lf 13503584177088541540398) (lf 3539303)) (node (node (lf 97318524477583) (lf 846775145766289422) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443416773) (lf 8191237158922709663770) (lf 16443416773) (lf 16443416773)) (lf 974951) (lf 954870333587488792))))))
set_option maxRecDepth 524288 in
private def p26948 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b52362c71b0d891ae638d86b88e6b1ecc39a46958f661a5236ec7b30db91d4e3b687528eeb1e643ba47718f6a1e6a3b3c7b50ee11c363da870c8bcb1d9c2f247198ece1c6234bc7a70d2d1cce3d387328e0f1ec438346938f621a4a3b0c7b10ec117963d285e48b731e8c2dc473d8f4216e239dc79d0b711ce63cf85b887231cec1c847378e720e4239ac73707211c2639e83908e0f1cd41c8425b8e12096a382c70704b51a66382825a80271a6400946958d2a004a34fc69f00251a6e34d80128d2f1a5c00946938d26004a70bc10b01060e5c07c4e0180760cfa109c6050425351e3028d4686af0ca41ab434f86520d3a330c6050cc10abe12082ae855b090415646698c0a19a2331c6050cc50fce19583f2867b0c9c19e46678c0a199a054c2450151094e11f82529a07181c68144eb8c0e13aa13bc5e304ed0d56194835486a30ca41a844b5865a12d219dc32706750d061938340867f0c9c19f41558486055220bc609082d34161e38e008f230eec6d9478f864e34123b2c57d09061e3c3c887649c2b1c943544e13877e0e9a6bac3bd1ae938460ff82748f271d9c3c94e0f898a13342e84e0d8caa15f2705c3191c0901ee1c4807a9c131aa435880670122033c08981449c0b01347024e07862608141184e05809e09d268dc2851a35380e19b8d1f9a82153a356c71b0d5906061af83d080f703740d8807980f2005403d417984b616e468f87048033060400c81789c030154104809c9bff36a42a94dfd836609d26fdc1c91bf31a74369470b84b61c8438546cd8f661b326fbc5e70c91262e14f898a9beb0c9c1d4833c9bdf116c0978dee9be70c9c020833e9be318dc653475b8eb61e443944def81f237b600e809a9b9718ac33246ed9b961bb26f5c3ad1b2937a6183820e9bcf027c2c284928d971b2c05d87b10d753796268817c9bc703740a44de18c7e15423bdc7ad0ef5377e2a88ddd8c6e32e23cdc79b0b71376e077800d0395376614f8c149baf007c0bd46d98eda1b626eac021074d374e31b8cb09ba311c43c1c7570e851af63c187b30e8501be3d986bc80db01bc000806c8d7f1e9c35f4dcf814a03ba6e6c6cb1b971ec4391474f8f5a1d3a6e4c189041d0aae12082aa9b8f012c04e4dc5874e14de29c85370ba1370e193803b06fe0cfa6e0c65f092536fe31382aa9b7b0cb42e847158f661c526ddc49d08e536e669c87809b6f07bc0e347178f221c5a3abc7b30ead36d619383b1007e134419f4db38096026a24bc6090c0a125a6d8c397072636be3048605091936b61cc839309c616a42c646d18f221b426d5c20d0b2536a63c4875c9b4f091412180269b4b138c1b383529b470a7c4994da18e960f3a6cfc017076602226cec125025209d26cdc18502e51e263b38788892b0ec40444491892a0e742484d99873e0e9424747038c0a0c0c38146658c0a1992154c24105511cfe39f839086031c943a142a986020aa26cbc29705fa0c6a6cac38307b11aae3d386aa9b271ac46c8c7b30f05363e28584469b1b06ac0bb42a58472038c1524d8b84720a926c4c455023203aa6c3c0a501d51c963d987249b0b169c1eb4d838e661e9c359460f8bf6183a6c0c305041935fe27c83529afb168425386a2843f0be410f4d7b898617426bcc605090a19941368416843f062410f820c9aef03740394d75881e123a6b9c3070b191ee614982fd04520c6a3a6c5fb0bae342430687b90e99346e0cb825b1a361b92364c5f304a91a8e30286210cc1035635186c901a935c611f82d3051617cc12947b98f721ea2374c7990dd135be120862d055d35b62ad864c9ad7158c6b4c5ef0c95095e11f82569acf08fc14582529acb1bf43d54d638be6192a3bec7510e3f1e643be46fd8f6a1bf2381c62d0cc91a96352870304b51b9e38f87ad0dcd1dde3dc87768e3b172413a46a1850a1a82186c71d0619279e1ad89e69ac30d6c58f4d55870635526afc3830b660f6a363c2410c0a18b42e84251847e094212ac23f04a91a860cd86e90d421b1c06a4d5d89560f626adc63718f135661c480749aaf0d1459d4d5589560f5a6a9c15f032d354629285509a9f1ee43a642138c42198a108c21104d6084a360c153032119463c886c0849f08fc127464d8ca216f43264d4d8482189c1564d4b84820aa26a4c25b1a361c726a3c2fd0cc9351620783509a8707a41d9803d010935063c287278f4e1c9a204c6010811341601f8d048df307f412d86f90f5a1c1a1a9c32906a534fe01f83b1010934f61498299029134ee0ed80848df71e6437d4d398f621bb269bc7910eb534d618f84bd066d1bd618f84bd006a0cda34ec69d0de934ce29883a69a6316c41ee4d2f806a0c7c19b816b1a5b1cac370c7670dc134ae22b85d08ddf1ecc3774d298126343668686ee9a4f0eec1ed4d2588b60e9a691c3b90b4e0f6a690c1b100e9347e3da879a8e5f1ec43974d1d8a4a153a68dc7b90e0534660f785950459345e02480928b470eac2d18d1587720f6a689c3090c42341a357c7b10d5d035e06b82749a231ec43654d0f8d9a34363d986b09a170eb404246df8f4e1b7a1f0c3bb01390f7e1ef839307c134261f184049a0f181424386649a0b0ec419f45878c0a161c681c18f09d5340625684c084ef09dc11b8163057e092a0d1c1af034609d20b9c4ad09b505be0b78173004d) (q (ReplayFast.packedGroup 6 0x5441c8873f0e6e1b44371872701d605ac05b83388d6b01fc1918b99025632cc08f8bf108aa044c65a8d870da21b4c34e852507220c7c0088321193e32a469f80570782073c6db809c8a871b4435a8090864701fc0898543196a14941918c9f063e1cfc36a8d870e6e1c9c7208b31006e02047218c3303b631a2721c035097a38c2720c07f0226150c65a85250646327c18f87351c531ac426f4d878202042c6c38bf08a87114c2268bf1024632ca191c03f076232d4292807f02260c9469f8101021604d40e78bf108a6029471480eb0f021b6c368839100220014190800b01aa32a40f78c691a7630cc728854f02d216540c9823081ab025c68681c680ff035403f8e4082b70fec01986cf1a221c9c3aa8e310a8611d2046cdcd1c6101fe65a852500fe2cc40ad832318d200dc040808d196a076c61980351cb5377600e8072864732d4292808d063e04040858bf108a60fec38387551bba11d203fccb50a4a0c8c0468e5318d239740ad807f1c86245a72fc151038d3976046802f196a02040ad81db1866396e25e8e310e561e246ee85529cb317d420085cb09a93956271834e8647023418f8cb501aa14941918b31005e39545cc83c70f4a026c654801d002a0d7470b83fb066a2fc472bc72308a61c1a191ccb50a4a023418f803701060404085803307f62fc422980a50e7e1c1c3628723017638c419a80cf097a0c8a72accb50a4a023418f802f1ca6395400b803d186612f471887230e0e112c22980f917e1395665a808d0a4a020c729c02f008a0c7c080810b17e2114c05287350e7e1ac436a869f1c4e06fc049408d81aa390464f808d02020c92728c4b71c9f0d9c3c7408d993e02341924d2587863492726c1ef0125392e018816d017a12dc1fa83409c930144013408d811a31a2722c5950a9d02367228b311a7e073c0858bf1014a114c01f83b1196a035469d8c33006214940a88e491b821cfc36a86f701d602340e34e49876200fc1908ca9077e0da4028833d00e6107c1a84e459c8a31a2723c40f069d3916015804502162fc40528453007e0ec465a8d3b1866370465a8ddd1c7319343f64e158d62024a6e0c52502a2196e34f873e8543149439a427b9c2a0cda06accb5196e37041508b9901aa040472181cf04f61e946548321196a32dc28f865a8e030d7419a42a381ba01e206accb5196e147c1508b990f4a32a41908e3901aa09ec151463d8e0e1e0213dc453089a2fc43b68cb281ab38e41508b990f4a32a41908cb5196e147c0858bf108a6029439f87070d8a1b543c0872301d615442a7863d1c8a327c01983fb097a02ec05e8335017e09ec125835d01aa1c02722c51f173231a401f83b10f4a32a41908d3b186600c40a8873f0dee1a7c0e3804303de026271cc2a1173232d465b851f039e34fc64f8e45010e02041c98e03802a026a6efc31f097a0d7470142a1996a32dc6e082a08e771cec0e34a958eaa11c2150ccb7054231a2549c54f1a8238c2191c35900f206ac61942a1996a147c0ad82a10202390c1928a92854332d428f815b06462cc401b82a1064a0204549cc9f03b630cc3dec1f702a212f40e38db90a9d0a8665a851f02162fc422982a1193e0c7c32dc7070f02196a150c4530a3e0ec469d8c33006207dc0a882a1038e002c39dc6f70e7d0c8e65a851f02b60c8c1928c9f063e00bc32d87810f0a1c1c393844b08a62fc407c8017010238c40ed84bd1865196e6ef8cb4864b0ec401f80828647011465a851f02b6042c5f8845300560a8464f831f05471c1c71c42a1814a147c5498a95076200fc69d8c3303ee05440e386f10de634e437786970da21e043c683250646389c6c485510afa0a8415186370c7a196c39d87bc82b7073c69f8c9f1c86056c5988037010239160198e4482b7073c7218d3f193e0114017815a9c8704040438081072e005c07c810517e1056e0e78d3f193e0c7c72186c51c8a021c0408397002e00f407c8c3317e20fec05280bd02b61a7a722c31f196a042c5f8845307f61c1c39187551c62152c23a4e439a7e327c18f873f0896114c5f8810b01f2005c0404e41973237bc63447798ee21de271fc4a7091d38f60fb81c69c7738846344e398f02377a3d1c44d0f4538de226873e9c6b114c0764e338c6e11d2718c3fb067138be3c9857a9c5334442298e2901d538b622687069c57344422980ef1c53003c3834e2788a6373a712c38100f1388e26b86530af1382e1898e0a9c43081c04e4e1f834608c270ec5250e0d386e1df8e1989c6163226fc045012112d626f84b49bdf081c1e3809e9bcf19741554dc18b2e32e26dfc0451b4b07dc0494d9b808a024a6a2c3c100ae0282684c62d06060aaa3dac1191b12001c04847b386e20d4a3d8c4e306a51eb602b87208f4f06840d682748f4b0f0402b809a8f470c8438347a1878e379a3cfc3c31b811e762ff8d9a8f370ef46a241738bfe05ca26ec5ff09b9136e2ff84da866b0c7c19a4339863e0ce2199c31f06650cde18f8336880b180420247998c023422305c5fb0c1518362fd860c880f1804203465b8bfa196a32cc5fd0cb10d36190834c86970c841a5424b846e092a1a4c32106911dce1208dbe8edb0f146f74721877e3692375c7210dd51cee3d6873a8e0b1eb4382471b8f5a1dca34fc71b0d3d1bde38d86f68dc71c6c37146d58e36) (ReplayFast.packedGroup 6 0x39943938745079e128459c44058942166c1e643f387e614ca1f2c35907ca319c18f8f1d186239941fd872b0e461ca43c48d37080a32b40f185af1d2204040858bef08a61c1c23a851d0c6a1592202c525097a074c6e9855287cb110c023802f063e0d64732872b0e461cb4393869d0e5e1ab43a2834b0692019c03483cf030217fc0608285030a126c2508f1b07f614ac26c85730e0e11441f28465080a1d446a787530dd21ea40cb860f02a239bc0e3823d015a057c2f2873c8887011c1ac84430a4a00bc18f8e650e461cb439387070d5a1d14229844d00ce0f3c5ee8c6b019e12644afc10b1e2d110e023802f06b23994391872d0e4e1ab43a2806700d20f3c0c080cf032616542ce849906b21cbc1a484030696135c78e853d065e0fec22184311cb2144a221c4430a0a257c25e8c3a9e3f1c1c3c085509e3b00f469d4f1b8b3e1e5c2dbc77b0e9e136c2db84048ef31de43ce46ff8dd21bfa231c46306693c6609581489b0f16a46c34f15874a158a787c1ef1a2d3c2e0808472951b3bec1e74a879e1e3c2c03f837d150e3192545c0df01b209d2543c02b008e0d6478a87430e821d1439786ab0696019c03480cf050a03440c28f190d5e2a1c5468a8b15120c843838e690a4a14b465284db194616846c3877f172a1c2c0f980929e33114c2268bed1942042c2538f178246051278ac359079e12846534f13872234dc2374f118c06144a299c5690ac6188c2994e8188b63a02787c37d16593c362648e6a9e170df464e4f09878a04ac04d4f0783de027a782c123028d3c0e35c874a9e031c1c3a04eff814a114c6e04efd8dc61e2a77dc6ad0e9505a60a881689df31ccc3a24ef79c4201547774ef59b22153a779c4530e69398e0528e629de304ac6f74e678256399a777cdef040e367418c81a7045537161948dc48ddb00d43768d349ddb14c42c74eeb8d721cfa774c4c903d938be71787089dcf39d40774ee5896e1e3a771cd2d02d11be617786f89dc3064c1164edf8c7a153a76ec459074d1eee01a84bd067119663b887bb0cb13b6e02480908827104c1a84ed9871201e2598c381166137161df8dc49daf14940e34ed580a20ca41b9879a9d6701447594ed3801a071a768ce650e461abc7664ecf84fa182a766c1f71a2d3b2e08980ea9d931bb419b4ec7802a1dd2762c1510d293b0676080ba9d870dc43d84ec1800e019a75fc0570eeb0ca43ba43038c5a0c0c3314d2983ee34a471e4ebd8e4a39960198e649d77078c0424eb99a6e0e4275bce3d1a1a345a75ac0a3053a03f2009c6d100253ace1ba87b09bfb06946fe4a959a222a52708c09b1c220272758c6c50ebd3abe18485929c230c147084ead867a0cfc26280da9d5714ac0e34ea980a6015413a4ea78bda184c1284ea582a21a4a751c6a50dca066a692c5371a493a862c784ed0b253a4e1948e929d3f016c13a4e9d8a62349274dc04500cd1ec61df87b09d3312742374c6989921e3a34dc03701050c8e34e869a80ff01fc1918e9118d13a5e27185149d2b0ecc0f4803d01113a4e2988e129d230ecc0f180869d1f139c1aa4e8d8d7e1b3a598c3af166132ce01c8cb2812b046404a4e8b85f20c6a744c12b078a36ca743c3c71a0a36746d94e21878e388229ac5350a6714cc2e84e858aca0e9c31a844b08e93a0e2fb82569d03048c07c4e6d869607bc26b858c9c7b14ac0a88e3c9cd314ac39a4e3b8d5e3692269c3af09a5386629883bf0b423862269c4d31be5360e1a58d831a2d361e6f782071a0a04a40928d9d03460c641184cb785fe1dca654c52b0e0d327e3578dbe98670f1c6d9432380fe0c8c1d98037010a078c63443e987d211642e84bf186fe01ca1b4c03b01ba0da2598c4c91c010c8e03f83231a8630cc0858bf108a639b40a88b3119520f0402b87a5013a044c0f78d870da61a740e3852b1c7632da598c07f1a8630cc0a88b310056042c5f880a51d02327c1fd8e6e9ca713245ccc37d0f1d0c8e5cc8e81193e0fec7298ca916620114015810b17e2029403f8e69196e14c41df832309c616842c4858d060e08340c687b2864701fc298831f076616940f18d430ac630cc25b815106460ce2729cb310056042c5f880a502023a0464f835d07f6394c737833503861c8c6888e269d0301fc6348e7f83c634fa73ec367067d35ee2638d7a9cf70c1c331477586e21e6a39cc4c10eea1ce273cc393073e158a73bc09b00a609d2739c5310b4a158a736c07f039e0ecc7368037010939b65988e6d186600ac0858bf1014a114c03f83b3039e05446348d3f010a327c00a831f07f639bc6548e7317320f043d28e21022632dc6c3852b1ceb1b441c84e73839e39b46198c691a7e327c1fd831f02a200ac0858bf1014a01fc1d980451cd21a7c65b872d0a62169419c8e71896e158a737c31f008e0d7434f872d066939b66a1807e9cd714c42d085629cd314ac7294e67878a124a732c3fb0669398e22a873f0daa03aa72dce5b0a6a14cc06dc3fd07fe174206bc0db01ad39861ac8d769cbb057c19b4e5b875e16bc2648562811b02347204cb5807a076c0404cb3835601c2549c03315251ad6253849287d70fac054436986d2014403943238d3e1cb203fccb506462e6435a8325193e0c7c03f812b1966047c5f88455022614941c886d11c83029408280ea9b6f12f4052831f0a4a))) (q (q (ReplayFast.packedGroup 6 0x73c71e4e3b80ae009a715c7411f6525ce1db8f94924b00f4492492d807a079404241c588a60a7c077800d038924a61d18592924b0794044491d808e0d7c48e49218782015c3d283510226100c240491d9f860602147c28f049d01b60368c78811f0554013406d811e16cc667806d198e0d7c3cdc07b168101b62d98ccf0652023c1ac806d00ae1e6c66a83c106a6135c2ca89210b52336c66e865507a615fe02b87490afe1e4c1c7857880db16cc6678595175201b45a085a912422472491c3bd1c8d15f62be8092923b24741e949218b663ef4667491d99b6011471d874080db023c1ac806d05451f5e14f852b1c55023e2d98ccf0fae042c60084531f9e328c04785a919b63374250863b080a1e0e3c184728faf023c3eb806d196a245462185011246057c48b8227043a247448c85a90a1213dc66d8cdd125224940fb85770d1e2ea44968921130e25ca7e7c08f0fae01b40ef8111196a245c48a8c4302be1404491408f8fae16cc667806d0b2a3f3c7e8810103be020401b8b4102260c5c11583d103de1d0408286af1802023c08f8ba89f9f3f3c7e8c10919453f3e0808317028610e40a34fcd8746009a7e5ccc719b63e761038ef892e710e46f7814319b60c5c18984a719ba199c6518cd50c9a195431d89729e033c041e647d78b66333c3eb8fbd12ad1f5e2d98ccf00da16542d487d7175212641ea87410d5e336c7ce8dbf16813e7624c83d50e821abc7ce803700e93e7666d80431b491f5e24c85b3199e16541ea87430b52336c3eb8cdd1f3a328c08e80151e1214ac7a58cd49f3b0ac47ce4fbf8c9a25727cec64d0c7625726ebc40108911ade00a8dd68afb1adc3c9857c8f2b15ec37b879486df0ed41b7822980a20d4a036c06d0b66333a112c3b51f3901b603681b1168101b61148221032616545598ab7044a2ea477c8cc706be3efc1e887450d5601b40a181251f9304a40d1406d9df2331c1af80cf00d93efe110822517523be4663804706be08a40c98595020204440858ca318020a7c713802b0d9e1b44355874700d60f3406784991f7e3c6466a4d7f819e12640a44225844a064c2ca8fc9010e02041c9801500523f141ac835f1afe331a7e4c111194606a40d78cdd0c9a310c127863b1f8f09244a44fc5808a0f447e1cefb00d13f0601b8d0a9f7f127466e4fbd894233721c6c38b001e0e34077829f1f771b4c34e81ca823b04440ef808081df0a7c08380ee814f029c08e80f89f730a341274fb7822202023b2c09b013a044c0f787648aff0f043a487410f261d84241847f0226100c050835703de135c2bf4fb5826e1e927d9c49b07a53c561cb8f149f63399418084049f5f08e4178870a9f5b061426ec4ad09b93eae2cc83d29be716b41d583da8e730ea46f945298a3e14a439c4fa989960ecc0f48e6a9cdb0124357872f1cda024a69ac52503aa0a7c1c887090da21a74077800d0a450b9e01a8d350e561a743c484bd02a2074c2928d2f0a46154c123829d0c6a0b9a7d3c3b303d6021a7b8c3ad1e393c1e2528f70838b344469c80ed038a044c7834fa58d7a153a7d1c02f06c20cd27d0c72f0d5e012479b80911f3f100c7aa4f9d86d60f627cdc04706953e663ad846e9f2f1cac3c4854c9f2b12946ca4f93823e1e927c8ce9f1f1f184c54584469f1b0ca41b2879a9f17015c7c4c3290f351be637c81ca9f0f0d9c6f9479981861e627c2c3ad0d353a3e02d8e8e9d3f016474f4f8387620cf27c0c30901fd3dfe1da83b7082d0d0601f8340951b011454680669efb011c1ae80669ef706a400c4f798e8e0f3a709c3291c2505e625681789eef015c1e083509cab0efc72a4f758c1a1d9c3d54f7386c20f3a7b8c3b707b1265615a8944931f046426f4987890e0c2433345fb8bf60a2405f8704930b1674638497d92fa26544c282b3131d25f67b88987057625f27b8c2b7058225ea7b7c02f04f63daa7b6c301079d3dae1b0802f00cd3da6017802d14791ed668886af0f693d9e36f86ce9ecb181c3028592811f011404740978092025a7b1cccd02322e927b0c30107a13d7e1e880331e4d3b3e2ec8ece9ebb0e941ce8f5b8c0e18142c44f59808a01a204ac0951a1f343c6c440cd802e00540664f578a3e1c1a7aac113091d3d4e0288f5181ba3d3e01b80729d7b3af43a14f4d88a611ca7a5c44d0e693d26024834a9e8f0c141074f45875a020a7a1c3ad07b53d0601b8eba9e7f0eec1ec4f3d8caa120a79dc01701053ce618b822e9e6f01241a44f359c4e02f415d84749e6718fc23a4e4188a63902798c3611cc93cbe3ad84749e5b1b543af4f2b825a0522794c3350ee31d6c23845238a4a072a290c0470691045e017831f08a61d0c3a087450e4a1cd435786ab066a1484291809100ce01a41fc83f70ee2045408b828503061a62793c3010669189613f86249d770ecc75d4dc7878e371a2b4c4ff02f515862b083990ad1351e31084851a8d1b9e22d80fa8317009c6d3818b04e918960cd86e7061d188e3118625074d3c9600a801f02fd082e1058129013d3c8e22687089e430d6c1e74f178bb2183277cc0570782027272cc3070b0a084a700c5810ccd374e1d48e009b770f447818092950f14c42b247518c421992307c5ad07560f5a2f2c44d1b7514ce08c84551dd6024226cc49b0799110e77c818087cb0d6403f8a8707ca) (ReplayFast.packedGroup 6 0x181c304805706ad3f260ee85af099606a47888019047e3f223b8c3fb0ee2399204cc20302520262813c453089a2c0a812ce651b9a39025aec49b09422d72811c31701593f2673c8fc9204307fc1018d9d203f0c640d782329f93027404f822d00a63f2280ec60706ad3aae0a88eaaa03711543835019889a32a280bc453089a303a80ac35b07a140262d7855ea0030d647fdc4ab1e7d3fce1ac8f889fd70f14095809e9cef2a2c0a142518bee09426cecd9d1ced3f9630480cb04e93c463038f109f4b0eec1c38df29f0719544b74f6f8f461d02180c3370602403278bc4b70c6a1582771c0351dc51f5e08387d69d5b0df47564e6f805e39ba046c033011917661b08f6e82b70e3c0ad427d84fa1762077c45301dd0e36008838c9c6300cc7184d31876634c21b1c3a906c5389e1d680869c1309f478b420b878e082a6f5c1051c4d347e68f83369ba70b4c7f54a0f807e3e0a1a0c3b106811c5e38b8a0e9b8714ac0e54d739ae60f426dec6930d4e01a26cac253003135ce18083369a430edc2548aa495a31a742914ac7835601e255cc7810aa529ee226848094a315bc0494a2b9ae616224f8c4a107a51c5e38b8a7a8e970c7c11e823b008a0d8401783d10d3e1d2a38bc71714a22b447e083ad13e2342c69f8087008a00a455c831f1455294656380310066294455c8ad987623c72563c717158e010c02289f1006e34fc0408ab902022b6432887291cca0d646904ac78e2e08f411d8ac713e200dc69f80811572040418f86930d762b6611e823707f602f2563c717158e28ac18f8d3f157128ae11e823b0d2e1b3c5154ac78e2e08f411d849515720c7c1b086930d2a1d047b984991c11125601f8494945708e4080810b14551c5e11e8239047608dc0e78a7b0e2e27c402281db03c6294456c802d0a461bc436f869702d60c7c19084b71572393c5634a9f86f6374a38bca7b039e08e411d82371e82077c0ed8ad9153e29442918dbd0de21bcc36f871702d600d455c8325020236526dec4b7097a2ae41d88dc29b2b18fc1624a2b9c4e28aa6c2c0471ed535de1af8f9a854f0c041e64121821a0a9c09080f69a77048c22d810d01f134c60f5808499870eac7fd4c71897a2a4a59cc04b1aed02b60568b3900f631c2660c743079932fe0f68d3e997301347bf844697f30d6c37a4ba181f20e7404d44658dbe1bc2056c465174201147f9810102162fe405280ad197e343c7f240ad815a32e4653c3b7095237aa056c46517423fcc0858bf9014a114c0808045015a329c1fd802f063e3e8c39187071a221a4c0e18e2688cb119466083b3015a329c1fd8cc300fe0d847d187270e8a403465f8f09002a40040424cc3877611946608c3b870637ca232c0ad194e30ec03f8361063e1194080810b17f2114c73283fb0e461ca439387071a6e1d1423a854107a132c61508742987712ac1d68d95015a329c18f83bb07720edc5d08cc3197e01147f9851f021614cc5fc4aa5875634c2388c0451c111bee0d182328db7103c1b88e548b23015c76144c5865636f2177c3b91b0907a60f4856683fb0d847b68fa2838f0df46da40ad9ca633042c8807f1a7e0c940e790150f1e12dc2628cb10642011c1af8aa5187600b40a881c70d4e1b6c033816b02162fe422980ad1b81071e7298cc10b2201fc69f81cf202a1e3c25b84c5196214945538599154a30ec0a8802d06be011c19086af1a721cbc3838693038e072c7cd844b0c3e039c0518187053a0bbc5fc80ff1b16044c38880910df607f2553cfa503012a9680a8db4898b40543c784d1098a34fc72981ec898b40543c7803f1f0617d425b8d3f039e164403f83b11ca633045538aa51a7630ec262900919860efc2d48e5509c60f9c29b85d11b8a18ac2c450098a4a05442cc854f0f0234e40e38e3d201140561b285910762017c1f24363876a0d8c1ed501386ee1e3a723c7571b2211c41c7854e9c470ef42078e471c461242808c0571f19403e2cc83d0a01b126c1e7473986f21ce2805c1ef1dc140260f78ef917411ce626887388b230ddc2c8500788320d3a68ac5ab1a2940161b383e4a00700fc1d7837909920cfa7bcc4711a6e3de2800c1e318e10cee264833a9ffb00547c64ffb8b620f6a771cee3066d3fce7f98ffd16713fce7f9807f1ff60d6401b8325194e0d6c6588fff80a235da7fecff300fe3fec1b08325194d3fee2328cb91fe70c947f98ca688cb31c47488cb5064a330461d8ca70a4a12f40e986f5063e1cac39187270f121c1c3a2855308ca0f3a7fcc35d1e6d3fde20784409fcb022c7f280909fe70e0c7f94ff5876e0f727f9c3ad1e0e32fc6918cc307f611347f98cc10b5a3b3a7f9c31f0a3e1c1c39187bb18e23c7461d4ff18a8639022c8c5911d9f12ac1ef4d658b660f7a65bc37b07b516462d98c708b170b3c65b439f8b220e7c2c545d98bb235947674ee7853e14ac7734e039e8a0eec7014fef8822123a7f6c47d0f3104c60658130833701940cd45d98bb2092a7f5c28b1fd317cc1284fe7860e199a7f2cba1023232fa7f1c2ff0b1d3f860188efe9fbf1d241e946a180ca1a827eec36d0f61359e14882528cb717e46b341bd837206f432d4fdb8016024a7ecc7270e6d3f5e3f080269fab047c0858e17010600741c9809a9fa70dac1ef4fd18d721da27e7c11f18653f0e01b8fb69f2b)) (q (ReplayFast.packedGroup 6 0xd745ab4b4f86b60d845a750a9897a410c2328168a14f11841d350458c72411278cc35d13d1080e7f58203094e04ac8498f0900aa0f145458d9d06323c62852c4bd20e51b260918d7485cb0b9436482e0a14718dc82250a189c63b0c1df8e551d2e146420684cf0c2614dc5158e9ea13f1494716509980f62c62848c45315ed42061c88d3708e941fe31b851f063e12742268e2d1e261e041989064a0f700741a84e579cae399220ace9f082a0d5a834c4a12135419628f85970a99417e302839ea0bb113423746c18d82403a1eac59d07a9416631c896ca0af1134599504989520f7a823c5b31d9f0e0c7674e9786e23a5a822c59720b1410625e8597208140de0f7822a9fab3a7c7c44fb7814e068a799c51f0b321542793c51f0b32153a791c4b706713b2e79383d09bf714948394d05897a154a2bcc5fd0bfe15e2619d04901392e861fd844d1e6526e682b806688231c9c71840cd88220332399c28b04e91966309844680d719641ac806b09061ccc0c79036930b12f4046c45301191ece01e8fb6831f015c1e083531df2063c7a347338cb20d64241806b0b2240da08fc11f1fa9196603586590e66047c5f147338cb201ac7ea8be28cb319642298525063e3f647324659991601ae18f806b06b20d841ad8733002a00dc08f8f0916422c9c57c8b250f66164477c84550cb11cce7ea8b3916422c9c02b83c10b223afc77c8353204e196659481ef09ae166428f8e2e8c3741447968e408aab36a42aa4483806e2ce2035c06b18650bce2cc8dfa80d70bcc241806b002a00f408f8f090c36126c32c85991d7a0f3232ccbe9185641a437a461b863e309c6498be50dea414c391406b89060bcc035831f210216742cc8c9a80d73f5424182f3063e186c2cc8ebd079a1264035905f17c901ae292802f078a04ac7848feb008601540f7820f060e0be4248849302920e5c22580cf084e02140e78d1f096e41ec354878d00d615ec0c990448c372fa4649845302563afc2538f091fd6321402a820f05420c1c39890650921120e17984828973044c3d24483992e0c7c29584831922417418f861b023e12e230dcfd509732f9c80d874109b1120e64b852b02563afc2538f091fd6320c00a80551faa083c5f3830708a6124439b84030e661482199cecb0f49047e00a8017023e042c5d042f3805e0f1c4dc8333002a00f4784809b013a044c0f78483097215ac17944b98dda309a241c02f20fe309c25e81d30a4a347a199c9b90906126c22683fb0665120e24190991faa2f94229831f05421d0c1e684a11929120e7ea8d0504160c7c09584a72126120c2ce8a810b3a2a2c0a28beb020204442298d351309120e09584a721260f1c1058d051faa120c7f581ef00ae007c017831f0a4a186c25c8a8b028a04440f68085072e123c20186590e621d0c29083cd0942321a32cc6ef0542410c2298bca8c370c7c509845305421d0c1e684a1150112e6253812b1a0a082c1e38a8b1b3a052469e909102fa411c0bb4483878e15ac0178f090136027408981ef213e41fc179c59d089a126c18f852506660a84791870707f20fdc3b1869d0e46120c19b85fd0972151c39d81c904760bcc30d8658a13f3f548128be4a133167464a49b9878e26e400a809b0226047c84c49b99faa2f9c4dc8c91213b126c84dce6520d31ca469b905188a60fec0828470937334141e38a75041629e46ce8a8b17ce04ac2538149062a32643268c6d1a9626e27e7c59920a10cce18f852505421c1c78987430e460f342a2833299830a846604c3398663f3c8478b290b32147c84d8029007a41a4585509b863e3f5457c905fa0a640d63918e649f9f423c5934c33878e30cc8478fcf002a026c089811f204a2be27e7c20b1a0a423c7ea8af908a627644ed8a8b063e14947e78b25093640d482f83cc9f9f04ac25381450202044469a8b1c98672c9c6198fcf022642668128be6a12f40643a04fb783ca3eda84acf6f09b1424e304860509214246682820b078e08fc1458d9c9953399465487229373128431d829f1371423e01b8389167142366fe80d700f1422e39a878ca1133af41e8507f889a0c7c83f43d589420f52843c63f020e11ca842c51f0f45420e29b8a2a8f670f043d945298a4e14a2840c44d20ff32c426c507d889a32c4806507b863e0a8283cc4531a6941de3018446a0eb0be41075073866e35042a9507186e22482837c2fd0ccd41b63098512a0d7166428f9069897a074c68f4f619ec21bd2833c49b206a0f32832c4030a41071608381c4a0c7102c2e850618c5e0ab282fc59d165541762cd8c98a0b7040c6e750598a3e154282bc0af0d251c7e38f87ae9a0334040b987770edd1bb637690428b27194c2c9505585b205f2829c4531ead414636083cca09f12f4771504d88aa3b9a6fdc4bd208103a66fd80e8a09708fc121817ca08b135c822504983de410a823c4b7039e347a822c5b50a2903160628274a08714940e98e5ea083147c68f503f88a6041c69a5029878240a26f6c3c5025e37b407f503d866211d281dc5250f4540e629281691dfb3bf42a9503796460d7463f46c19eae1d02272c4e50d811c363c485528d33362c38686989e8f1e947a38ef8a06b3d2c3a150338406027c17d822ea06308fc121817ea05f0e5c1d28564a05b0154708502b80ae1e940928e10a053) (ReplayFast.packedGroup 6 0xd5601f80ad19760fcc03f833f067a13b43268355094218dc20c89649fbf0fcc03f8cbb002a0cfc25b80ad20ca12843c48fdea00f2ccc635912f19420fcc03f913106b20d7c65583bf09c61c842d48015015a0cf480389638942258a898cb3318d644bc65083f30b5240144ad512f87e601fc1b08f1d1ec230d2896c3df0ab21e3a895ca2b041943862718e931e4716245158dca99870d7473645b18c6e02b21f9cc6b07e632841928e7f0202042c65d8bf308a602b432686370b62438423a45b18a4a114c3aa87ed0e0d0fce6618b9b1ee230d4018831f07f644ac65d85b103c63a44080810b17e63d040528b33008a054434b86930eb21c8c79183f2a2570fec7b88c350f761cac3c484bd0a4a074c891855299873dc461a83bb023e01ec5f98b33014a05448948ca107f639bc65587a5022640940468359097a330c65d5129877635761d48d5ca24f0de4177512586da0bba5f8c03b17e1448e31b863f015944860808f84a23f00cc0c54ddd802e377288ec93b127a151449c4f9f872e0e4c04b8f9f1e6d44565ef8c7702322e1a82ad05502f539ee2c28e7aa2270be4182814885cb097c18882ff05c943ee1d99116a1c30ddc8704d5d86ee35723dbc4b706811de60848ba08edb12c406d46ff821e1db2320c3771a290fae3db86408497092c37f819881e317fc2568778818f031c07883eaa05716740564e7d813a0c1404d43ef878240aa064c3ef019202a26edc3bb07b9366e36a86f71bb5110e2218d7687d32a2c09683e91ae9343602081a913cd292602b83c106a503ae36680ea945302940a886970d9e03ba009c151053e00c4052838d002637aa4f6cd0d1d5507760ee89ed1452286e5308a4904823a440f18111021624cc50d8a88949329245304a4d82223a52524ce911a86044451e81d1151107764f681dd1cf9289e03d89dc83bb44540ee84b70b5e447474881e321f604440198ebb06c2005419b87230e5a1c9c35786ad0e8a289c7848d9b1499289e513900d1491289e8068a972226289a88ec10b1d2144560f191148013116c1208245001143ee7488f410222042c87d51158b9217042d785611d22044432541dd847e00660ee81a90996006273ece7d222914661b88518a22b27641b08a811cca12847b6451989c61462798c1111f4d26e61338265041905660ac89b89c77090c12283291c7539f673e89ec92f70a7c4bd4e7d9a860ecc01b91151461293673e89f893db29344f6807b14e92b6e03d806a85c3090411f81df05c129365148ab3149a1c9c3a28adb1ee529365148f31156503de1208245021603da514ce5314ea394c88d8a29007e04748748a9b2226293288dc10b064944661d8911782161a6a88ac69b1a62042c88a4e7d93fe444c4fb43af875e39f288aca5b2226284a56dc4a115b539f62648e7c85c30c5c17041e183c23ce2004c12301fd001e00480069e1b0ebc7865113848208fc87c5111875e13242af510f91060acc44d4d8d806e090c11f81e51b19286e14f8a1aa21b3434821510b8da23902884c241047e25164a2894b05762552883c2bb0a4544164e8829f049226a2881c327007e369a880c1510062431287fc0371c9143a60ed803d21d143f63a08faa930314f42e685c1047e055c12481d7097a13544c04de58c7e3f1a4f3c243047e37924aec63f12b927864f389e106be2aa24f3c36113cd43ee120823f13a227544ee90f984920a7c4a150f7840e0f1c29885a50b1939261218245065239226f6c45b1bd9433e02590cea1eb344407750f380163d5a878c1d31b851b2e3658e40a1df074c2a750ed896e0f943c750eba0a61d02553c51f0b322a9a874c1a92175439e25b8b98a1cb078c871c1d11261368e0e88da2a1b7054486d50e187ea283a86fc3f506fa283a72dce5b0675437620286bd21450cee1d7837d0675436e052829f0d2e1bc46e150d98d3a43560e890d4a1af0a7c5fe50d5853e370a832c63720c9434e2f98256a1a31e0479350cf864e00ec6d347698daa1da23cac52b0f2a3aaa42bc84d02c2215a6e1c1511b8543361c9809ca1971154864c103218f0a7c7ddc1510a5607447dd8dcea18b09240b550a98d7a3c9a83dc1d302d141ae2268ec9814a3b9a74bc1df045939e601a81d321510bce01a82f29aff00d48354aa5806a3b24755471d820e3b9a323c28f00f109461288fe90ac10036006816a85c7191c17145c38b861c7229ac1a7033a09d21f9c5611cf218d4552849908ed062e73287291a6e19441fd9025014a41440898d7f017502e60c5818d04e901862b1853506e2103483d83f2800f059400380610171386e1308e1a8a5317841fb852887af0ed41eb4e1b84be085a10cce970432386a861c5e70c953c561b88f14894b0e0c1db84a50c1d3fde31d85e49e2b129c7fb43f39e2a0fca860c7270e8a0f3c805c4a10159366e7ac900b1b3534660228f5907a2024c0c98d189fdb16bc73c4f3d88aa046479e477d9e923cdc76d8d17030e05cc3be8feca16f0bf42c74201840242da85fc38507b542f630386030a3142ee11f824302ed42e61c28f06a16f081413a473380a60bec39950b59a2e15cc7a450b3834608b2399cf110e6542c62d983bb1aa942be1b683b507b541261c190488e671ccc0be50ad89320f7a399c23f0e650f5e1b683d6a157054429144e580aa13925a7cb4f19ce)))) (q (q (ReplayFast.packedGroup 6 0x12e44ae8c8706420d7c0238a7b192a113424d8a0f023e0fd45c98a8d079e1d0c3a087570e6a1abc2388093015607043494a7b991e12e44ae8c8717422cac0fe8c7d064e2a0454283b1141e1e3c08583ff07fa12dc24a8d25039e326c55384c91931257625c895d192a1b26253845b0d912576595895d172601146478ba1097207f463e8a81150a0ec4507878f07fe0ff453d87410d5e024c0fb8c9b195b11746e24a7b8762126c5408a851ca6117464c8dc51f56326a4aec11f097312e40fe832518f912e65f58c8f174225746438cad17263e2c7bb8c950806126c25c87699c821da453d4cad97422cac0228ff103fa31f45408a850226046464a84a71f1235d44918015195925766478ba116560d7c0fe8c7d141e04441ff80ad12ba134c76e495d815a3264326895c83771a5c0dd83909df7070c6f54edd985a095c760c249128d3a961d48e6986ee3c1a72dd03b0ea9393601f83f307620f0c5f84e4b896e348e8548faa974307f41be8c7c8f230e94736445f83a638f20fec03307f6117c64a81fd006e348c6478f8502022a6c0888beb015a02943c886cf1a221afc3aa80bd1742092464c8d4318591e460528e411b12044c3c88b929a47117c64a849b03fa39a4691835b1ea6321a691c1fd08be325422683fb00660c7c7328f291d4a1c8a0fec45f192a0fec5958d23191e126c0fe4d2388be325473483ad16560c7c7258e650e46348c80c8c9a9c970d746438bf58956089222fc45f191e0eb47838e5b2242392a22fcbf506c2117c5954bf59cca1c8c72684991d822fd45954ec19c9603740808105028a048c5f54e4d9eda3992725ce4d1d82323c22f8e4a9d830eb47834e4b806e129c06e8ddd1c962fac0918e169c9b0d6425380dd1c993a9622681010d360ecc70e8c989cd30d642268e650e460c7c7348109015a1c1c2928f31193139a6226835907f600cc794849b0706323a72dcb2b06b239943918bf597ea00cc18f8101020a04245f580ad0246116c08f80f90f662e4c0518c2d008a3a925face650e5a1ab4394865107f62fd406784a71c9b392c4af8bea9c9739943948d370ca21c8c68883fb0066114c05290251b9e11d405e81130576051408880ac88bf0d6c22f4df58b5a3b3a6decdcf1e5a41426a4c0491fc132e61cb8bf1864e3b7475643f387320fca22fced5190d00ee01d8df507fa12ac06e8d5d00f22fc42838cb888bb117c22e8e0e861f0c9408880ad058b00c4514414f84920294018875d0eaa1d6437087191a221a4c35f82c5058e39040a78e4b05e209fc18781151a9136de247849108b239ea6a9c1831aa536961468fe89acb05c47534cbb8642011c1af8dbc89cb0eb485f419f833e1392651c32120350fbe81483ee98db0c8473442e182220b824f3c3ad1a29010602089e6959b07745664c37806636da5fac02b1d812a7631483a686d30da403f838315392e7606e836f00f213e41ef4a9d98da0da454e807e966b12740564a9d8956359254dc10b1e89025605281050129023e01f811f064e0f0402b83ef06ca0d441a982610f1e0324258808e86d332ec651836922362fd21b4ca9d173a0da459a8a9b00c22e6e4c781190d621b347204a9d9976328c54d8061093611345cd811f17ea1e940898e410d9a0d943b1892086d32e6c65d836919452a6e61b8b9b1976328c54e8a9b076236861b284a7081e3e34491878f067a016c25883ff07d213bc2234cad872e116419e876d067d30de5cd8cbb1ffa328a5cdccbb194630dc1c08b9a986f2cd465d8ca300560df46da8c37195a011c1af8321064a042c5fa8151014a1a7c8058da09b07080c0304cbd863e425c8064cbba01632ea3bec6af0e5e1df265dccbb166a0d8475e8cbb1ee62cd20acc15900d132ee65e8061094e037465d895f17e932ee052803307922b6c5ce8da5195a012465d831f1b061c8c22981051cae344434981c31b9d369665e8ed500c132f665e87430e4a360e65d8e64997b403465dcc6d06c201ec59a4cab88fa0182650c58f0b1207bc26b8d8298d70c847ab406180c201ec6354c358b3602b2563c0dd07122b1a1c0c3811b692fce6a18ada973701ec65f4b33807e0eba54cc6d702352a5e1e88efb1d350fce29c8eac80c32ccc03083f3076232821f9c3b319760fcc03f902b07e601fc4b2c361211115867108053040e16a481990b286ab16648444061966631ac1aa8965152e2a640e78e5b194200bc1f9807f0b5e2fcc0308cbd1cd62a1c25b83370e461cb4357872f0d5a158465580471aee01a426b819321ee08b47268b9a8ac314c42d78e19077e138c10287510b11018654b8a99039e396c650802f0b5e2fcc6d28fdf0e861d1439286ab066a0cdc1fa84b71fda01847e48c3480c3073c25b856115322a5c0af816300d2011c655837100c217cc4a34fdf87e601fc20280ac9b4b073c5f98b9b008a3c7461a8e5d0d66369272ec02f0d561c9c72e8f5897e70fcc03f8a99152e0d8472d8ca092cb2ccc63583551d7600fc65083f300fe0d840f1893706e20f921aac3f300fe32ec81583548fcf0d84179435587e601fc65d8b33200e32f41aa900f0e8636448038cbd0a3e2ccc635912f19420fcc4b2854f096e40143c743559976147c1f9807f18d644bc650835906be32ac7ef83550fce00fc19f84b712ca153c3c0905322362fca4b2c1cf1a7d) (q (ReplayFast.packedGroup 6 0x2982712c38d20f1382e08883249be300f4825411784ce09a44fd89d9022e298488186db00b9045e0048a13139a08d41b081169bab0c9469f81c71b0535462d385a10b5216546a84d83822207b26a8cacd029e29bc31b84a107a61d0c6c88d509aa72524159894e8b8f12840a7448b89160c2406586650b8e105a390c721002a0d9c72a83990a720cf419f83e71c1d34961b0802f008a151c1e88dbb152e3f143a08183050a1abc6928d529abb0d7c0228bf9066e151c1e88d339b762a5c48e874103060a1435781971a4b0244372869585ea02fc35240e78dde0544150869501ce148a680c361152d176602285d899470cac1938400994318cc2624c9b8b5e135264cc2870c1931be01e808098cf00dc0404c5d80d631e2616c1190c352f76139902c8acf0e541d1856680ab015404d4ba198ba316c6208fb118a10a9617882a4903320640134929873624a25c9c07f165a0d7c64e4b858766157a58ec10900fd2a561c983970925054e0a9817a951b0da4815807e94bb18dc1b449758c7637c41b4497398f6166463a4921850e1d323d3c5731a01070e31f810907f625d20bac17500fe25cc632832502162f7405287a700c211340808d3f07620ddc6ae8ffb09560ed41dc8b85225a319c6378d8906d20c8428f8e7482eb25cc632832502162f740528175163a00ac3d38061089a040424d8c2d141e0fd42388a950eaa1d645c28d110ec2373c4908c670642011c65181c30d2d25ce4b98a5d00fd25ce3d3806102ea2c744b9835906ba319c25583b51fa637cc2d38ba092e71e9c03084ab015a12741c189568f4f25cc03f87a718ca29760ba8b1d02db0fec0b647a7894e297452d8a8d18ce3e341b280150f4e0e5c22c8eac951b0df47728d3f039e25cc03f8175163a297452d8e531c9a0da45538c6e92e70edc5468175172625cc6334c8f81ba3892643c0dd1db12a562298d8909362a525f5d05321a105d65f58c6506fe037403c878f1a7e05d459881ec97d72fac5c28e8900c2120c1c28c8700fd2fae18f803717d60eb47c28a9b02022f740528453217237d403083691b121b440ad839097d701fc5f58061190f126c01b8c87191e0da41b98c67192b113424d83fb1cca1c8c39487270f4634dc3a2846f0a821362647d0fb21362f721b9c0dd00a20dcc7a74c8786b20d6c7ff8c6697d701fc643835b17d5321e03f90c11cc931f605685e58c6e1792616c3b106ee40125f5ced518cd1e9e2078f890f4e35d25d0c0ad06d241fc6374b9386d63c1c25583b5081e0dac7c48a5d14b60e5c24787a7825a1e9a595c65501592a9635787070122112c7aa4a8d9aba31924b9ca8d1bea2a341d68369154a25cc0304aa5951a12ac58e8a8d075a2a941dc83dd0b4e2a32552c35d206a42146374a8d951a2c722b6c56d1f352a3603f900b150b0d7475e8f2095073af480649df809232823d3ce8f1f211e5639187270d5e1cbc3a28edb1e6e11f41e7466182e23692314c6290cc11c2618f90188b9716740a7400d801a02f22e2c23b047a1a7a151c3c71a6506b61e582a306d23aec01f8b2d063e00547108b370a5606b4784905687b71dd403042a38a4a0a8c1d68f71077644a45868b2d03a612f42e28b2f00ae3be471081ef166e3aac5528d3906b21e0472283da854714942e58b2f064217140d68b2d15b22c3438482a303de3fac82b47098de234e439387810e11172e03f852500ae3be40f78795165a0c7c0d685cb06b23e2482b45cb8dda172c586479580ae388459b85991df207bc69f8ad9039e2c343ca84d706ce29222e2c5250b8a1cac3c486e10d3a1e9c1d68f7107762c3401881d3097a410c83d854f03de064c2ca809f046204e41ee47a78a4a0c8403f835b035a172c58681d3006a12f48158d1e8b9732d4229810b15f517161e585c500fd0f2e1d690b0835b1c1c39187810e6a1d0c4ee807f07962cbc2e583690e122c3478e8ad903b60e4c59681ad06b61d8e26c8d828e132cbc2e5836900fe074c5fc8b2d07620f943c784b72056153a2e5c07f1d7600fc59685c586b639921e5c7090d3a1c1c39187350ec6015c1e08ef91c4207bc59b82a3165a39941ac8f8b06a6018426b8921079638ba151cd3f15b2073c72f8b0c835b277c4ee85990ac22cda0d0c105223d05b61b090c11f45059e06e82a3035a06840b3812d024e3f9483b87a682cf0a8c06e90930292382c1898073019a1e9a001c16d0006059a259c0352149055601281550b96171425990a695030eec6ea83e094ff34dc3794a7b868a2d324aec26b04be06d2269cd9b0f15045e02283d1022e36ea25ccedb1e063c82187c5a71d9d0896080849483fb3d5c87e41c18706168a0a7c14f03fa31f41929119020204445f580ad08a6070464a8ba1141e0fd411284750c7e037476a8c991e9e321c269804306420c3c616422583fa31f40a7911917d602941928111044a02b20e0c14f03fa31f41bf814f0382323c24d81fd18fa44645f580a508a60c9408880ad0202283c1fa8471044b43d43aa41c1829e07f463e803b86f600ec54f414f83fa31f40e083a90956053c1128c86829f2cac0fe8c7d03820ea45d084ab1e7e2e4c022832103fa31f41d48f3f17262a0c53f803f141e02147a28a9b07ea44b40e7810102222fac64c80ad08a61ce431f8c2d029e11d20e0cba1165600ac0fe8c7d191e) (ReplayFast.packedGroup 6 0x7741c98a710a4a0bcc537832103ba14f471789fb0a66445c50942ef85e629bc0ee853d1c5e26e2171c2ef21fe29a41718a7d05de0cec358838714c2433c1eb438785c629f41f0853d06761ac453482670b9a13ac17781570b820cbc25e84d507ae05bc73a838707be259c2888959068a108c4b043e186761ac41718a6905de077453a8a6f1f4a29f41ebcecd13f50cee1eb89fb14d21c9417790cf14c20f8453783bb06750f865fc81dc87af1bbc1718a7d1f2a0f8219dc2ef02de1392171c2ef07c2055c0b782e3067629bc0ee83250a7a360a19dc3b1077232da171c2ef02de29841718a6f07721392171c03505de43fc53483e1039e07741ad8525097a0b8c83942ef87c2073c4ec802d05de29bc0ee853d1baa298425e83610dea1c9c3a285251ee60f448398685029d0bbe133815704ba06d44ec83e102de17341c1853b07561454264857b0676146c21683d705de13aa28ac3ab02de298485785c904ca12942d1866914fa29c40b785cd04ce29a4275835d0a2a15740a78655138a270c34284ab137d14ee1d6816f0a760ee46aa453b875a0e0c0ab816f1a4e099c12e81b502de17342e082690a7613ac02e85152206135229dc16f215d0f8629d853d03ba29bc0a883ab07c207440ba8fc12006276453083fb0c92284c0878fa68c9305bc0528e6f215e29a22bdc379099214521f0c53b0a7a077453781c11a1600541338265041e0f8449f892e8a7734fc53a81570b9a170426a8a61097a074c49c42f382de3b3a171c637029d09f609c809a82df09f41718a7502de073c1798a3103aa05d401e87390a0642ea179c27d05c629d40e9816e85c709f429e85ad1d1d09f62d985af05e616a456690e902de073c29d82e31a7e09f41b0857b03ae294c7d88a568af72a847d880ac8a772b34874816f03a62912179cacd21d205bc17981d700f62752171c31705c50bce1708a2684fb28f40eb8e4482df05bc2d9816f04fa16bc566427d82de15ec29d87bd05e609f4324807b22060b8408f894900860c841af81ad13aa274401890da8c9305bc2bd85b30f7a2914179853b0c92253e170807e8c9301ec4f4802d2206047c0218a23071a436a13ec2f30f7a05bc29d857b0b6601ec13e864913d22afc5228047064200b4170811f00fe436c51142e38b921704120823f05c51926324894884fb0bcc0b7857b04ca17246a88663048208fc1b38ef914920884111821d09ea13b44bb898912fe26444cd8999132e0584159867704f9252601f910305c2047c71d8043151e2884521838d1fc1192603d832121ba27d452b8047005a0b8408f80ad21b628b2179c7bd02de16cc03d853b0c9225241798aad157a278486e42f380f60bcc1ad8f1885e701ec17989e915aa29147b4904085e70bcc86e8a5692932afc5548a4313c20bca324c7bd02de15ec2d9853d00f617242e08241047e3be40f78223043a0b8c29e85c90b82090411f864912fa01fc4ee8a3715120d8437647bda1d205ba19fc377067d15ee0b785b302de43a42bd8a450af628243de853b2206010c69447bd8af614ec0b785950b5e16cc8748a09155a2b34522851f0f7915ee29d816f0b2a17342e0857b129243a464d90e905c2077429e85c90b8208fc324894f1c8a2af451e86391f8d253e0ee851f129e12f451b89d514ae41141b087890e9210124a7c03303ba14f42e085c90c9208fc68f836113aa27744fa8639049226ca4a4c57b0a7605bc4a48d0d14ae07744a784b70942348a4a7c26704d2440c727805c929315ec0ee853b02de252417083250216393c25b8f270f02253c4ff87d713ed253e29d81dd06ce1e3c25b8f270f0234e471e494984ce09a449ec05d220515ee03d816e8a7735440b7853b15a60b8455081dd0a7a17242e08241047e2b7c3248639127a25244a782270566442229dc5b302dd11de1078fea82df3d4c2d68d511ea605bc2bd859514ea14ec6388d511ea605bc53a83ad14fa0eec192810106f2053c50783d907ea126431b90a31b5211da29dca75075a0eec2e685c904ce099401e892d041e14ec7a38f4514b6027c5408a690202112c07a83211a6a284a2bdc52b14f905be7a9816f12f215ec25b8a751be228c425e901314c115ee4fd857b13b201146a88a7d12f229d428f8595127e024c77a86b08af7354449f8d5114fa25e453a851f13f605bc7a985951c2a29a41b784d709da15ec7aa8a9f0f1a28c453084bd1dc9385653a851f1c2a298479287810a9e12dc25e8f5514613c961908241048a1abc7ab80970896044c07f8453142538560248a75153e12dc70a8ee58a3e3bd24bcc5ad1ea525a61d6892c883f107c19e493f94fa07dc4fd416f9aa205bc53e4739807a0794818416f9aa23d4c27c85030a1a16b449f823f02de0ed41a98f2503ca3b9453a416f9aa23d4c27c85030a1a16b449f81ab0e72099c132821504ce09a402e824513f6298453489d906ba07dc433816f12f124fe133825d036a2a7c13285c90cc6085453e8a3114c229d425e8967127e15dc4b44f6d8ab619ac4594c71946231c45304f558072412a7a9cd5114de077429e85b4838710040e14f3f83ba01046f88a61096e0d848394ee5829e17242e0826504ba090411f831b0c92296c31c8d5322113b763f88ed98cee1faa747c1dd14dd39d603d8e2e9c8b0b845444d4986423522717cadb219e))) (q (q (ReplayFast.packedGroup 6 0x1cbc73287270f2a1d1403090150b2a42d42448c3881af035c03d8b0c81af0eb401580d706d239fc0f18c2f010e0fec08085611a42018206bc3ad01ae01841db8d5e81af0ddc61783fb00560eb406b83350e460c7c84f4561889a035c59a8f2881af0d7406b8c3086ef0eb469f83251cd20ddc0e7810100c21e3c4f384b7187202b42cb85608af7116c07c41bf95b2394c1b481bf00fe0ec47348061064a04040568e5b0bc9158631b85550bc906fe1b4857b064234fc19281cf0202042c2928bcd08a60a8439f86b10daa366c7208113037e2ddc03d8def0ac230e20dfc6d5014a03dc6c48061037e2c341bf8166837f0124190802b1a2e06fc34f457b86d20f241d885a30af601ec1f285c881cb00c407245c986d20c940858049064216c42e4835f1f7d17267f08afa82cf129c0b345a387920ec407b807b07ca0c94507810107ea168a2e0c49b089a3de22d1c20300c2126c2268e5b08e115ee190832502162d947f08043008e2b9c1bf8f508ac316641e483b101ee0c841928d3f07ca073c3c784b71e4e1e243a4810b0ac206b41af87628ac32fac5b2453b83ee074c75b448987861c8c3c884b2870f07dc049838713d90fb61f6848908c114561498189036913a6687898e89cb263c08c8455014a03ae07586b089670d6c39187271f421d1424c8f2087c337ac6e68e3087af1ed43aa438786c2011472e86b3012509ee017827b1eb10dee02d84e906a50dd66e883cc86c714940ea8de0867f0f1c2b0423187520cfa0cfc207033e0f1c2d481a91c42027c1188015003e1cca19dc09d00a608b48198534818b0c1406242f3852217b46ca8ea685df0b746b142a98bda359a079c0f305510b8e2f6829104a90b8631486a30ac9091631f8f32846b166c4f841a587ea1eda06bc5b3215d01ce039804f009a4232039c07300ea069406b421980120b8407b8019046a17242e08a890c9e006407b8235156618fc00c80f7047e08647e38a3c846b006407b8a1a808314ac39f4019808207741798acd001208fc00c8a450766078c043810b1446253c120823f03a209244bd404185e601020e1c51f0e7d010602081c300fe0b8400441c3808214f407b85cd0b9217042e78241047e0ac410c84d5148a12f412489a9053e070c5114219a1d200220d8c1d504890106020800901ee0b8487481b10a4a08644ea8361046a2844121c31f1cad08d651b853d0b9217042e781c38216193c0e14219801243a417082350a4a06c4019816f097a054410c89dd06c2347c376904f0b3a07bc0c990230461086625e800921d20b8411a80f70b9a170429e84d5036205bc122835906c227844f9824313021ec410c810b002a0e64041424582a212f429286f5096634bc39582bb15a1090e120823f2209010629e81b101ee00240b785cd0b8208fc28f8599008243a408f82e109aa08d412187e7097a277412489b084870c7c4ea8a1106c2395a11ac1d303aa28da020c56b001206c41338265042e43a402089cf13f2074c3f340418b3205bc0204229849226d210ac35b192906c603d800882ef12a47fa40f780720022020c1f7128100e601c83b12206010407b84ab02de099c13483df07ba0dec1dd805c822f12ac1bb83de81ef0ec401f85c90b82090411f8e7f05c243a40418acd00fe193c522810b0c7e0924511829f135501060b785c90b8208fc73f82e121d20d8c566864f00fe37945224039807234fc01f83b122060b848748083039e010c080810b01ee43fc72784b706ce283c1fa85c90b82077429e864f008228dc50a85b10fda3f82020c1dd0c7e14942a987850f0e1b7c69b84750716114c0208a11005a054486240f783ba2a3c7128a2081cf00547614039807e00e2072c0a503a605446e080e70d2e1ac4378809101ca148a01ccd0d00720c9c6d380430762047c1708083020205dc2e485c103ba14f4327816f047e03dc08b8a15049218fc4da417783ba1674516811781ee0c847f081dc81ef0c840ee8a3720f22842020c9d11fc2275201cc34304ce09a4881805d0362323a004c2e314620bcc53781dd01ee29a4190800913f6047c50987b308a6041469a8a5a80130b8c518803d01ee099c1348039011601741798a6f13b229a41af8047001207741718a31139a05bc11a8243048a3f3408b8a61005e01042cc852514fa330c35387231eb20cdc6ae81930a8a3cfa08bc0f704ce09a401c808b127903de01c89d905e629bc1718a3101ee0d641b08db514c103de19482f314de07741718a31007a369c71d80430b9601061798a6f13f600e44ec81dd1b760f4449f8741022e1abc538898f0122284c08980f68073002410a803906ea08a201cca6905c628c401c82f314de0774121823f03563d540208177096e29840e7835b00661ecc52d863f1bf508561798a6f03ba14f471789fb05c628c426b821514d206ac7aa8041096e29841ad8f490e621c940198336842b138c1718a31007217341338e4909d5002600482f314de07740b7826704ca0bbc53483c1077e29f410a8599127e2502177c9d905e629bc0ee853d02de0d7c177806b078e298453e859906fa256a177c34307360b8c518826704d2017401e8da680130bcc53781dd0a7a0b8c518816f048238bc177833b00120f0c49f8a1314fa16644d2829f1b1a05d219dc2e3146200e47248a690736369c02182f314de) (ReplayFast.packedGroup 6 0xc9c5ef829f113a1a3444d4171864e05c4632843311160afc43b4171864e213c2198c648277038c0b884cb05360e8c1ca813b1a12090414d802500361dcc313826f098a358c2f3817f0ab621620b8c0e30fce0a6c0b884cb07460e5414985630cc214523e6cb8718f62f7c0fb829f10c5145619387d50fa61f44165c2b318c90a4e0d58327065216b42ad850d0faa1f343e987d9036f0ad45c9417189960e8c1ca813b8abe142c4be40e38fce0a6c1d183a1072a0c9c19583290f920a4c0db89c501c60c6c137826505fa0bdc3198d7b0abe16b4286850b12f604ec0d5817117261fbc3e982bb0fa104ee1ca802112ba1a6c09d8f4e81c71f240db89c50fce0c9c0f38c211352008c3e481b7138a0b2c1d082d501fa079c0e787e7064e0ca45308c7317be054428a89cd18f6038c4cc8b8681c714ac02481f701aa218c071880e8a2b0a4c17c8189041a14547438dc8939b0e8c1ca839b0b421634279855e93531f9c4d449c587460e542b285030acd06de3e482930fce06dc4dc831a938705bc4dfca650ac126e619389b113530c9c53244eb87460e5428585070ac506de3f3832d064e0e6c194826b05f20bf417b81b71dda13ac3f485c518f521663f487eb0ce61fc2425c24910fd06de19385a10ab613e40db885910be26a442541b78f9e06dc3e949b583ba2ab24d8ca610ac126ae2538750935315dc63d49a58d061a24475499b900e1a0c3fd499980420e6c04e4997860e37224c8c8470ce221224c4c3270582308447d8161108d2606302897f8c4213124bec7ef0fd61a0c3ea497b9186231433588c68d671acc432497992f2211a21ec43d00e125de4bb890292f320d4341884492ef240434188ac92cf228c46186831189258614d8d631d4e18843724959872a006c042492f87460e541958563125e18846bd494f8c1624244838683115d25264a488eb11de19fc474494992922424345890c92931a1434089069283231c462866d118124f6372890b0cee241a49cc87f0cfa2222497c85f10b619cc42e46e58dca19ec346890e909b213433d868712212136485867112111b9645a867311611a5603288088c17182c459867f1161182e3468687121917de3f5867f0fdd174e357872f216917163f285710fe116ee2fc8256886710cc42882b910f110ce15a82b3109909ce303826f04e618146d5441b872a006c04282d501050f8634a86e5032d0a6e19483270536332c20d8b45008e053c1ca831d0036020c78e8ebb02160f84623441b80f6053a1f0ccdd1fc2301214dc3fb07c224f41ca801b0106042c14d814f023a02b449c8327063a0cac2dd892f005e01147d187d90fb61c8c396841b086210cc20086af0d5a17143ee87eb0f7e174c04980911eb21804143860b03061a543d445bb804224fa14dc14f072a006c010839b013a0a6c10e808485372504010839b013a07bc0a7809b024a0f8449e8219053616ec2fb8add0dda29622fbc021073602740ff832d065238842758e7d1c22068c83645bb80420e6c04e81ff065a0ca471084eb004a006c0d48f1102fa144c1488e108537250410c814f072a0cb4193829b1e3a135214dc021073602740ff809b024a39f42dd85f70bd238440d1831915160a6a4a0c14f0fcf006c75d43e1829e1f9c1ca801b0106047478e8ebb021602b462b8cf71bb2305425e83e0927f03741c48f4e927b1f9c1938329127a2d3c665835f168924f600d80211cc124e61f48b72925f0fa4584487382223d121f4c10307d11f9e823814e87d300cc1f447bd83a640e23dbc1ef221a024a3dac59d0b36325a086c10d0f4f048c373479186c20c023b1c44d07f63e6471847399e5e38c22aaca0f0f1e0fd425b855508e91cce1b38e5485330c7c39f40c585320312389c6211bed0b4e169828b04463a2a0f2c1e509291ace439868310e11a9e2eb860c8d4b02fc17686a48893061c3d342db85b61982220c60104b61d4c20443e781c606fa1efcea901410e1605b80b30ff1092e2f1816104950b4614582d106350dbe175818304fe3a8a0b4c5310b421622065c449088218448314079806a05a201dc38501ba12ac359807907be05bc01d8d3d01961a9c7028f4e819712ac1c28b9c807712ac1c283df01ba01e46c784ab070a0374359807907be05bc01d85bf019637f4065812d082e13e41b7403b89560e141ef80dd00f200ec285844907ce1002353c4ab0d4e0f7c136814905fa363c38983e70a161122389c4171efe124a359c60920ed1a9e1ce839707b119a6229810703ae155423940c583120312327c69d215519262cd814e8c8b168454346438c12181c1a746298b3a30122e7c5a5150d1736145829302f9172629290ee8b4715840f585668ac3190c32284c48963113431b8e98800734b400144478be6094a1f4c0a508a60fec73287230e5234443288d371e690ede08781df092905ce0c3857702e506fe1788d8b02361b64389416d8e4e1d1439686ad0e461abc68c40d787f60c7c23887550eb21c1c393851d1ce238c2047c0d700fe01ec586808f02da30ba047c1bf186201ec5868a39146e0c941b2808f0202042c3c78a0f16ee2f342fa80a509d20184253840f12463e3427784b100b60dde1f48446837f01ec58680d700fe0d0c1af81bf185e0ddc5bb80d700fe28dc101811f00c242745e6437781ae01fc1af90350d5e)) (q (ReplayFast.packedGroup 6 0xb4444d8883057607ac63242b58bee0a6a0d5c8a3056a14144a7413781c6064c3f3829b061604dc0d58241056a0b2c4a786870a0a2312120c32707360d641208df318e90906193832918e60d7c12042cb856a253c28288c0856b140427f8966835704dc1d1839503d206aa120c17f163d06ae19387e7053604dc2b383a3072a157c2ca85a104b2319407181930742008c4c481ab056a3a9c165890d11de09044c38d09113e03fc14f8bde85970a6c34182b70cc2342444e42b58536221c33882b71112342443b41ab8d1206ac753888684b30c9c5328a610b45079e34a88c4836f06dc488867d11dd06de344867111e506ae344868f121905c64d2890d0d1e23ba09bc7e705360c9c09b8171047e17cc0d58a65098a188431381b718ca0ad444e8677114106de18586e5036e21742ad8906836f19dc120885e835708fc19389be82e31f9c4dc87e7064e05c4632417f803600846ac417181c6064c0b881370fce0a6c1938c210492221434786770d1a21fc4448d7d110504de3018137047e158415441378bce180c07181930fce14f414d832702e204dc21b8383136a15842628c650c4224e41248c20826f038c0c981710fce180c2b983270036008409b843b00ee05fc4d88c6482ff0c9c1cd8df318ea2c7c610835f049221ea0b8c0250036132c0be41378bce180c3f3853d05360c9c1cd860f136a158426284330c4224e409b82cb112904de193867d05962282071c7e70a7a0a6c193839b026e05c412c80e30c06179c0f381ab085a1074218860f136a158426284330c4224e40db817f107906de19384fb036e31920d5c1e70ae606ac41c850b0a1e13ec46888b7119e1a441a288cb084623220f3c5e70c0608fc2b084c51d4e188426581e705e621242ad867b1085079e6b284ea8357180c30985e7064e0e6c0d5850b0a1e13ec275858b03ce2984262862102d23194193839b1be631d463d859b221d079e0c4853d064e15840f38265136a06d47d2820c836f0acc2b9888d11320d1444841ab906605fc41e843b016a1fd20bfc6910cfa210c72c884881c709640b881370a7a0a6c1d18395065a0ca40bf80e31cb2161c18385630a2614443a882db08f206ac141868f0d1a23a4689848510522374061874d085623420d5c47911f2241c48088850d2212b42f188eb097e344c242876f1056237c6a7842b0f32234a071c17f04b205c409b80e30fce14f414d832d064e0ca437284a502de16842d6855b1a061454422885d1202243c286867d118623ac2b885610ae60d1446f84250832201c46980b5110a358c6d28627035606dc44e4571864e0ca43048aab068a237a28ac2830cee23f448285d5095a3dd425f44a587460e542b18241120d05fe12c817101c60a6c2ab893d02e204dc29e83270656181418386210ea205fc6bd425982e204dc07187e705360e8c1ca8327065620d425284eb04b2181472c86210ac629846bd4259916214f437288b5115e19d42ab850d09f222a445588a3115a175425684bf0ede1d9c3bb87ab0baa183412c828909ba1fec1a28425114d1296071883502e20a6c193839b0652156c45784a50dca22d428784fb0cf2228c0b488ad115215c42118cc9068a229a252c0e302e220d416d88790aba22ac2f181370a7a0cb419383290c0a161c1838621115a1d4425684bf0ece1eac70488b10bce13140bfc4a5136905c609b80e30a7a0a6c28a89c502e2253c2d085030a1a13e44b389770aee22c414988ab116605fc7f385db095a1a044108479097e22a43b784851a9e229c1a280c3081115de14d80e30a2a05c430589c50aee0904330c90f0ce224322bbc7e7026e145414d80e302e2253c2d089968ae70c9c1948c728a2b04dc071853d05360cb41948835108e25e44c886870d12161c421883d1082168428484ff130e3f9c41b883f103e11e424285db095a20ec25f834501861dbc6a78408826f038c3f3829b064e00841cd8137106a20c42b9884713221a1c3448843107a16844c385148ae70a6c3f380e3026e20d42b98603064e179c2bb88430cf62124530897e8aef0a6c3f380e3026e20d42b98603064e05bc2ad85570ac220bc1798c65057e20ca2b9c831106a0c9c010839b12f2211434786770d1a20f442488431a26168428ac0a1027510ce31390c2852722c437288b51eda22ba120c6830cee24442ad890a826f038c14d81370482219414981710d650a4e14d829310ea18141d1839b0ac209940b7821310de163434684fb10e10a4e33d867710de142c4384241826e038c3f3829b064e090421982930c0626c2219c7e7064e18144d84293864e1b9414988af116a05bc2d084f90ac222b42bb8aba85270c9c37282930cee270c4834293864e270c485424181c61f9c14d832700420e6c4e68171027602840bf8241121a1a3c33b88ef130e2442120c29b134a1a0c3388987121d05fe14d88b3116219ac34088b5130e22a209bc0e30fce0a6c1938137139a05c43598999027505c61d183950a16141c2af413b98f607dc5c341378fce04ec1ca81370ee6353488b895c826f04ec14d87e701c60e5400d8171010a36943f3829b064e156c0bf87d5184204dc348910e826f0e5400d8083026e212a0bfc32718c905c66d2832702e2156c632839b00460e8407f83a3064e1f540bf8bdf09f60a7c2c6889910c6226c2b98c7a82ff) (ReplayFast.packedGroup 6 0x30430083e304720ba40bc417183360a6c343806302e20ad20cdc29b0d0e0c2c196832b0a0e17a4277843b09fe21344688843100a23fc21186c704fe17fc0c288dd11360f8c060823905d2096c3a98407068a0b2a09ec42b05361a1c031813d033610b40ec8241109a10dc27f82d084830a6c343806307460e6c2118241130e0a5430a843b086e0b3427784ff0b190b362b582cd118220dc45b88bd117222342c085dd07c608e407888be859b05c42c082d9066221b441f88f51006236c166889685b321a441c88cf0ffe232444782cd8bfe019406082cc83b310dc28581d911810b4646388fd0662235a0cdc29b0d120ca40db824d10d6122c46c850b0536093441e827f030613d427f850911ce239445d8293068a10d426e88010efe1bac0cd413d88560a6c344813d049a21ac412850b107a0a6c12681b7065a0cac27a850911ce22ec2ff8293086a17ac40086c7017e019444a82cd84720dba09ec13d08560a6c343832d065621344378829085a108c17588d111ba180416688f70a0e17a4421843b0d8e09fc0c18805113608e415b86a506190b3614d868700c60cc415ac437118104f6058842b00c6009400d8021004610dc09e881309fe2064198842d102907a64138331104504f63e787c7085610dc09e87d90f7e02fc28581e90f910a561848d068527018c14d824d119613fc19888e483b3018c283850b02e323dc19888d0816302c40ec842a81630a6c34480b105160a4c21d887f016e232a058c683061605c444280b1016e266c21788d285270e1443e80b10ffd09f60db88b5116619bc454424d849a242434888ee849b1a1c34488e883d3060c35041d982020e541718925055106ae2f9898082c711b43ed415f8cc21a0c33b891081431814310816f0989018e03181010525018e3e1816303d2018c14a88b280c70c9c14d80a100c610c41ec897503d2106416888ab03b220d40b0815f0355076628584fb0a1e22bc45688a30d0a0b6a0d5c85105b221e2031c29b01420c9c31a81e9084a0a6c050832700c625d4057c025003613fc285905480c70a6c05083d9064e25d431a81e9063a0cac01088af0d0a22a421188a703560b6412682cd08762144200888b086e1fec6598549114a228c5a0834700c6119c05781bc835707a414d8025003607640d588a30a1e05f20ecc02500360bcc1a2817d09f622b20b1c7c301420a6c19382b512ea058c16c842b04fa07646ad442b85361a0c3f5427d864e0a6c050843107b21a2434382d104fa23a447b8883084623740b0842b108510c631b8c42885710dc27d88c1068a23fa1ecc327065218dc663416385361a1c05083d9083210ac28582d110b623dc171854b02c6220a215c0a105a20c9c13e884310b623dc2a5815f188509f6050829b064e09f220cc29b0c6a07a4050832708490f66193829b014225d434486870c6a07a4012801b07b241541658419084b09f44a74419804a006c1938021065215a4277884311d223fc21d8423100a32cc46e80651aad0f66193829b014206a46ad42b5856a1fba17cc1d318410b46196832705a10b5e21d80b510110b462f484d4856b0a543e14163864e01b4621816310b50a5605081110c9909f631b806c83d309f40f44293872a006c04141e9852a0a4c20d81e901420a6c193864d12ea2424477867912210a560f4841b01420a6c32689488527106c050871305360c9c4ba87ee851717ac651425987460e6c17c90b683d302841ca801b073607a414b850909ea2564113841b0106365c745813f12520f642da41e992b2028412c864d04b2089c050829b064e009400d832b04fa07a417e87b906360b4414a81ed02fa14042678dd684fb0e5400d813f01050966050832700da0a6c16b86370fdd0906243870283d307a412088f30cd623ba120c6750d0224420f4c90d121e19bc475417f80420e6c13e41378be2100207fc32d0652160c68140e3a1ae01fa050c1370fce0a6c19382410142038c45982590c763192071c7e70482096419387e7074609041ca80a10abe16841d0802318ca038c17c82fb05ee266407f40e3848202842b387e7064e0e8c1ca855f02fe038c2d082d1063609841078999027621b40b0886082ff0c9c3f383a304820e5405081e91841028612083270fce2994530813701c6064c14d80250036158405088ab02fe156c457828b184205f46b1862105520a4a145c15702c2258443c417f9156064c1938025003605ec428815f1841028612080e303261f9c1938025003602842ad817b1842374c42b815d02be2202050c3270fce2984532856118ca0e541d18241026e038c0c98563039e05fc18d82fd05ee02820bfc3270c6a0ca4639802500360a5c2e685130a36308426b817f07062c7c63a8d77021209243988715058d02861938c6507460e84010839b00460c6c74582fb0b1e028407fc0ff0f99090619387e714ca298407181930536132c610828b0ac2155c2ae8c6503a224bc282824110a50a2e15a828a85e722cc14d894f115e13bc34288ad05b722a41a28423114d0ad63f380e303260902145c3270fce132c61084c7026e038c14d81ab05b60ad42ac885302ba21ec1458254856b0a6c09b87e703560b6c1d183950aca23044a082b503d6365a16dc3270fce0cac263829b07460e5419685050a02159415a8907121219ac48582fd0d8e))))) (q (q (q (ReplayFast.packedGroup 6 0xcac19486211af102860a0829b1db2008403b85ef0141009600d83f5004201d411184448037050403a84370872006c1408283100d006e03b801b004a17bc3f140258282008414d80250cee140447c4025804205bc03b89810a0223f200dc5e10282008403b801b016e02d43f98807032218343fb87ab0dfa09da00dc4b7004201dc012801b02c2221440385f30166206c0c882dd088e095c146817a82c3050414d867702e20a6c0a0867702c105c6010816f00ee1fe40d5880a82c301dc05987f10f861f4431082ee80430a6c03a802100ee1f543f481610d1a1fac2f3898104ca26aa0b0c29b00421f543f4867b0fe101d603a829a826f0a7c5f14075804204dc3ea80750fc104de03b85e7026e1f820a0c0210fa904de01087d500ee1a4433e87e9014302843f840758d1e1faa010c0210fb601dc193832b026d008e1ae8b50804305fc03b832d004a006c195802100460a6c03a86050c4205840b88fd702e61fa40a0868b0ba2179c3f541738ad601dc3108605065a0cac0b785810ba21f942f785e70be61f8c3f587d10f3a1c7c704417180ee01d468987c71a8e1f7406182fd0ea211e4310860502fe0cb419581410ba2179c49087ea82830064031407580c60a6c0bf819307ea0e8c1cd83290fe2087c3f081410fd219cc3f5843b00ea10dc21187bf015e1f643ee806509de16243f285c514f505061fa821f0fc205fc03b832d064e088c3f5828702e617bc2ab84d50a0213b40ab87d90fca05c40c287af0dd20664032814082e70fd410f87e100c61f8c05782270f9e062c0b984f70fc9062e1fa82230fd61ddc3d4818b028305043df422780ee0b4c0a087d1016a1efa111c06309fe10dc057421f80c60a6c33a86790fd61fa427f8509015d05fe1fa80770f9205fc0b087f1043e1fa414d80630ce61fac2878507015d087e28180630a1a02ba0bfc7c9044e13e4285829b0fd6088c3f889290cea087c0bf87e0844f1f241fa83a30736089c2c484f309fa02bc031422784b201dc1d1802107361d440318f09043e163427984fd015d088e20d87b884270d74109421b80d62e42109c35b164507a6610909b1795079e035897318f107660fb8b8a838b0fa45f141b798ea12f464541ad897a320a03ac01b004210f403a40b184d202c20cdc02f1ef901061908040832f01ec0d6419185be35b20c5c2890d4d05f62688f8682e3175c64c4163877e0dea0b0c2fd0425001e082818a80030004003415f83a2436a09ed0bd214104e668881c481ff074c61b40b184c6105203bc0770fdd02be3f187d906621f6a03bc0af0faa03fc03b813f085a058c3e1407781fe01dc1d0832b07360ca409c826d04ca0bf417d82f701620c4447988a1105a124c2f684171112238c15d8caa827304e407f82970636256416a80ff051604f42358469102904e614d8077027205c40318019062e0c4c07f82970c060584331866702fa068c2e1815f07460e5401280210aca157c10d84ef032105f61d0839b02f3049c7f74161827203fc1d183950736058410d858d09de157c18b815e82c304e418b816082e3242c34288f282c30e8c1ca856502bf0a6c31d8a5c8273089c4ac40ff815e1f5414d87eb0d0201dc012801b0042008c7eb829b0d02057c08083a1004604e40a080f90f8e1fc43df816101fe1f4a0b0c0bf05fa0a6c33f87e90472186415e82f1054a0f9c38784790bf641bc70085850fca061c3e7415f827a04fc3e1413d804a006c01080231fad03fe17e8d6e80ef0a6c03b87ef0cd61faa058c3a3074209bc17b8ca080ef194c14d80b100ee03fc216815f027a058416b8886827b08fc09e4161853619b403b80ff085a057c441843b016a20120afc8d50cda234207fc0ff0cda19bc47440ff921219e447740778a1213fc07f88fb0ca6018c1d0801b00420e6c19488c5066223540b084f50a1610d420e88ef1206211c03b81e711c2123423d8345169103fe27f816f0162194c14d866f01fe239409e843b09fe220421688cd016a200a07fc509053619bc32985fd0742006c010839b065203fc0af8161119610d420e88010a16236424684f5107a01dc06088e700ca0a141a281851f5a27945a4877f0cae1c2a0b0c16f0162194c09e843b085a21f40b8816102f105c62168423119213fc0b881798a1620e20b8c7ff004a006c0108329032601940be807716220d1427a88ce82bf22ec21688b681ff0a6c337816f01620a5c3298063066222ec27a850b117e20dc09e887b01fe108c45c40ff82c209e40c280630662176c30b83e301fe1bac0cb413d8c060e8c1d085ed098a18cc16482a881ff12b42fe877f0b7205cc11b823910ce21ec446822305923a2a058c653015e018c14d88b304fa19b421688af114a13fc21b88ab0662228a057c06305360c2c05786530ce209f40af884d086e10b427f88c511aa0cc447d40af8fde0a6c19683290d1202c4215813d01fe205c0db824d0b0e39ec27f88e70b7a18b4472850b112a20f415b827f030a142445d8293086a2004032824b10fe0a4412980af04a903fe09e842b00c610b40cd8171086e03fc1688423060e161473d89870cce185431684790876142c0bc81e905da090441c88cf0ffe23240ec888e84830cc441f88f51006236c44b81d984fe06140608345047211020bcc837116e22f43fe88b9111a22fc13f81850bba) (q (ReplayFast.packedGroup 6 0xf40ee817f03b6350c08e8cb506d20404143802f1cca0fec1f4816d0b82305c1018b6e8677408419d42879e3a0e5c1c98cb50202350c01e811d06d20f2473283fb07d21c8c2e08b05182e2fcc2538fa116dd05fe1a483c906420a1c023802f02fe350c0358e650e461cb4393872f0d5a1d142908d771ed601a4790900d0c020304069818509420f845b78105074d0f86391872f1aee00bc023872d0d5a01a40c28f6b0a4203042e98f1a874f39943948d370ca21c8c68883fb08a6029481283e91cae37ac23a80bd1f5e18742ef83ea8697040c0528151053e1a5c3678dce86930e9c017804703ba0f8473283fb0e461cb43938ecb0e5e1ab43a2834b06923dac0348f21201a03040c284a11e360cac2e983e396e6080c60d43e1874e0f8402f832f02e62f9a1f0c3211cca0fec0528e570e4639bc6888efa874f0a1c0ee80331cca0fec3938ecb0e8a3c8480684a106560e9c10183e11e82307a1f0c5950e462b842e98489160d0e9e5818f41182d0cae1f4902303410a1e19583a71d120a1c5b180331cca0fec3918ecb0ba616542448be8874f2be4143c5c7050d0cae1958a8317c90cae14383e9093605d47988c9085133ee4760418b9afe2fe4594879505122c920b9c18b02e62c7c0238f31023e0c846108bdf02ea00ac514417382e63cc408f817507d22be20c5c18b170e05cc572419982163a020c5c32103162c7c0cc8ecd03ee14ac3588f4b1de61bbc6108c7717be397c0858123039e367c2bd418b874e00bc1958ecd0d62062c542432b8a7a0e8419543d98912309a1d3ced1165239942d084890f2a2c921d1c5ff03290bee50681dd0932052c0a282fb071201ca1d0c02f0e861d0412687250d5e1cbc0bf8fa3066e345c7a483f9089106660cc824d18410e6e7de83ce872b093461443858636192a1bdc53d151a40fc60241818b9606021b7cf6f20190c6e1e1831a868f01ec5a143458f2a12cc649433f994a40fc601433189321c42196c7b5029d087e017804706be0f446dd8d731d96087c3a0877d0971094e0838252854b2ca458582a515c90cae2e38f20848f12dc1238f7a86530d6c1af8ae8864f0d7c6b0431d86b60d7c5a0431b88b214e415e42858e820a12186c1b100c10b6e28f859906b6403c3a487930af235fc017874b05b50c2e2ce8c6282bf00c40af42fd9ca631ea17bd10d1a2d0bce047817485e3167462342ef8b3a2eb2176ca791c99043e0ef810f18cd0bae1ad8f6083570c8405b81aa81e303c41e742e9844e0da2122c1d704890b8e31f826485bf0f0c7ae8dae85bb14bc39a42db8092403c2cc8d3285b30f0c16582d88483078c12042d987863d6c69582bc85af114c13e814e85ab3fdc0a742d39256434c48d40b98e8208d200dc01b01710a8e00d82a285a3006c74e42cd8036369a165c01b0c450b2600d8e84857b006c1d340278036009a15ad0a30d7a08d2156c1d11c790aa67dc8646854b0124694429b896e099629281d104c90a6671e8db91e650a5e2268374852b366c14c425584aa251a149c64d1f8d0646875900e82d70fec73281911d9503c6124803102a2075419087430e821b74150816b0e5e0594228844f097603c47a442919d9a3c0c80741bf8a4a0c841e787430e821bbc1508f4b0d5e1cbc0e584511db63cdc06181be851b114c150874305170f540a7428986b62fe425e8035091216546b9428786b6426a142c235029d0a0e1fd8470850318ec2508783079d09fe2298eea84fb08d431d84a10f0509e62a18e3481d30a7c05280e884ef18c4156426f889a126c239426d871a40fa132cefd220109662d481a904663dec32d8d71133909561ff825684a714ac229829f1b360102126c02d008e0c843a080b70e8208ec39785ff1aed092e303905e8483388400a83c70b520cfc04283991eb508fe0e9802d008e0d7c19087430e821d14150816b0e5e1aac2278451097635dc078806882b300b43a187410e8a1c94355833702b20cd211ec10309c9089e0e88d28832b00b41af83210e861d04357872f0ba6345c76d8d770a4224740fc857503f6030c0ca87351c5a089a11dc02d008e0d7c19087430e821d14357872f0d56345c76d8d770a4201a40c382f501860654382870b0dae1dfc26d84af0e6a3d2c229811a84730744880423783c63c32113c70508a62a62111c02b017d087e221818706be247454b828507c106061af832103021d0c542872508c60a820fac02f06be3b3405f86b103163dca0f8c15103a6149437c904283571bbc6c881d31d56370c636836303ea187c34c41998b8e0f3a0c8c5d30e45062e392846318d905fe017835f02f70fec76541738b8e2a120b5c52502a2364436e86ef0aa6441c0b54171876200fc1be8ead0f1e18ac75040bf808a1d043a286af0d56024c0488f591d3607cc0f880bf1a3505861e881418e8636441b140b7847608f434940b58c7e19a2059c21318fe0d8459040af8036372c54e8664814312c40a7407783ae05d203ac02f1a01018e0c284da804b041c5f4402380460d6c1b08b488047008c670402180420d741ad8b5280432d2c1b08ce28037008403a802500361f6c010816f00ee17c44c081411dba0a6a012c42d0445006e1fa8063003601d4012843b014202ba012c01b00ea009421180b301420fd40a0806305361f8c16883310cee230a059c07500ee) (ReplayFast.packedGroup 6 0x1e0c7d9406980ce0d643c78e0b1dd234fa033c0f1018602fc05b807b00c6042c748811f00ce2ea45788e650e5a1c9c35687451b0a3c8480680cf09321284034406780c6042c08f806717f20bac39687270b3a1ab43a28f21201a126403480cf03362bd2034c14502462f0a033c063023e2ba403383d51759019e016804700c6047c5008a0501c21d0c3a087450dde1cbc3558d7700ce01a40c280d301a2064c07d8b9503be0c5c11981f10b2a06aa07dc7431b222804122823e81e3030c05f80b700c6047c0858b791d2200cc1fd8b7f1d9616745c140c3817e02dc031811f0216030c07d803721f603c45d48e650e4e1d1406e82fb1e4103c6031811f01e103ee0618063023e02fc05b80f102e62e3a078cb870b960baa061c063023e02dc5ba40bfa236018a05bc0b7017e03c4031810b064a3a4402480e101f6043c0df80351cca0fec39187951d96174c061410f9682310c66d810f05d103ee07d802f02d6094a07dcab51886336c5588195080a3372078c56b017e018c08580b71d220c9407080f101f606ec73241bf80f62c5a07dc06302160c94748879a81e315ac129856b188609341cd40bf817e018c05b80e101e203ec0e58d7f037d072e148806302160c941a340fb816e02fc0788291213103c6031810b064a038407880fb05b606fa07dc06302160c94148824d07aa337a078c0f105b6082a078c291188902fe031810b016e02fc078856b00c603840df852506de03ec061874081f7018c085832507aa0f442ca8b45222e043c1c983970732277c68480fb024633620dfcbf903771c8c3ca80c281e300b42b58049064209341e784990e221bbc29281d302a20a841d381cb08963ad205fc063021602dc19280bf0ad60384105810b064a01ec58740bf805602fc732872506622a1205fca3f147602fc1ea8c46816f06ec03180e101e202dc0df829118f6082e7328c9503db030c39141bf8ad607b42b58a33145e308410f8e65192a16541ec40b781e206ec0df80490642082c01681ed201e16643a08443016e0e8a105c291185506fe07881bb0ad6086401581bf03db093414541bf946628bc51a8e4d184e062e05f900c81e306ec031810b0116062c88c84951616073c15289d700c603842b585c702a203c40df418b8376062c1488063165231ec88b8e6507260e5c1a2418b8376062c0318c211616399464a9117184e0e4c1cb84b2831714f4031810b01c2062c58f82f902a2319c0f682b10b8e06fa0c5c06303160bac73291170b2a1c8c1c983991cd906ee11d8063021601240dd8495039e394c6148d29192d030e357872f018506ee0dd823b041631e464b802f07f639947d88ecb0f2a0f8211dc23b037615ac0ee8e53072a40341768c90847706ec2b5823b18f2094e1d08e6507a20f3c80684a107c108ee0dd820b80be05ca0ddc063037644647298b26837706ec1c98397076631e47328795096632420ddc063222e05cc593417f97ee06c4601416198ba2e3a0aec24900620a7c151820b0896352c1a589430086095c78485bf0b7a1182031c28900f605fc1448039007e047456c815d00c634fc0e7823b064a04041298161037616745ed425387620f241a18afb142e0f94507878f07ea12dc2e08aa700c239345fb41bb82fe0a2412481ba84770da41ff8bd680c701ec0318d3f039e2b6401f811d064240fc1798049008e06f60cb8ae683772b6401f811d04a9018e01f811d06d234fc0e78253053e114c01c8321014a37ac14686d10d521cc43a18391201a0f441e7852d0942167c3cb877b0376011c0158d7700c601a20ddc3e316bd05fe0ae828902fe06ec60081bd15fa00dc08e8bed0c5205820dec02b1432287419082fd16ce08ec05f81bc85fb149450f82191b0e300c2cc906704a3080c5ff423b9432287429d823b037b0f5460241bb851205740bf807b064206f43d98251037a076c1908047037509465a0903f165906f603d82510642011c17e81bb805604140528453037a04440dd8916837b0f24146874307a20f3c250837b19b906ee0de8deb0d9e1b440dd42fd8056011c2298321039e077c1798c4306960da2179c26d1fc20bca128c21906422c3c5a089e303222d0c6c38d4915d10576144817f02ba39fc0f18d431e622f3c5f6824917da2f3c2d7901f04a2438a0aec2891cfe350c144817f014a3aec0148e9102023cc40f18f4105ea011c17e8ebb00523cc40f18f4107660f241a182f307ca05442d7901f126e32ec128815d128d0bf6229832106960a0462342f5961e2cb40e885af203e09241288930851b114c36682a106910a26144817f06420bd417e81c706420a3463c42f5807a34c40ba82f505fb071c5ef42f588a6029474a81011f523b9c17e428982fe0bd41f5818718422f7c0828c870712247c088828902e90fae0c383ea87ff092412a43eb8642308463c8b1f17be0f9e01880471dfd0bd60bf82f5166200dc698817518422f7c1f3908f170d0f9e1908049058909561be8255141d0f8e4f78e4d16b10e9e0188ec4869303bc1b442f59ca605ca0c3ce0b197d05fe0bf853d064200cc73283fb0e461c9c76586af0e5e1d142ca859d0b32403410c8349074e0f8c061cedb1a2e3d2479b82f5030e030c08d85b70dad0e9e1e4806b16c62fa42448be486930fec2298e57020a150429f8738850f3874391417f8692))) (q (q (ReplayFast.packedGroup 6 0x77403f816900960ecc0f1823704a63314670844d021205720c6c1d1002505a61df84e30b4214c45158f5b03e20ecc749823f02d2015c0c641f1843201620eec53d03ba0ecc0f8804b048208ec0f5828b162200ac73580ab1e1a12dc625879118790a2e11d81eb0a7a07741d98e9301560a2a11dc24103e2012c11d8b11184608dc148836118790a461d981e304a6173c6258635089a126c80687430eae3c2c74842818c620aaa111c3f5044502ae1d9853107860af422b85a11eb602aa120cf31047607c402582410502094c5904281809607c45908b490936113459783b303c639cc25b8237167604240f042418a7a07741208253076614c41e182bd08ae112c18d82d1047607c402585a11eb635ec5c283850be20d040ba8be118e6053c08380b30501094e1d9853107860af418d85a503c6094a120c24104760a442d0804b0a620a4c2648c6922220d041ac863507ea32040a2c14520190a4e0258b891902056463942918766078c73985cf0bde012c11d82410522095c0e8824912610a465cb806102b2394c64e42419ca6012c11d853d03ba090408f81f118e605d45f080b307d106361d98e93077e14c470c85a103190a36084817485170efc29885a109c63c8a144c10503890a0e02b8a4908420d5a12ac12d0cbe124207ac05b01e9000637086bf000108ee2d08255047e08ec1d98e93077e14c470c818d89c605a40c680f484ab0ecc749823f00ae05a61df84e302d20d5c31583ec84a7158c6b4902e849b042c24a423f8b4208fa125c1090ee108fe1df853107663a4c22d90e084770efc29885a50766078c749902f059635aa111c365141d087e4988933056624d2104c3610411082e201847e80b33b0c02c820a842704247fb420b9d3e068c309851884133af47b9415986c20c7c0228159201907d624d876883e3012c1d98f41006e43ec6988085039e0dcc49f804303db308c0ba801317c10786718875b0505072e1fd8738838b126c2268dd11f6506fe1028313045d06ee24e81b3889a1dc20a2c7430eae05120d5c1191c81066e61282c517c506560c08b86830b0d6c1f4400786b6001a0c0cb6302e70fa40ba4125987e28a45fe404b9f5205cc02582190482018c11b8125174905ce031804b0b4a08dc748810b024a30fc0b98bfc824b012c748810b02020ecc0f185cf0b4a39cc2f782190a62130c16c8063202e0572055c31b1af639aa054c12d0f3d012e0258063030a06047d485a10a62018c1fd8033184a084c5918e65024a0544391872d078639bc357872f0d5a322476d80a901563a6a0c2c04b00c62cc463a8063006e34c403f90fb1f5201241908033184a28a45f1415d87f616845438e6b0c6a12dc39c40a9889a3ca423e8f3680973ea40c2804b0152018c0c040a980c62e2c1d980631e6201fc054815d06ba07120aec06300fe0c840ae8b0081532c4c0548bd2809706147d4806316620ecc0ca804b1749065601b83b307f600cc34d8d31020201fc0ca8b7d16d6092405280bd1d1a03ba0cac3b30097012c151418580c6047c5c541819ca631d20b9c0310092018c1908453014a0d2c1d3807f0d623c3c0f0416b82223a42092ce6d206903d6895858c81530d741f4404b878e012c6e38db3006e1a6c10480f51d1204940aa802707e202a2062c147018a052a00dc01b07bd051624d905c824f114c84340fb88a20b72075c0eb1db5036605281030179033606c8127019903c610c820281cb01ec58a40e18b52081c1258d8681970c8406540db9c5a38aa065c7070e5e15b2061ce870366321a05fccb11f6501a606d80ca80cf042c65a406380ce2b1c03480bf0186019c6a18cb502160c7403140c3817e01a4033803d07920c841a1811d196a042c031835f06b603945c940bf818601a403380bf06be0d6c6a18b40817f02fc061806900ce0f24031810b1d2a058205fc069064e019c031810b1d2a0384061806902ae29dc63c8a73164e02fc73281f5201a07b2061c0c300d20c9a061c06900ce018c08f80c3170e2b9401981808187055c14580bf8e861c947328b1f14c6297c111406980ce36d41ac80be80cf019c1ad835f06b201a406180f100f62d047988b4103c60bd2078c35b06be03c408e81df022200dc58780fb15fa043e08281d3122d03ee0ef8111010e0e5c1af835b023a00dc4f18017062e086408f8121014e0ca40d1903705ed03c603d835b06be0f241908343161e2e4c12481090c7e0b4c08580e5a07e2bf2061d11b1a7e39fc3c78a0f1c16073c25b80c306d201ec58b8b05014a44047b380ee8187382c2fa8d3f039e39fc88d807b04ae12dc19080c301ca05140de40e595ee40fc58640c38642012406182e301ca2bea061c2f315ed01a6033835b06b201a4078816b018600dc07d8f3116722ea207dc35b06b2043c07d8321006200dc59c893f172a2d9c0218a2882d703c4034806706b60d641908327021e05ac08780371672037449f8a03140e377402180731fc204845b3416b806e14f459c8c87172a3ee40a2c63f0525043e8478b7881f7047c0858b9516f2321c08482491f72246a078c06900ce0d6c190804901e20c9c01b8c2118f243ec6988bdf058a05d2078c04900d2019c1ad80c3006e24fc00e814f0c6e167425083d30e861d043ab86af0122044c70b8bdf020a3d32061c069064e019a05bc44d0936) (ReplayFast.packedGroup 6 0x12c87d8d31026a05d20a1cac7184a00d46438193029e322c0db86370f7903767328d4106c5030e13580dd190e050c27c8d811d5d01460288ef8801305bc06185b4800700245988002826b31d46468b8b17c6309418f845305a100260048003029e3b54012400980062cc40048d430005043622982a4809331ec0c28be88013000c025814f00920024031859b19090126001814f004a002425389628013000c0a780251d1231d463f8b8b063e0124001803721f634c40cd81748007000c1c08187000704340a7800318f22b1c2508a79001200dc1b980dd19060d6c73287270e8a0f343da893f0712013c026807303d20444038869b02860e4c1cc813483d330a41b4864d0c760aa412489ae821b2b1c0a781e9000630846ad859d06e631cc19082291f86073c29281510aa21e0469c87a30e0e148c63b8453053a04345ef42299ab61674326838902ea3084154822883d3000c0f487b30c9a053c2ce87b320b205d20f4c003029e0bac088869b072e3f0c1b9814f0b3a128431b893f0712321c00e819304fa0d6c15389c1059e03f40f4427d84fa308a175c3730b3a05d43268639071227041ad82a90452308a170c9750c9a271a153c35b054e2fe2001c14f191631d431b80030f663f0c61281cf036e14942a984110f09000e6458ac7000601dc612400380fe31d45638c87184a064c0db8249000638c216dcf971c610b3624c81130c350b0e5b883e9173d01c618a831104e9014602882110f4a3d1c099818900e10a461488c7285830c7c83542b988a6113460442b3893611341ad8770854b0a7c6de4295991a30945f18137202e3eea148cc81213a2f8204bc6b9012d08265938c8b0936082463c42259a4607140e78224828b40340a287430a823d2a13ec035097a1ef213dc7ad165109a68148aaa84cf09a4133805d059909761ac84d8824f300c0938ca4817f113418f80be847f1494789423b8f1e0d041fa835906e9063e1b3818e836b073c691415f86e2138c28c8511032612dc13d413f87fa05f41b384e3077e1ccc0b18643083a14640da825d1b8a1c841484129817a3ac423a4125805a057a072c2711b39035e01783611ae5009606b811f004a012c0728ccd19e2303c80b8f3100c218ec0838d4318a20fec86a8a7f08e9039602580251e62018409281290b36128431d804b00c204a42958d4301ca074409f8be5020e114c14f8294827f350c74881e3133e268409f8d4d132608cc4c68fb90566260a094cc9300f60ba2092ccd709422ffc31d8453020e11cc3eb875481cb309c5d0836101c900960928129004a3cc403f8b1d1fee1c243aa4125843204a406b8c7500f62cf47e48c3f005a08ec6628321008e3cc403f811f024908ee1f781e3203d082e1e080570b36127c32a87490e8215fc3c9876109ae38341ab838f041504a6094823f004904a606b80250caa127c2cd823b009609f43338fe702523514141c06318e509f64e4806307a631cc2bf84d7050508ee01286550b36012c4b7906f1fce078c117402581ae012c0128cd1191a0c7c03d8b55005e3cc403f823b18aa012c08f815f182508ee7e480d6804b035c798802482bf09240e8845506960a7c0818dcf0da600043674025809608ec16d8175023e2fa4012815e847731ec652811f1d22300c080815f853e37ac7968ff681af057c11d80d7191108ee11d815f01ae31d46a18c25063e2e2c2268f3105a205d211dc15f01ae012c646415f8096035c6a1815f1926166c11d8c77184e2e3403183d319021d141b98b2506c20b020afc15f01ae09f411f8b8684fb035c6a1815f04fa166c24f83d30e861bbc79882ad02e909f611f8c2082bf127c6a180d7009631ec5c88c2b02be43ec6168be8847f166c18f82b882bf056459440d78096350c1d9816b1d223d040f18101021609f403f82a5047e0c7c06b8cf11772303c5a8804502bd035e226849d01ad08fe11f8ccd174a334459e82cb17f90a966288c3f093a0a9213ecebb00520ecc02581e305c23a440858f4102d6350c13e82c305b6018417582e885db114c76442eb8b36074449d42e996b630641b083e885b73a44080849f03c60ecc22680d685870b0c5d3806119ae0b7459f42c385b62d0c5d58ca51806011422682bf83a20e341a5427d8202023c13e82bf162a0d845d042bf8202127c174859b0caa27244d1813f13760afc16189ca85d32c641b081ba84fb3104622844d04f90b760228226857f268c11982bf13750b6e2cd8f82857f0afc6d289b685b31abc528870685a3054429581f703a21cea165c98f1fa23cf2160c0451cba34a215cc52b01b50a966288b7d185a2f4a14cc37103ba08da149c40d069d0a0614082bc8483102c12041f1a0c207c2148c39d1e450a2e0e9829884830f14120427b86c209ea138c26704e102c61de80b085070f04141413d86e204f2138c27117b9012e7d4804a84a71c0c17f839e848304ac71f421f815a087c12086870d1a25c2120c9530cfe255211fc49d199908ee24e84a1191108de74f841304e9087e4b6896b0d0625420b4c169043d07c66848fe31a950776304901c82d305a415c899482d3250c15f894a82bb25146a982b70582250a09ac309060a163a055c1350465012e0ee804b02d22afc1d9815d03d639ac3228f0d0156339c25b8635198a338424e876282bb012c0b481dd18fe)) (q (ReplayFast.packedGroup 6 0xd8c3c38d3704de0942072c11f02d604740ef87b302220054043839301320c5c087806d156e08cc0d780e4821f14ac04e81ef0b32043c0c381d320861a7469c87490f0215442358faa821f1664295809d03de3c24087845302ba05440e9809482bb114c7848c4109361d9432a8c46821f2f3c5ff815103a6113404ac80d0e750146087815d00a2018c0c18d431d223aec0808015030a36fc0fb86b10dde06240938c9d012a0f6a0c4cbcf055a2fb20c2cb67172a2de422990c683072ea4600812706d101460ae810f0b32060c6df86b10d5e36443a0836300a1060e0c28b6682bb043c18b816b023a077c3d98111002a021c1c9815d00da08bc119901f00c60b940c48299198d05760ae8183008a039c0c3c105179d060e0828b6682bb147c3e0891703a62de45e7827f1b7d043e033810b1d22060c0878ba906d20b74621410f8b32019c0ae8187008a039c6df8d93021d061e0848b9482bb166428f810b00ce1f0449380db02ba048c2bd80170102073c10e82b5123207dc5d6418382163a440338317023a077c00b8087024234ec1cb80a701f203f4089829d030601b455b86fa830716640ae844d1f661d0c3a086ef0d5e43cc04890f116f105765d380f31881049e229852b1b7e1ac43668735001e03ba087c363185d03ce02280e783a634a2038c3c900e22d0c0258b4101ce2bf40798073165903ce0ef87b30222043c58740e78792086407980711686012c5a08ae900ce2c3c0738b2d03362cfc31f81d302a200c4124810904de1d743c486e10d3a1c641b1816520860b1c2ce818303e61892073c9e302dd01c610c80f300e2039c5d58045024e336c0b58e91194a042c601818703a20e32093cbab024e300c0ae8073194905760318cc9023a005408280a509d21dd466b41278216049c652863f03d23292093c10b023a077c00b80871a760e5c0e98cd701f21f2c2268113054238a2073c071005a0f2410c80f30096049c5d4804502ba300422980e7057e0da2073c3c90096018c0738cc682bb0f240258063198e2adc09ac19b0185049e038821901e6049c03181ad03da04d40f681ad0b520f240258157077e138c0f883710526190c02c864d04be0c4c515824f0a6e0574308821e83db16a4022831703be1edc11741ad80c606b408581b7193a18fc0f48c9c836f066c0db41e982ae092408482d2836f0efc06183710c8506b6085811d03be05bc00a808715560e4c0ee419b82160f0c091845b092e1b9c0b78d090d69049e0938ba703362e8c1af83210a4a0bbc833419b83362d9c03980e71729066e50380c282df042c2d4831703be021c11981bf072e3eda093c6db17460c841af85a9024e2d9c2298bad0942167466041278792012c0858123175a15ec25384a10b3a005c08e82e0818716a427183bf1d86016400e820504a628ac1cf83a51f0102c67618015010101c610c812701e60f2405881ad00962ea4621804503b61ecc0338f1d18de018c1b48c01072e0404663829f04f2044c03840b1824e03cc06180b1036e1ecc0338063026b32740398bfa81631b2409a816f01622f3c0398c2e8163076c78e8399078606a42d484e3203e36b47038f5b016208020b7c11d0f66044400a8029179e041429287c1094e3bcc7f98710826b2de45b387b30309030e62287b300ce030a093c0f3033606dc09a806702de049a0dbc0631879066e079819b026b0f240d6804b1886019c5d48cd5026a300411e8368835b31146a18cda833714f4079812702de019c620852501ce30bc31f8e3905e2036a073c0e7023905be09a816f17da2f3c5ff863f03aa076c65a844d0a4a1f2c0808707032b1d54137418580e62e520b7c52502de01cc0478b9503b632d402281190a6606a42d480ab0f8905be0398060826b1ecc5bc8c4117362f3a093cc4519ae2eac3d98cb500ce126c093810107ae300a079c0f316860f240258b411c4200547ce8b3b0642047c08e8afd207e065a079c135023e03cc7788ebf1e12332400a80430642047419f818681e7047c09a83c901e605bc0c28321008e061c0258ab71b0d061e6018cdb02d60b1465241859992012c7e5416f81e6047c0708cc91806050e19083e681e7047c1a18f9d1df21e9466b8c0303de044c24d80f31f9604f6821910b0de503ce08f8f9d18061e940b581e31d2232940798fb503a2262a09ac135064204f45208d87188904f608f8d430f66076c78e8393073204f419f8cda827b3bdc1038f64826b04d46228f9d187904d6134811f1a861ecc0ed8fcb1dee030e6528c0300e707541364071894e35d2028c2350159013e0d485a90279013631f84bd0f760124395838f0e19012679787ba806f126c14b40098936113411d4003800600241bf878f0a06323a004c009009601247448037076643ec6a18f310d3605d40808051052a3a24241835900c60a42004c04915b62994004800280930124026837318e50136024806318e9012609a803700060dcc5638389127e053c021804d00960ecc87d8d31042202140ba81cf0ab607b41ad81950c760d6c02481f7134d013649f804d009e000c0b78389006e16d40a181110d360e4c1cc827300e601c406141438006321c281814f07122b1c1b9813502ea0aa4326863b0712050c6148c23042a12841ad8c27094e26f20a1c389049226bc4d9835b035904d601b8ac70286) (ReplayFast.packedGroup 6 0x1b2407981279d8e34c2079cbdf18f62e1c09381748173000463b80b9170d03be0778faa8173053c01b80b8816b000405a87ad031d02d600080b50792012c0798b8f043204fc5b18367141e032c1fa8b8d0b960a2209fc9fd076208641b387210f1e117470940f3808a0efc1e4804b007e0ec410c80f31a7e073c1b3873309c61e3c50786430806032c1f984b7099a0fd4709813f089605c42ca81ef00a2053c0498be51922128435881051c8d03ce1df83b104320d9c399878f0c8610342668cac80a3126c7d980510e8102d6000821901e62ccc0aa8b6301962e445c78599007e0ec45c6849b06ce05f43c78b75096e02d40ba8111036a02220aacb8f1722086412681cf01962e3424d8e511a4503ce00083b104322ccc88d836702fa1e3c50784b707ea032c0798be9192e324c050c98f0d621d5c05040f3808a05540798c9082ab126c0aa8be70b3208920aac2cb029d03ce0738c26812b086406540518d5e1d84049847f03de164a000c0510002025407980631cfe2d2c69f81df032e073c88d826d15fd035606a8b5e81e703cc031911b15fe05547058b2e82ab0f240258073169503ce0318b4d15d639fc56c8d3f16962c440e781df03ee0552063c1f71c1902560008051018e025205bcb5903ea2c1204ac219016e02540ae8e0b01e62cda0aecb3316bd03ce88d80d580e62c1a05bce0b04322ccc065911b01aa2b9c5778ae115e218fc0838599016d035688d9027007e0ec469f81cf03b6020c08080f3093603542cc8369160a061458b40f380c22d641368b0281ab0f4c11d8743096e1bbc6918b1701aa088c0e240d5855a0182005c51f03ee074c0a8873b00160352077c741006f1abc0fb8fdb2031000602880ef006e031c0004009855618bc14040019c16086401b80f3007e0ec488d8d3f1cfe073c0ed8083020200042cc816508a60d9406585550c7e0024030400180020da2079c03701e60d9c3c784b70b32147c69f81cf0a9e327c3c040f3808a446c7058d3f1cfe076c1b48227024e2f5a065c367077a3e3420784a70c86016c0c4812d1f1e08da01bc21901e600dc065832106be05720aaceab1b7205520aecd3f039e446c7058ad90b32147c1be82030f1e12dc8338beb00c20b8c5ea40cb81e6086401b8599019505561d885990a3e0f242a7824521d900262cc849b1c960022065d11b076200fc04181011a7e077c0e7837d04060ae48918554806f0554705837d04060ec401f8ad91cfe446c0418a0f06d204041fa803718b2061460b403786be126c226803708e2032c3aa41559c162b6473f911b189a0da40c28c0a81e7055403180f32236382c0c38b6881e7018c07981c71a7e446c70581cf03062f420aac0631cfe2ecc0228d3f2236382c56c81cf181605741b440ef80a203bc10c81af03e20654063cef903fe3e4c3d28ebf0782015c1d8803f15b20c940aa80270192031c7bb835709e20d020cac1951c162b6488d81ed0642011c0d682031831065669f8e0b15b2446c19281cf020207a41908047032a06b67f081ac832b11345fb8e1d0c7e06520f4c1e9181907c60f88ebf040a39fc67d420595b23e4c69f8e0b1cfe073c1b48c1d18be07ce1c6812483e3018c73f8cec83db080c67541af84320382077c0ef00a106261de84a71f1a103c6ba80151b3232e20a1c0df0cb103be10c803f1cfe34fc88d811d039e076c192810102860da4000804500c603bc0ae80950026317a0aec013189903be60e8095181500065b78b7f08a600ac05280ef071a092436986cf00020d2a0a1c325020234fc0ed81cf007e04741d8911b0286018c0ae818900c607a405284e9035d07a61368cae835f09b45518da100c106b60398c388313018c05284e9012a09b45488e4d00c1060e1368c3082bb05746068bf717b218fc728826482bb02545f7815d17a1050e0b2814300e62e7a0a1c0950306050c0c3c073172d060e1368b7682cb2d945b0815d8c7e439c132410f86ca283c3c783b112460c6c3b64095877e00fc1b385a909c6190c02c83f3145501c65da804b1765014610c807100a2043c08f8afd0a5602545a0818302d62c3c0c28196812b047c57e8073012a2cb40f7811d03be044400a90cd010d043e038805115d214ac0fb810f15fa02545a08d4302d62c3c0c28b2c812b114c0398b2d03be1ecc0888b0f02a2074c0828094821f2ba4033810b161e3a445a0828b0c6e2d12028c07104320142072c49b0f4a044c72087690da2100c3a3825d1eed014602880e5023e14ac087818302ca114c0ae829f030a310c7488ebb002a080c05280991882352c24d871d0642224c7da8c3c830b114c864415d8a560da47488ebb002a30d4784815d00c1059608f8c01179e2fb40f18e911d7600b40a881d1002a09247848bff093611340c2873f0e76036c37181ef0b2a3b840b24185864221547da8bfa8307350c0ed8f1d00da2adc1c9833a821f14ac02880e5023e16640c1810f020a14ac5e78bed048a1e0469c904303de3be47f58bfb0f462ffa087c10f08a601cc617815103a606140f790430e761bcc190800f0da20ccc64e418587923be47f58c9d1726425403041838b3214ac02880e5023e0f2465a8101021e114c039820300c2126c0c18057193a2e4c1908f008307126c2298f1d07262cac3b2415d8936018c06d8c9d1f6a1f7a087cbed0c7e)))) (q (q (ReplayFast.packedGroup 6 0xfa403887288013015c0048001005e0d8402880ad00020cbc1e4820919210146028805780120004017836100c6015c03a86db190602b61fd85cb1d9501d61e4806b00c601d46418b8901ae321203ac3610d9202b41968074815b0f24035832f063e058410d819116c5015e0318009000200bc1b083c900960ecc02b8c85077a1b245f48e6507f60fa408282430e523b2c038c1750a3a34dc2ca81eb0591015e004800106c2015c0318479005e01c45c48a6b14ce011473283fb0e461cb476586af0d5a137c0498e9b03f607e42b780d301a2096c36c8243023501c6004800100ae01c4324807480e31b24004800106c2049c0c040578792012c031811f1e623afc5f08175190a041416b40518012053c000832f079200942ca896480130144000802f06c20c7c1e4806300e200240258def1f3a38845618ac50226010c7788ce90936113480687430e821d1439280fb0e6a1d8435583350a5a12047b583f907ee1cf40608753080d002610c800100a201c41018361023e002405680571a860392056c063057233b46758e91020202b2072c06305720d8402b8e9102d604040568c0900c2061462540ad86c2126c3b8405780c632f4674400980a20864000802f06c20fbc3d28009196a076c0d381408013014410c83ef0632098c02b8099205200040388203001203941b080f319f500260288ef903de08641f7831900ae02643d283c10002080c1b0810f0766078c748816b0012051403080ad041640320a2c02f06c205a47dc8141815616540bd410f80020864028807104060d8475e810e81cb078c2d786fa80e3014410c80e100a200041b0831f0432047c10180e50f660c5c83e807103423062038c31f00e1039610c800100a2080c08f8361063e41f403082e90b3205048074071832235fc5ea405180a2000410c80e5028a0f24031856b00e2012c0a986db1781054e1e4804b00c615ac03884e30b520efc5068361063e40343a18f4b00b21474515414581ca0144000821902aa0d840a280670f6632d40a9810102b905160aa8063005e0d840a28bb102b22dea0a2c5a906c20efc0db83710c86256c02c859d062605120acc4bd06010556031836103361b6c5db906916d105160d08b7281cb014400080e500c60f240258219028a05940be8c4d02b233a20a2c3c900960d840cd815f02e2302a072c0e500a1013e10c804e81cb0004022802f06c20394017806306c20c7c10c816d02aa05f462583fb028a3b2a0bec21902bf138c1df85a906e2057c32182930c22420c02c416d80c60d840cd816d0db62f440b8d09b09420caa0b6c02f06c212f437a8d7302da16740ef81b1015903960ed87b302da0cdc25b85a90352407c7bd822d088e07bc88e85471b75014600080e500a1057624d81b282a701841f48b6c80a30d840288153178a3a440b5810b0585054e1b08e650e4e1d141ea8bc88277042c782405186c20144748810b1f620cac5b9405186c200bc0bd859900a10396000802f06c2054c0b8816501ca057467d815918bd03960b2802f06c204ec0ae8045005e0d8418f8a4b18b2293c18080e51d9614a4833417181ae1c5c0b88165805e0d840b2417182aa035c017836118b629540c54155805e0d8425e86f5060205b40ef830c82a705540a9802f06c205740318ced094e0dc467f84a112ad0556017836102ca054c09d802f06c205540aec1e302b905560318c4d00ea166c6304153805e0d8406b815302aa05960ed815d82da39920aac063189e0c2c03a415381ae01140178361065e0c7c25e86f50bb21c9c0b680cf0e8a077c7b9849912be3f840bf40d7805e0d8418f851f0b32403c3608ecb01ae1d2c3a1874908ce36443c98f330af2349209fc19d02a504ee0228386821f40342028cfc81e7126c226900d0e821d8483840efa226085a072c44d201a0b643a04075805e0d84765807507ea033c78a40c782a2074c71e80310645023e0e981d5011d02e629580c6812b16bc0124091a1b21b0a02dc3710eea129c207892300b61adc27784cf06ee10fa028cbc50b362f1a000c00100a22c7c04a8090816b0bfc0044095812a02d44ed821900c6043c59040b5964a126c1e4804b164e172c57283d30e861b3405a81ab15f102d61e4804b164e172c592849b07a61d0c6c8824d039e018c5908b270b960d943c784b71a3902562b5806304f62c82048c00100a22c7c0488b2900c62c8408f8af9016a2c9c2cc809500c60394590409180c62c845948091016a2c9c24d80ef15c902d601f8063075e2c8204ad0111649024604a8b2480a301440008283000201440488063023e2f847298c831c1634fc0ba81cf04d902460288001050602441e4804b00c629b410c8e4d00c6320c64085cb1f661d0c1be81c71b221e3c61184b70b910246028800100c62e2464280451ca6320c0e380e718450146048859100a1024602880b500023afc63b844d093631ec1e08057079202440f38c790a3e1d9432a814e8123047c5ef8f311a8605d40c28c2080a302d400080b90db62e1c1e4804b18f20efc0228c770b9611347d987410d5e024408991150216138c1b88ec31caa007420180f9074a014205cc0b5000231ec5c3804501721b245ef80f302263fc2079c001016a31ec05c84a7081e2e1c02283c90922194c0798c7912e6147c09d857c81e7000405a8c7b0172) (q (ReplayFast.packedGroup 6 0x9be039817084db0ea489342698006043a07ac5a7224a0e6407a4079897a1b843c486ed03a601e40d885c903de064c03f85951d2d03d61dc84e301ea3f72130c1931d2d09760f18e2684b73a0c12b85f90681096625e90648447088c3dd42538006067209bc137031d09167a0824484a304440ef8e26849b044c0054245833a39fc0874241806a410211ec457048108ee1308270844f089c151406986fa01a202cc5a900b108e6039807e84530c7c28f8228846f1e0469c845e846b1ac43988f9e84533f643dd42278756012a112c4b70461088e395869d08bd087e1da836d0b663d0a10dce3d01e5024e0ec8092826f03fc86581708003000409b42178002405a0ecc00103b1038e00080e2842b000458e421180023d8a105c00113d108260008cf4840f00044f54205800228920ffc001159d01fe000807e83fb000456441fb80022b4a0fcc00115ad07d60008aca83e3000450541ed8002128a0f4c00116a5079e0008c5283bb000467141c5800233ba0dac001191506ce0008c74835f000464641ad800233ca0d3c00116a106760008b3c832b00046674191800233120c7c0011999062e0008cd2831300045d2418780022aba0c1c00119a106060008cf082ff00045aa417d800233e20bdc001191105c60008bfc82df00045b5416d800230420b4c001182505960008bd282c30004607415f800230520aec001160105660008c0682ab00045f14153800233920a2c001168d05060008c488263000463f412780022b02090c00119cd046e0008b56821f000459140ff800230fa07dc00118a103ce0008c2481cb000462b40dd80022c4a06dc00118a9035e0008a4481ab000452340d380022ef2068c001177103360008b7c8187000450440c180022eba05fc00115d902de0008bba816300045df408380022e2a03ac4a71e55014622a805080cb0464731404d83ae0fec084804c80b734e476b4043860e2a52000c3c90002002603d8002800f0194489400180b6010c0048001063e0f2410c808303be05ac08e81110f66021c03a800706b600840118b11089a01c61fd8029850e1eea003c1df02d6047408887b3010e01d41cc839300520c5c058800702de16a47ad400780e202dc10a8007160502c63d9811102d6077c05880bf16ba030410a8b5a81830c7c2cc83cd054e1d0480c8b14817f0b9c58840b1863e2d645af844d195101d600b83170792129c0668d3b0296051c6d880df022601d41ad802115fe26145884075862e051c09680b100ea080405f40b1816e01c418f859901620a9c8488fce8163128405840bf8b52387a05bc1a115fd02c60d08b088107016c02180090002086408e801501060d643d881df0222021c1cb8393023a005400b8317016e3e4c09080a7016203e205bc11d002a077c08880870726020c1ac835108060d4c0ee87b302d60c5c7c480b7017e139c06082e5045e13e411540c1826239da05fcb5d0f4a044c81380bf0c362c1a05fc31f03f902de5828b59016e044c08c87a515e1020e08e801503be0444043839303ba0e5c00b816b062e020c7c98121014e03e40b78317016307741b881a306a60d4411584e71c363f92041c07106aa02c403ac1a1160d01c60d08b0480c7119425e823880b7010c0048001063e0f24031805b06d201c482b8061093601d457d8067161a12f470e8781151a1722040c7231c6101d661681bc80e3002402d806306d2010c000807115f6019c0858123161a1e9c2bd84bd053a005c71880810e56073c327407180b6018c1b48001063e114c70e8755020a0fec891847480b7018c02180090002086402d807100ce01d431f80830936113418f83fb047d02b62928e1d1571020e58a84bd04c901d608f8067063e2d644f78b1715e211341688b5f02120acc0618b4a80e30c7c81380710c7e01cc58183fb093608fa038d02716b22c1424d81070549016e02d810b02461e9c2bd8017010634242538a9480b7010c031800900020864101807100ea0d6c02d8073160e1b6c57f405b8c7e042402d80ad03b62b841458af680b70d6c1ac85990a3e02b44e98aff05b6248c25e84e115ee06a402d40ad8a3e166418f845320a61e043aa903d0a9901d631f807501aa01cc0ea81b10a4a00cc1fd8af720e6076c25b825880eb166406e4071863e0f245828453020e01d4764807080eb0fa4582407196be1b6c0104063808600240008e91021601c403181bd00c22bec24d8c2c80c70cbc748810b1a8604041e4804b204e2d7403182a5160d018e1e4809500c501c60218ebb002a0004748810b0792012c0048071166e2bec295824306b20d6c7c48b2e80e3010c00480011d760054748810b1a860f24025807106b20d6c7c48b4d15fe061458840719d22042c6a183c9009601c41f48b0680e33ec4031cb09030a2c6a02bcf1708e9014608c80fe8087002400083c900a201ac5938043164a172c05f80008087002457280631642015c1ac86db1652147c004806316421b6c5948f890086103c1de8001063e129c552828480af00240318b2100ae1b2457c40578012018c5908001063e064436d8b2880a30024000831f0792012c5948051164a14ac32480da80a30f24004800100a2018c59083591f120054698817500962ca418f86c915f20a3417640518012018c59083bd076600043648af91cca0fec1218f5f020a) (ReplayFast.packedGroup 6 0x28609681330a6a08ac11980ef0b2a04fc25b8a92811b000c253806d02d61ecc0b6822302c901f60eb8d048043114c02e80130032329c25383fb0066041402f807f07d20d640b3807d06320c4c01083bd0c863f52010c3fb063e2d3c31d847503961d5425b87070a3a147c01083b30b5e078c2b1407d8026006465384a707f600cc02f807f07d20d640b38105014a114c02e831f08f201f40a480cf01761aec32886bf0d8a344438387290eb2070c6f58e410a3a38c48288475022a12dc31a82b7057618ec0f6876b0e9e023401083b32011023623c8343081e35d42048397135a3c74147407d8026329c25383fb0066017c03f8105014a114c02e831f08f2044c30d8e41011a1b3c3688d110daa1afc1c88755038602f429384750bbe092431d81ed0ed61c6c260405f820a02940888317028e052c08980cf0d9501760098019194e129c00181af00ba054c02f806d02b605a2036c12302161e9c09d83031529017e1ac835d02ce05fa02ecca7000606bc00986c902d2041405283fb08a63b540bf802f0eea005408e8ebb00fe082431f8273039604a40ed8246804f073c0e44013804e3a940138013000611e41d8805d1c163c7488d8d3f00fe073c31f805f0a3e01941be878f096e08dc2a9405f84f2028202ec1c700ba03dc065813080bb004c04b853b01e5003603f806d0c7e042412485530f0a1afc36f800c80b3394c10440138012394c56680cb038e446c00940418082394c0f44041801209c408740278282009c129807b0339009e0a08059094e0e4c1cb81791b62000c020848f092635d4013810b06061e9a013c1910642100c022805f00520ecc0ca851f011605c42298ef318d6070c39b87310f021b540d9834d0a42135c1ac80c9005602946f58697029a038c135831300ba051c03e802681c70ecc0ca82190346038c2148517096e41940c540e382920c5c07140418282016410c84a71b62044c096812302e201040c8840f06e2050c7ea404188a601040144141875a016602c83831e0e01660d98f1d01fe04ec0b8805902d6091403f80450319016609d805902e104ee0858f3b033101660ca805903223b1c11c40599e3a016204bc003035d01060fb8097008103ae295857c815f17940be40a182a606040fd80ca805300a40c1406186ba399202bcc7d00c1011e391875500ae0ce2009c1e902da07740f38047002501be7058194807301bc3778ed30175000e0148003095609b2001c04b000600a400481e9008a02bc0b680390026079a01cc0290096000c56c81b4800700e40508029007e129c00180af01161b6c1338e4d040a049c84980a5020a114c08980ea814300e401483b1007e02bc1be833d07ea055413480a102f500e601480390276129c2d482df1c9902b60e980ac827700a4057804b06fa085c01f811d1a7e1e3c03f81cf096e18fc32687ed015904862928ede815f446c01440a98a4a3c7a053c03b000501de137807e80db01dc079406580e60592024c31f1c6d00a601481c1009500a60148049032a0ee4036804f875a3552024c049028a00a40d980290092129c02781710432061c36d80ab032201666a480fe809300a418781b3031e01643aa8049031501660c7808b1a2201640b882111c81016610c8187026a40ec0c840498bca084c082807f014e05c2014c30f009200a402c81b500be1b6c0108acd0336056c0b64059805201240e281b5159a07fc18f85a9015207741df84e300b204d4515816d0a3a041403240a986ba113473280af0e4605b4357872f014e137c7fc807f08fa092a027c3c308b6048c085813b0152124c3d383171bcd01260248145009d0126024804f00520f0c36d84a7026201e61ae8e650e461cbc7fc8403008a0c7c2928aa48093411c02780290032066c1fd85a90db6129c16f80ab00f20564090814108a6041431b804880f30d74732872b00f2056e1f481a1062e01fa055c4a70b520f0c0ed81a91e3a32d480f822d01560e5c7f78200809f0c3c027408186ba06c2027c029009e017c0bd83fb0102008c73287291a6e056c0b08217020a38cc195415b814e019c03f80f5809a03ea040c5a907f607f40fa81b700b2058410b8e07035a04140d48637009203ea027c02900320c7c02783fb089a053c31b849d047d013e18f8081009d02be08c9024810316a418f835906ba02bc1df84e30c8601641498a2b0a3a14dc3088511096e38b404040af863e02bc07a8158815f019c05381630281013e22682871cc900a60578029163e013c0ce4029815e00a459380af0052411c0f44029861e00a20a2c5a72091013e1d683b91abd00a6057810f015e013c0a28029034e056c0ae80731a9201fc3d980dc82c7013403f415b8416066a014c31f07f61134014815d01eb041408c8e6302b63902014c31f00ce00a406e40af80760022028c4b705b5013e02780511d66022c1b589e702c60eb41df85a709c6395436d9125084614644ae820d015e0e7a028c04f1d66043c06e820b040e06740f486db026a069c028815c809f013c13d84ab011603d213ec3ad17e909ee0278eb3021d09e60b48d4901b509de58c804d166d09ce03f804d01b5004e69f8e0b039e004c03f41bfa0c209dc15e407982aa01e40b240a7821608642d481df062e06fc119808707260e5c1cc80a71eb6068a138d11b02ba00fc11cc11d0471))) (q (q (ReplayFast.packedGroup 6 0x73c05385510b2a045a053c7d70f01028e69f81cf007e0de411880d1141e12dc2ca83f5215a032a049c0971ee2094404980a7009a18fc051803f044a0992068c3790aa9033e01d8032819b04140e540cb9bfe11ba064d029024d00de01b81c4818f37e46f540c38a4a0d8c22984d28007000c0de40c180062bc205fc00315e502f600181f08177000c5d940b980062ea205bc003171d02ce0018ae48163000c0c440af80062e7a053c00316c9028e0018b668143000c5b8409780062d8a04ac00302dd024e0018b60811b000c5ba408b80062b8a044c00316dd020e0018b9080fb000c069407980062eaa03bc00315d101d60018b8680db000c5c6406580060342030c003178101760018b8880b7000c066405980062e0202bc00316fd014600180c28093000c0604045800602fa020c003016d00d600180b08067000c03d80828053000c041402180fe000c31f804d03120a6c3c74019800600640f480bf0082067403580211c621ca469b800300660fec05f811f02ba01cc828807f004b126402f4021800602fc020819d003201ac0f4820b096e12f406e803d033e05fc101811d034e009c03f4019800602fc10580210032069a010c041021e046c23c80948033080c087401780060fec0c44013877604ac0bb84a91e0e3fac02a8db7041e41d42138074801f0eec1d683dc8017147c31f802880070084001801900262c94022800f164d000e02280490016411c0a78637075a3b3c2ca827d0026000c0078c93190207dc00b845317ca2a6c085803f007a021c63b8c27039e0d741204017864231ac05480170eaa073c01a400f8016411c0018525029e18dc2558ecf0b2a09f4009844d001e321419087a301521d540e781d50069003e0a7849d089a18dc32a8025001d0126005827d0026000c8238ecf192e32446418595029e1134190800e808b37d40054035875a021c080811100ad009647886a311d9008601d800a8033411c00540178c7e07541b180a90f02004402d400f8a56422c05c400b803200840078049063e002c7988e9100fe042c022400b801e012401a800b0042004c1fd81c500a2005c0b6805f093230b200bc02100a2077c0888087072e047400b800b00260714024800f003203f414e81f70a56054401281cc80a3002c00981c5089a0124007831f00320b4403f4049801e055c010801900923cc47488e7f00fe042c00981368093003c0058019002606540e28e0b223601fc865816c801f002c010800f007300e456c8d43032900e60f38e7f01fd003e18f80210016003c03f80190072350c0338013042a05b483581c480730c7c010800b001e01fc00c81e700263a4408480fb021641ac0b2400f82d61ecc0f3400b8032147c005800f0072004c02480fb1c5a0fec3aa84b101c9012601c801907f6088a01cc00f0016008400c804900fe077c0888e0b023a021c07f8017072e004c0c7844d038600e436a81ab02e10126007800b0032012488d80ff00260b4422680368093003c005801900ca0116009821705a1003e0108ad90f66019c03f826f0f6601fc03980210f6601fc0338019004e004c0b0400b80420c7c002800b0f66019c03b400b863e0064010800500260e2c04580ff001e077c088811d010e005c1cb803902e208440054039849a03e2007c021000a0c7c07f807f0c7e0924084800f021609ba007c81d21a62042002ce0b22362b6403f821500ca01fc31f838b001e001412490df025100de07a818e804f113418f851f004d00a618f863d00f90086010807f002605ec014817b02121d5416a4029806e0062013ceb90ef1009637b80488043008408880f30032022c74a81e5036a06cc28f801304d205ec02280490d72024a010c269004a04440104025836a011407380188043011400c808b002607ac0bd8495029e009432a859503b203aa00cc00300320824010816902163a440d74019800601740c0844d004e036c01081690a4a05440e9809700320edc0ef8183063e12f439d812103de165479c40198032009e04b80030042019c0b44021800601740c081190042060c30d849d02f90086001805900060294082805d030236246888755015d006600180db00fe09cc31f826521ce00a2009cca700260c7c02e8019014e043c022802f00420fec013815508a60294082852b1dce1cfc03f86d50dee1a7c5268deb0372086a013c0a7021e1b24085819902623a540518e6f02a203ca010c019014e329c087805d0026129c04581b50a3e008401e803902aa1b2408587a7026202cc14e80791cca0e4c39580890d3a0764013403980ba329c00c81b50a3e029c009831f094e114c77981c30e6e1c1c3c686d50e4e1d541fd81051c62090c720847506b202cc08985451c45008602e8ca7003206d400980a7021e0114079802102aa114c1fd8228804303cc18f81990146031a00cc0210006129c036805d0026329c1fd808d00fe00640b68f411d76350c0ae801502ca074471e86f10eea1c9c03081588033329c009801900ba008400184a700da0fec046807f040a147c31f804d02ca076c78e803d07260e5c0bc803906320c4c13a815f027e165c0284039894e329c001806d0042004c00c805d07f6023403f804d02ca3c741c9839702f232d401e81db0a3e08540198205011607dc0ea80a11bc605246ba815d019e056401c835d0469) (ReplayFast.packedGroup 6 0x16540078f1d072608ec65a810103b62b640ab8219002e00243d9807f00223bbc0098009002e05b40e2803905820822009c00b004e0582008c20503fe002e0ea8030800b003c10c807b000600240028cb515b2040400580c903f207d40c3835d0375002e0078f1d072608ec0ed90331b3a098c18c8012800b003c00080090432005c008811d00fe006400d816102ca113431f80e102d2002c0b8837d000a1e3c010c4b70159006e0008011023a01fc00c8009002e006c1928d3f0202073c10b801d8c7e149414f8d9b0f161d7c2a981a508e9006e0008011023a01fc00c800900f6000c00d800f00fe002401b808f00ce04e43aa87788037063c07f81d703e500660078219002e05b40f380e1030a0822008c00f0012086400b8015007e004418b811103be08bc11980870726026c089801b03fe05b400c81948037064c0f7801b02ca39e40b8401b83de04f406a80ff0033031424c861a8023003c00a8e21002e01fc00e801b00fe00fc03d808f0042004407d8019031d008600b807b000605940ac808102e1004614f845520b6149436986d10d3a148c0088390803b08240b681c52196079a00dc00f1df207bc3d2811300fe00fc00b8525011e006c00e816502e2018c821401d8a4a0a7c22a81c90de61b4408180ec8037058408180e88033008c0d84017823e003a009c00f1e3a076c1c990330025001e110891f000e2452007c017061e003a00bc00f00760062007c035001e005c017802d0162016c56c8028802f00a400b80950012019424e801b00b62b6465a87b301620404086807e8037005c04a80330032012c020801b064a009200dc0330032012c02081d3002e02540048065001e04440f9807e802f005c88d80b0802f002403280330032012c020832f00361ca469b80170961006e007802f065e00cc00c8051017a005c3808049026a00a200cc01d064a016400c80210172000c017803d07f6010c380801a80871c8c0048709008d007602c80190042042c0448009008e04441b480b7007a008402c8f712196015a00dc0bb043e02da00cc083208e01f2009c5350465000e001801300320eec00d8c3b164d006e1e580028027000c00991290031004e00e801b021e000c03b8e650e561ca434e8d370086004c3bc83e9164a01cc57c40438006006c08783bb075a24b45858873002a30ca00ec01b021e0eb480080028037000c00c801b04a2004a00dc0191ee2006c03b82b104ee01340018b1b03aa04242cb8031023e2bda00dc30f0031004e0cb817480070164060800f016601b41d680710b5634541ac81d302a2004c03b84bd03621bb4771800303de0982009c00f016601b41d68640801f00cc0224009801e004c00d805d04fa002200dc013001e002401d80b3003a025c00d807506ba029c0b9401d80120eb409d401b9d4a0022009d0470013003c028803d00fa0f0c009801b0012066c04a40098012003c02280b1005e00f403e80590082014405e80250156016a00dc3b115b2446c705805b012a06fc03f825b21f1004e014800f81e200747f584a9001e04ac00d804300250076007812b078a007407880551bd23faa00fc6370151007609584a71cce0e9454a909301e208641e2801d036600fc5f8401d800201aa00dc00f02560f1402a8476801f0864253801d0cba04ac849800f1e1208f400d401d8256424c0078f091cce116422b801b8036007a007cef1001e012c030400f801e0e5c25485a71bb5003e095801d09521e84007401d844e3bc4030401b80a6005400e812b094e424c1e280df00d2086400d4069894e197c12a8a95084e107a00fc01f002a383c1f984b500d101b603c806d017d01e602c80c080ef2c7c03b819d0776357c1d6819c80e70eb41dd812f1bda1bfc05a809e80cf0f1c1c9811f004e01fc088808703be018603581b2804f01cc0b4802702e1011e02c802100c100c614f80c28003350c045804b1ca601e402c800101fe035c06d8165063e040c052904d01e6080c07d40018116012c729807900b2023401881550002019a018c05900f2394c025808b011a086401882b103c63a4475d82030202005409b80991a96368c0b0821707f61c242d78046811b08640c181af02d20c7c03d8203003204940c0408b823e016203ccdf51e6201fa02cc0910116023403c80591ee2020a03cc1570146024c0458f31021602bc12d85bb049e095c050807904be16f414f83fb055e2532051c08b011a097404140938116024c79880ae8127022c6a1805904924394041409181160704046c04b00f9022e6fa803c80cf031c86a403d8052008402083b3006601140f180871a8639fc0b5810b00b600ac00b807f012a092404880d8804301b4014806d0042016c033806d0042016c01e811d00da02540828453014a008402d81db019e0114015807f0c7e34fc0588017019a091c0944025816212f400b804d08a6041403f802503c1008603680210162390c395878904b200d2010c06d06fa0084036803f023a00a2038c0b31ee2022a036c09300da00fc54d406da08e024c03a8a9b007a0eb409d831f00da1134038808c8127147c04984530146032c31f8107208e01d418f83fb2101032e06780a7208e05d2053c96904a202cc0468075014a0fec0a88e6f04fa0172051c0930a3e029c705803f1e8a040422985b10145029e31f851f1a7e)) (q (ReplayFast.packedGroup 4 0x71c3c78a0f002612dc1fa80028017394c0034009800e001400b8015020a012c010803f0762382c042807f039e002a003c0071a22007c00b80191bd63904089802502220a7c01440078012006c00f8011000e003461d8022801b007c1d687550f02004429285e50c6e040404381cf0aa21654027400380060032016c00304d1003e7fd800e8053000c0ba4027801e000c03540259c06003a011c00318f1008600181b4803f000c0d9401d800606ba00dc00318ed00660018bde802b000c0aa4013800603ca008c3bb001d002e229801c800f000c0a74005a252003a001d047001e0044000801700f6000c002816d03ce0064016807f03be044408e806f010e00541fd839301360b3402f4005801e00040088009000a165410c801700f6000c00980d501f60594005807f062e044408e8e0b002a03fc03381a1020a026411d809d06b22a2c0034013800a004c0e9801b0012165400b8217003e05c418f84bd0241007e0e98595001601fc0ef8111020a245a005c1070015006e0078595002e0c9469f8e0b0202073c10e807f1df200c40ac4013801200142ca801700f6000c190852503a6008c00f8e0b003601fc009863f042e0082011c02d1bbd007e2ca8017031e05c422a801f0315006e1928e0b0202002c03f4013973205c2008c001000a) (ReplayFast.packedGroup 1 0x41d68383001d00060018001004d000e00380050012007400580210a3e00b4015837d1c16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26948 : (runProg 6 (evenMask 217) (s26948,get4 s26948 0) p26948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h24 h38 h39 h46 h52 h70 h72 h80 h85 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s26948 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4096,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1181,Z6129,Z1181,Z1181⟩,⟨(R (R Z2168 u74 74) u110 110),Z7359,(R (R Z2168 u74 74) u110 110),(R (R Z2168 u74 74) u110 110)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),Z4448,(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨(R u27 Z1400 27),(R (R Z6490 u24 24) u128 128),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2404 u39 39),(R Z7655 u24 24),(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3276⟩,⟨⟨Z671,Z4700,Z671,Z671⟩,⟨(R u91 Z1591 91),Z6771,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u116 Z2685 116),Z3569⟩,⟨⟨Z935,Z5437,Z935,Z935⟩,⟨(R u116 Z1860 116),Z7093,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2837,Z3810⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4212,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1234,Z6258,Z1234,Z1234⟩,⟨(R u108 Z2254 108),(R Z7502 u24 24),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z352 u69 69),Z4512,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u21 Z1461 21),Z6526,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u46 Z2449 46),Z7692,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3335⟩,⟨⟨(R u80 Z753 80),(R (R Z4761 u8 8) u72 72),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6820 u24 24),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u37 Z2706 37),Z3620⟩,⟨⟨Z1021,Z5504,Z1021,Z1021⟩,⟨(R u101 Z1898 101),(R Z7127 u128 128),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u116 Z2886 116),Z3840⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4296,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6364,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2271 108),Z7526,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3180⟩,⟨⟨(R u27 Z522 27),Z4576,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1513,Z6572,Z1513,Z1513⟩,⟨(R Z2563 u52 52),(R Z7731 u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3417⟩,⟨⟨(R u80 Z822 80),(R (R Z4822 u8 8) u72 72),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1763,Z6845,Z1763,Z1763⟩,Z2755,Z3689⟩,⟨⟨(R u21 Z1055 21),Z5784,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u101 Z1997 101),Z7164,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2934 121),(R (R Z3979 u8 8) u72 72)⟩⟩,⟨⟨⟨Z149,Z4372,Z149,Z149⟩,⟨(R u91 Z1380 91),(R Z6454 u24 24),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2325 u110 110),(R Z7565 u128 128),(R Z2325 u110 110),(R Z2325 u110 110)⟩,(R Z3258 u128 128)⟩,⟨⟨Z618,Z4644,Z618,Z618⟩,⟨Z1547,Z6732,Z1547,Z1547⟩,⟨(R u116 Z2623 116),Z7771,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3495⟩,⟨⟨Z898,(R (R Z4877 u8 8) u72 72),Z898,Z898⟩,⟨Z1831,Z7054,Z1831,Z1831⟩,Z2801,Z3750⟩,⟨⟨Z1136,Z5990,Z1136,Z1136⟩,⟨(R Z2063 u72 72),(R Z7334 u24 24),(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R u57 Z2954 57),(R (R Z4024 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4116,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1193,Z6138,Z1193,Z1193⟩,⟨(R Z2195 u44 44),Z7365,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u70 (R Z298 u69 69) 70),Z4468,(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨(R u27 Z1404 27),Z6494,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2420,(R Z7662 u24 24),Z2420,Z2420⟩,Z3280⟩,⟨⟨(R u46 (R u10 Z690 10) 46),Z4716,(R u46 (R u10 Z690 10) 46),(R u46 (R u10 Z690 10) 46)⟩,⟨(R u91 Z1598 91),(R Z6778 u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u116 Z2690 116),Z3578⟩,⟨⟨(R u91 Z967 91),Z5444,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z7109 u24 24),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,Z2853,Z3816⟩⟩,⟨⟨⟨Z35,Z4240,Z35,Z35⟩,⟨Z1245,Z6282,Z1245,Z1245⟩,⟨(R u108 Z2259 108),(R Z7509 u24 24),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z455 u74 74),Z4528,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1494 u85 85),Z6534,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u80 Z2470 80),Z7697,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3352⟩,⟨⟨(R u80 Z758 80),(R (R Z4765 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6827 u24 24),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u37 Z2714 37),Z3637⟩,⟨⟨(R u116 Z1028 116),Z5592,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1932 101),Z7134,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u116 Z2892 116),Z3858⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4312,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u10 Z1324 10),Z6382,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2275 108),Z7531,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u91 Z554 91),Z4592,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1527,Z6610,Z1527,Z1527⟩,⟨(R u116 Z2579 116),Z7739,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3437⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R Z4836 u8 8) u72 72),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R Z1787 u39 39),Z6851,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2768,Z3694⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5849,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2011,(R Z7172 u128 128),Z2011,Z2011⟩,(R u121 Z2941 121),(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4388,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1385 91),(R Z6458 u24 24),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u46 Z2341 46),(R Z7635 u24 24),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3263⟩,⟨⟨(R Z639 u5 5),Z4660,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1554 27),Z6738,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2639,Z7788,Z2639,Z2639⟩,Z3512⟩,⟨⟨Z906,(R (R Z4893 u8 8) u72 72),Z906,Z906⟩,⟨Z1848,Z7059,Z1848,Z1848⟩,Z2805,Z3757⟩,⟨⟨(R u70 Z1140 70),Z5998,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u121 Z2096 121),(R Z7341 u24 24),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2974 121),(R (R Z4036 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4139,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1197 u85 85),Z6238,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2203 108),Z7374,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z4484,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1424 91),Z6500,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2431,(R Z7679 u24 24),Z2431,Z2431⟩,Z3284⟩,⟨⟨(R u80 (R u70 Z711 70) 80),Z4732,(R u80 (R u70 Z711 70) 80),(R u80 (R u70 Z711 70) 80)⟩,⟨(R u80 Z1635 80),Z6797,(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u116 Z2694 116),Z3594⟩,⟨⟨Z985,Z5454,Z985,Z985⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R Z7116 u24 24),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,Z2857,Z3823⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4260,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z1252 u72 72),(R Z6354 u24 24),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2263 108),Z7513,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u10 Z471 10),Z4544,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1500,Z6557,Z1500,Z1500⟩,⟨(R u121 Z2516 121),(R Z7704 u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3384⟩,⟨⟨Z776,(R (R Z4800 u8 8) u72 72),Z776,Z776⟩,⟨Z1726,Z6831,Z1726,Z1726⟩,(R u101 Z2729 101),Z3644⟩,⟨⟨(R u116 Z1034 116),Z5639,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 (R u70 Z1938 70) 101),Z7140,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,Z2901,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4328,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1355,Z6393,Z1355,Z1355⟩,⟨(R u46 (R u37 Z2284 37) 46),Z7541,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R u10 Z567 10),Z4608,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1537,Z6621,Z1537,Z1537⟩,⟨(R u116 Z2583 116),Z7746,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3446⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4855 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1813,Z6858,Z1813,Z1813⟩,(R Z2777 u38 38),Z3721⟩,⟨⟨(R u21 Z1100 21),Z5966,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u39 39),Z7311,(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R Z2034 u8 8) u38 38) u39 39)⟩,(R u121 Z2945 121),(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4412,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1390 91),(R Z6474 u24 24),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R (R Z7642 u24 24) u128 128),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3268⟩,⟨⟨Z645,Z4671,Z645,Z645⟩,⟨(R u27 Z1565 27),Z6745,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2676 116),Z7810,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3521⟩,⟨⟨Z920,(R (R Z4901 u8 8) u72 72),Z920,Z920⟩,⟨(R u116 (R u108 Z1852 108) 116),Z7066,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,Z2811,Z3776⟩,⟨⟨(R u21 Z1160 21),Z6021,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u121 Z2109 121),Z7345,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2978 121),(R (R Z4048 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4168,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1228,Z6253,Z1228,Z1228⟩,⟨(R u108 Z2250 108),Z7390,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z4496,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u91 Z1428 91),Z6516,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2435,(R (R Z7686 u24 24) u128 128),Z2435,Z2435⟩,Z3323⟩,⟨⟨Z739,(R (R Z4754 u8 8) u72 72),Z739,Z739⟩,⟨(R u80 Z1649 80),Z6804,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u116 Z2698 116),Z3603⟩,⟨⟨(R Z1013 u52 52),Z5470,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1892 101),Z7120,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2862,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4280,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6360,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2267 108),Z7520,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3173⟩,⟨⟨(R u10 Z480 10),Z4560,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1505,Z6561,Z1505,Z1505⟩,⟨Z2547,(R Z7711 u128 128),Z2547,Z2547⟩,Z3390⟩,⟨⟨(R u80 Z813 80),(R (R Z4807 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1737 u38 38),(R Z6838 u128 128),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u101 Z2740 101),Z3665⟩,⟨⟨(R u21 Z1047 21),Z5691,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u101 Z1987 101),Z7147,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 Z2929 57),Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4352,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1364 27),(R Z6400 u128 128),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2316 101),Z7558,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3233⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4624,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1543,Z6701,Z1543,Z1543⟩,⟨Z2606,(R Z7762 u128 128),Z2606,Z2606⟩,Z3465⟩,⟨⟨Z887,(R (R Z4862 u8 8) u72 72),Z887,Z887⟩,⟨Z1818,Z6875,Z1818,Z1818⟩,Z2792,Z3745⟩,⟨⟨Z1132,(R Z5982 u24 24),Z1132,Z1132⟩,⟨(R Z2059 u72 72),Z7318,(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u57 Z2950 57),(R (R Z4012 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4428,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u27 Z1396 27),(R Z6484 u24 24),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2382,(R Z7649 u24 24),Z2382,Z2382⟩,Z3272⟩,⟨⟨(R Z666 u69 69),Z4684,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1584 91),(R Z6767 u24 24),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2680 116),(R Z7817 u128 128),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3539⟩,⟨⟨Z931,Z5421,Z931,Z931⟩,⟨(R u116 Z1856 116),Z7085,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R Z2827 u39 39),Z3786⟩,⟨⟨Z1167,Z6114,Z1167,Z1167⟩,⟨(R u46 Z2134 46),(R Z7352 u128 128),(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R u121 Z2982 121),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4100,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1182,Z6130,Z1182,Z1182⟩,⟨Z2170,Z7360,Z2170,Z2170⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R u70 (R Z295 u69 69) 70) u72 72),Z4456,(R (R u70 (R Z295 u69 69) 70) u72 72),(R (R u70 (R Z295 u69 69) 70) u72 72)⟩,⟨(R u27 Z1401 27),(R (R Z6491 u24 24) u128 128),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2406 u39 39),(R Z7657 u24 24),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3277⟩,⟨⟨(R u10 Z677 10),Z4704,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1592 91),Z6774,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u116 Z2686 116),Z3572⟩,⟨⟨(R u27 Z941 27),Z5439,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z7094 u128 128),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,Z2839,Z3811⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4220,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1236,Z6262,Z1236,Z1236⟩,⟨(R u108 Z2255 108),(R Z7503 u24 24),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z406,Z4516,Z406,Z406⟩,⟨(R u21 Z1467 21),Z6528,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R (R Z2460 u16 16) u44 44),Z7694,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3337⟩,⟨⟨(R u80 Z754 80),(R (R Z4762 u8 8) u72 72),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6821 u24 24),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u37 Z2708 37),Z3632⟩,⟨⟨(R u116 Z1022 116),Z5505,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1899 101),Z7128,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2888,Z3841⟩⟩,⟨⟨⟨Z88,Z4300,Z88,Z88⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6366,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2272 108),Z7528,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3193⟩,⟨⟨(R u27 Z531 27),Z4580,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1515,Z6589,Z1515,Z1515⟩,⟨(R u116 Z2568 116),(R Z7732 u128 128),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3418⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R (R Z4826 u8 8) u72 72),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1765,Z6846,Z1765,Z1765⟩,Z2758,Z3690⟩,⟨⟨(R u21 Z1060 21),Z5785,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u101 Z1998 101),(R Z7166 u128 128),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2935 121),(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨Z156,Z4376,Z156,Z156⟩,⟨(R u91 Z1381 91),(R Z6455 u24 24),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 Z2330 46),(R Z7566 u128 128),(R u46 Z2330 46),(R u46 Z2330 46)⟩,(R Z3259 u128 128)⟩,⟨⟨Z621,Z4648,Z621,Z621⟩,⟨Z1548,Z6734,Z1548,Z1548⟩,⟨(R u116 Z2626 116),Z7773,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3496⟩,⟨⟨Z901,(R (R Z4885 u8 8) u72 72),Z901,Z901⟩,⟨Z1845,(R Z7056 u24 24),Z1845,Z1845⟩,Z2802,Z3752⟩,⟨⟨(R u70 Z1137 70),Z5992,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u57 Z2067 57),(R Z7335 u24 24),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2955 57),(R (R Z4028 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4120,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1194,Z6140,Z1194,Z1194⟩,⟨(R u108 Z2197 108),Z7367,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R Z3074 u52 52)⟩,⟨⟨Z300,Z4472,Z300,Z300⟩,⟨(R u91 Z1421 91),Z6495,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2427,(R Z7664 u24 24),Z2427,Z2427⟩,Z3281⟩,⟨⟨(R u80 (R u70 Z699 70) 80),Z4720,(R u80 (R u70 Z699 70) 80),(R u80 (R u70 Z699 70) 80)⟩,⟨Z1606,(R Z6794 u24 24),Z1606,Z1606⟩,(R u116 Z2691 116),Z3579⟩,⟨⟨(R u91 Z973 91),Z5447,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1882 37),(R Z7110 u24 24),(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2854,Z3817⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4244,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z1248 u72 72),Z6285,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2260 108),(R Z7510 u24 24),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u10 Z460 10),Z4532,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R Z1495 u85 85),Z6536,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z7700,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3353⟩,⟨⟨(R u80 Z759 80),(R (R Z4766 u8 8) u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6828 u24 24) u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u37 (R u21 Z2716 21) 37),Z3639⟩,⟨⟨(R u116 Z1031 116),Z5596,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1934 101),Z7135,(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2895,Z3859⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4316,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1329,Z6389,Z1329,Z1329⟩,⟨Z2276,Z7534,Z2276,Z2276⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u91 Z557 91),Z4596,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1528,Z6612,Z1528,Z1528⟩,⟨(R u116 Z2580 116),(R Z7740 u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3441⟩,⟨⟨(R u80 (R Z829 u72 72) 80),(R (R Z4838 u8 8) u72 72),(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R Z1788 u39 39),Z6853,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2771,Z3696⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5871,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2028,(R Z7308 u24 24),Z2028,Z2028⟩,(R u121 Z2942 121),(R (R Z3991 u8 8) u72 72)⟩⟩,⟨⟨⟨Z165,Z4396,Z165,Z165⟩,⟨(R u91 Z1387 91),(R Z6459 u24 24),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 Z2345 46),(R Z7638 u24 24),(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3265⟩,⟨⟨(R Z640 u5 5),Z4664,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1558 27),Z6739,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2646,Z7789,Z2646,Z2646⟩,Z3515⟩,⟨⟨Z908,(R (R Z4898 u8 8) u72 72),Z908,Z908⟩,⟨(R u108 Z1849 108),Z7060,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2806,Z3760⟩,⟨⟨(R u70 Z1141 70),Z6000,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u121 Z2100 121),(R (R Z7342 u24 24) u128 128),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2975 121),(R (R Z4040 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4152,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1198 u85 85),(R Z6246 u24 24),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2205 108),Z7375,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4487,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1425 91),Z6501,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2432,(R Z7680 u24 24),Z2432,Z2432⟩,Z3317⟩,⟨⟨Z724,(R (R Z4733 u8 8) u72 72),Z724,Z724⟩,⟨(R u80 Z1640 80),Z6798,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u116 Z2695 116),Z3595⟩,⟨⟨Z989,Z5460,Z989,Z989⟩,⟨(R u101 Z1889 101),(R (R Z7117 u24 24) u128 128),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2858,Z3824⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4264,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z1253 u72 72),(R Z6355 u24 24),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2264 108),Z7514,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3155⟩,⟨⟨(R u10 Z472 10),Z4548,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1501,Z6558,Z1501,Z1501⟩,⟨(R u121 Z2532 121),Z7707,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3385⟩,⟨⟨(R u80 Z804 80),(R (R Z4801 u8 8) u72 72),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1733 u38 38),Z6834,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u101 Z2732 101),Z3645⟩,⟨⟨(R u116 Z1035 116),Z5641,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 (R u70 Z1941 70) 101),Z7142,(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,(R u116 Z2904 116),Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4332,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1356 u74 74),Z6394,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z7543,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3211⟩,⟨⟨(R u10 Z579 10),Z4612,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1539,Z6622,Z1539,Z1539⟩,⟨Z2586,(R Z7747 u128 128),Z2586,Z2586⟩,Z3447⟩,⟨⟨(R u65 Z859 65),(R (R Z4856 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1814,Z6860,Z1814,Z1814⟩,(R Z2778 u38 38),Z3722⟩,⟨⟨(R u21 Z1102 21),Z5968,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z7312,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,Z2946,(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4416,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1391 91),(R Z6481 u24 24),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 (R Z2353 u38 38) 46),(R Z7643 u24 24),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3269⟩,⟨⟨Z647,Z4672,Z647,Z647⟩,⟨(R u27 Z1566 27),Z6746,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2677 116),(R Z7811 u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3522⟩,⟨⟨Z921,(R (R Z4903 u8 8) u72 72),Z921,Z921⟩,⟨(R u108 Z1853 108),(R Z7067 u128 128),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2813,Z3778⟩,⟨⟨(R u21 Z1162 21),Z6022,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2112,Z7348,Z2112,Z2112⟩,(R u121 Z2979 121),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4180,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1229,Z6254,Z1229,Z1229⟩,⟨(R u108 Z2251 108),(R Z7391 u128 128),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z4500,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1446,Z6522,Z1446,Z1446⟩,⟨(R u46 Z2437 46),(R (R Z7687 u24 24) u128 128),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3325⟩,⟨⟨(R Z747 u16 16),(R (R Z4755 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1654 u128 128),(R Z6805 u128 128),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u116 Z2699 116),Z3613⟩,⟨⟨(R (R Z1014 u24 24) u52 52),Z5472,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u101 Z1894 101),Z7123,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2867,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4284,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6361,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2268 108),(R Z7521 u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u46 Z3174 46)⟩,⟨⟨(R u10 Z481 10),Z4564,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1507,Z6564,Z1507,Z1507⟩,⟨Z2559,Z7724,Z2559,Z2559⟩,Z3412⟩,⟨⟨(R u80 Z815 80),(R (R Z4809 u8 8) u72 72),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1759,Z6839,Z1759,Z1759⟩,(R Z2748 u85 85),Z3666⟩,⟨⟨(R u21 Z1049 21),Z5749,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u101 Z1988 101),Z7149,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z2930 121),Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4356,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1377 27),(R Z6450 u24 24),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2317 101),Z7559,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3234⟩,⟨⟨(R u80 Z608 80),Z4628,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1544,(R Z6706 u128 128),Z1544,Z1544⟩,⟨(R Z2616 u52 52),Z7766,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3488⟩,⟨⟨Z888,(R (R Z4864 u8 8) u72 72),Z888,Z888⟩,⟨Z1819,Z6876,Z1819,Z1819⟩,Z2794,Z3746⟩,⟨⟨(R u70 Z1133 70),(R Z5984 u24 24),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z2060 u72 72),(R Z7319 u128 128),(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u57 Z2951 57),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4432,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u27 Z1397 27),(R Z6485 u24 24),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2388,(R Z7650 u24 24),Z2388,Z2388⟩,Z3273⟩,⟨⟨(R Z668 u69 69),Z4688,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1585 91),Z6768,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2682 116),Z7846,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3540⟩,⟨⟨Z932,Z5431,Z932,Z932⟩,⟨Z1857,Z7086,Z1857,Z1857⟩,(R Z2829 u39 39),Z3787⟩,⟨⟨Z1168,(R Z6122 u24 24),Z1168,Z1168⟩,⟨(R u46 (R u10 Z2135 10) 46),Z7353,(R u46 (R u10 Z2135 10) 46),(R u46 (R u10 Z2135 10) 46)⟩,(R u57 (R u27 Z3003 27) 57),Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4108,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1183,Z6131,Z1183,Z1183⟩,⟨(R Z2193 u44 44),(R Z7361 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R u70 (R Z296 u69 69) 70) u72 72),Z4460,(R (R u70 (R Z296 u69 69) 70) u72 72),(R (R u70 (R Z296 u69 69) 70) u72 72)⟩,⟨(R u27 Z1402 27),(R (R Z6492 u24 24) u128 128),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2414,(R Z7658 u24 24),Z2414,Z2414⟩,Z3278⟩,⟨⟨(R u46 (R u10 Z678 10) 46),Z4708,(R u46 (R u10 Z678 10) 46),(R u46 (R u10 Z678 10) 46)⟩,⟨(R u91 Z1596 91),Z6776,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u116 Z2687 116),Z3574⟩,⟨⟨(R u27 Z945 27),Z5441,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z1862 108),(R Z7107 u24 24),(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2841,Z3813⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4228,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1240,Z6264,Z1240,Z1240⟩,⟨(R u108 Z2256 108),(R Z7504 u24 24),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4520,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1470,(R Z6530 u128 128),Z1470,Z1470⟩,⟨(R u108 Z2466 108),Z7695,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3341⟩,⟨⟨(R u80 Z755 80),(R (R Z4763 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6824 u24 24),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u37 (R u21 Z2710 21) 37),Z3633⟩,⟨⟨(R u116 Z1025 116),Z5528,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1901 101),Z7129,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2889,Z3848⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4304,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6370,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2273 108),Z7529,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3202⟩,⟨⟨(R u91 Z544 91),Z4584,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1525,Z6591,Z1525,Z1525⟩,⟨(R u116 Z2570 116),Z7733,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3420⟩,⟨⟨(R u80 (R Z825 u72 72) 80),(R (R Z4827 u8 8) u72 72),(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1773,(R Z6847 u128 128),Z1773,Z1773⟩,Z2764,Z3691⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5788,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1999 101),Z7170,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2939 121),(R (R Z3983 u8 8) u72 72)⟩⟩,⟨⟨⟨Z161,Z4380,Z161,Z161⟩,⟨(R u91 Z1383 91),(R Z6456 u24 24),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u46 Z2332 46),(R Z7633 u24 24),(R u46 Z2332 46),(R u46 Z2332 46)⟩,(R Z3260 u128 128)⟩,⟨⟨Z634,Z4652,Z634,Z634⟩,⟨Z1550,(R Z6736 u24 24),Z1550,Z1550⟩,⟨(R u116 Z2627 116),Z7774,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3508⟩,⟨⟨Z904,(R (R Z4887 u8 8) u72 72),Z904,Z904⟩,⟨(R u108 Z1846 108),Z7057,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2803,Z3754⟩,⟨⟨(R u70 Z1138 70),Z5993,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u57 Z2076 57),(R Z7338 u24 24),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z2972,(R (R Z4032 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4131,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1195 u85 85),Z6160,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2198 108),Z7368,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z317,Z4476,Z317,Z317⟩,⟨(R u91 Z1422 91),Z6496,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2429,(R Z7665 u24 24),Z2429,Z2429⟩,Z3282⟩,⟨⟨(R u80 Z700 80),Z4724,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6795,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u116 Z2692 116),Z3591⟩,⟨⟨(R u91 Z979 91),Z5450,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1883 37),(R Z7113 u24 24),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2855,Z3820⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4252,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1250 u72 72),(R Z6290 u128 128),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2261 108),(R (R Z7511 u24 24) u128 128),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u10 Z462 10),Z4536,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R Z1498 u85 85),Z6538,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u57 Z2490 57),Z7702,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3359⟩,⟨⟨(R u80 Z760 80),(R (R Z4767 u8 8) u72 72),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6829,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u37 (R u21 Z2719 21) 37),Z3641⟩,⟨⟨Z1032,Z5600,Z1032,Z1032⟩,⟨(R u101 (R u70 Z1935 70) 101),(R Z7136 u128 128),(R u101 (R u70 Z1935 70) 101),(R u101 (R u70 Z1935 70) 101)⟩,(R u116 Z2897 116),Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4320,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1351,Z6390,Z1351,Z1351⟩,⟨(R u46 (R u37 Z2278 37) 46),Z7536,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z560,Z4600,Z560,Z560⟩,⟨Z1532,Z6618,Z1532,Z1532⟩,⟨(R u116 Z2581 116),Z7743,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3443⟩,⟨⟨Z830,(R (R Z4840 u8 8) u72 72),Z830,Z830⟩,⟨(R Z1791 u39 39),Z6854,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R Z2774 u38 38),Z3716⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z5907 u24 24),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z2032 u38 38) u39 39),Z7309,(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,(R u121 Z2943 121),(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4400,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z1388 91),(R Z6460 u24 24),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 Z2348 46),(R Z7640 u24 24),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3266⟩,⟨⟨(R Z642 u5 5),Z4667,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1559 27),Z6740,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2674 116),Z7794,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3517⟩,⟨⟨Z909,(R (R Z4899 u8 8) u72 72),Z909,Z909⟩,⟨(R u116 Z1850 116),Z7063,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2807,Z3763⟩,⟨⟨(R Z1143 u85 85),Z6018,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u121 Z2102 121),Z7343,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2976 121),(R (R Z4043 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4156,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1199,Z6250,Z1199,Z1199⟩,⟨Z2214,(R Z7376 u128 128),Z2214,Z2214⟩,Z3105⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4488,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1426 91),Z6503,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2433,(R (R Z7681 u24 24) u128 128),Z2433,Z2433⟩,Z3319⟩,⟨⟨Z735,(R (R Z4752 u8 8) u72 72),Z735,Z735⟩,⟨(R u80 Z1644 80),Z6801,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u116 Z2696 116),Z3599⟩,⟨⟨Z1003,Z5462,Z1003,Z1003⟩,⟨(R u101 Z1890 101),Z7118,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2859,Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4272,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1254,(R Z6356 u24 24),Z1254,Z1254⟩,⟨(R u108 Z2265 108),Z7517,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3158⟩,⟨⟨(R u10 Z475 10),Z4552,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1502,Z6559,Z1502,Z1502⟩,⟨Z2537,Z7709,Z2537,Z2537⟩,Z3386⟩,⟨⟨(R u80 Z806 80),(R (R Z4802 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1734 u38 38),Z6836,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u101 Z2734 101),Z3661⟩,⟨⟨Z1036,Z5648,Z1036,Z1036⟩,⟨(R u101 Z1985 101),Z7143,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R Z2909 u128 128),Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4343,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1357 u74 74),Z6395,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2291 37),Z7544,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3219⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4616,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1540,(R Z6626 u128 128),Z1540,Z1540⟩,⟨Z2592,Z7760,Z2592,Z2592⟩,Z3449⟩,⟨⟨(R Z878 u85 85),(R (R Z4857 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1815,Z6861,Z1815,Z1815⟩,(R Z2779 u38 38),Z3742⟩,⟨⟨(R u21 Z1104 21),Z5974,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z2037 u8 8) u38 38),Z7315,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u57 Z2948 57),(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4420,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1393 91),(R Z6482 u24 24),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R Z7644 u24 24),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3270⟩,⟨⟨Z648,Z4676,Z648,Z648⟩,⟨(R u27 Z1570 27),(R Z6747 u128 128),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2678 116),Z7815,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3524⟩,⟨⟨Z922,Z5163,Z922,Z922⟩,⟨(R u116 Z1854 116),(R Z7083 u24 24),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2819,Z3780⟩,⟨⟨(R u21 Z1163 21),(R Z6026 u128 128),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2117,Z7350,Z2117,Z2117⟩,(R u121 Z2980 121),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4183,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1231,Z6255,Z1231,Z1231⟩,⟨(R u108 Z2252 108),Z7395,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 Z3123 57)⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4504,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1447,Z6524,Z1447,Z1447⟩,⟨(R u46 Z2438 46),Z7688,(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3326⟩,⟨⟨(R u80 Z751 80),(R (R Z4757 u8 8) u72 72),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1659,(R Z6818 u24 24),Z1659,Z1659⟩,Z2700,Z3614⟩,⟨⟨Z1016,Z5479,Z1016,Z1016⟩,⟨(R u101 Z1895 101),Z7125,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2873,Z3837⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4288,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6362,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2269 108),Z7522,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u46 Z3175 46)⟩,⟨⟨(R u10 Z484 10),Z4568,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1510,(R Z6566 u128 128),Z1510,Z1510⟩,⟨Z2560,Z7725,Z2560,Z2560⟩,Z3413⟩,⟨⟨(R u80 Z816 80),(R (R Z4811 u8 8) u72 72),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1760,Z6840,Z1760,Z1760⟩,Z2753,Z3668⟩,⟨⟨(R u21 Z1051 21),Z5772,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1995 101),Z7150,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2931 121),Z3883⟩⟩,⟨⟨⟨Z139,Z4360,Z139,Z139⟩,⟨(R u91 Z1378 91),(R Z6452 u24 24),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2320 101),(R Z7560 u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3251⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4636,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1545,(R Z6708 u128 128),Z1545,Z1545⟩,⟨(R Z2618 u52 52),(R Z7767 u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3489⟩,⟨⟨Z894,(R (R Z4866 u8 8) u72 72),Z894,Z894⟩,⟨Z1822,(R Z6877 u128 128),Z1822,Z1822⟩,Z2797,Z3747⟩,⟨⟨Z1134,Z5986,Z1134,Z1134⟩,⟨(R Z2061 u72 72),(R Z7332 u24 24),(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u57 Z2952 57),(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u70 Z291 70),Z4436,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨(R u27 Z1398 27),(R Z6486 u24 24),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2389,(R (R Z7651 u24 24) u128 128),Z2389,Z2389⟩,Z3274⟩,⟨⟨(R Z669 u69 69),Z4692,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1586 91),Z6769,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2683 116),(R Z7847 u128 128),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3564⟩,⟨⟨Z933,Z5432,Z933,Z933⟩,⟨(R u116 (R u108 Z1858 108) 116),Z7087,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R Z2830 u39 39),Z3789⟩,⟨⟨(R Z1173 u24 24),(R Z6124 u24 24),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u108 Z2145 108),Z7354,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 (R u27 Z3012 27) 57),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4112,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1184,Z6132,Z1184,Z1184⟩,⟨(R Z2194 u44 44),Z7362,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R u70 (R Z297 u69 69) 70) u72 72),Z4464,(R (R u70 (R Z297 u69 69) 70) u72 72),(R (R u70 (R Z297 u69 69) 70) u72 72)⟩,⟨(R u27 Z1403 27),Z6493,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2418,(R (R Z7659 u24 24) u128 128),Z2418,Z2418⟩,Z3279⟩,⟨⟨(R u46 Z681 46),Z4712,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1597 91),Z6777,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 Z2688 116),Z3575⟩,⟨⟨(R u27 Z954 27),Z5443,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u116 Z1863 116),(R Z7108 u24 24),(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2850,Z3814⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4232,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1242,Z6274,Z1242,Z1242⟩,⟨(R u108 Z2258 108),(R Z7507 u24 24),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z443 65),Z4524,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1476,(R Z6532 u128 128),Z1476,Z1476⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z7696 u128 128),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3351⟩,⟨⟨(R u80 Z757 80),(R (R Z4764 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6826 u24 24),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u37 Z2712 37),Z3635⟩,⟨⟨Z1026,Z5549,Z1026,Z1026⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7132,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u116 Z2891 116),Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4308,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,Z6372,Z1307,Z1307⟩,⟨(R u108 Z2274 108),(R Z7530 u128 128),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u91 Z550 91),Z4588,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1526,Z6593,Z1526,Z1526⟩,⟨(R u116 Z2578 116),Z7738,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3436⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4828 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1774,Z6848,Z1774,Z1774⟩,Z2766,Z3692⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5848,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z2000 101),(R Z7171 u128 128),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2940 121),(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4384,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1384 91),(R Z6457 u24 24),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u46 Z2335 46),(R Z7634 u24 24),(R u46 Z2335 46),(R u46 Z2335 46)⟩,(R Z3262 u128 128)⟩,⟨⟨Z637,Z4656,Z637,Z637⟩,⟨Z1551,Z6737,Z1551,Z1551⟩,⟨(R u116 Z2630 116),(R Z7775 u128 128),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3510⟩,⟨⟨Z905,(R (R Z4889 u8 8) u72 72),Z905,Z905⟩,⟨(R u116 Z1847 116),Z7058,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2804,Z3756⟩,⟨⟨Z1139,Z5994,Z1139,Z1139⟩,⟨(R u121 Z2093 121),(R Z7340 u24 24),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2973 121),(R (R Z4035 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4136,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1196 u85 85),Z6161,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2201 108),Z7372,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4480,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1423 91),Z6498,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2430,(R (R Z7666 u24 24) u128 128),Z2430,Z2430⟩,Z3283⟩,⟨⟨(R u70 Z705 70),Z4728,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R (R Z1631 u16 16) u24 24),Z6796,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R u116 Z2693 116),Z3593⟩,⟨⟨(R u91 Z980 91),Z5452,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1885 37),(R Z7115 u24 24),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2856,Z3822⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4256,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1251 u72 72),(R Z6353 u24 24),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2262 108),Z7512,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u10 Z463 10),Z4540,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R Z1499 u85 85),Z6540,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u57 Z2499 57),Z7703,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3382⟩,⟨⟨Z765,(R (R Z4799 u8 8) u72 72),Z765,Z765⟩,⟨Z1712,Z6830,Z1712,Z1712⟩,(R u37 (R u21 Z2720 21) 37),Z3642⟩,⟨⟨(R u116 Z1033 116),Z5615,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1937 101),Z7137,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u116 Z2898 116),Z3862⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4324,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1354 u74 74),Z6391,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z7537,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,(R Z3209 u110 110)⟩,⟨⟨Z565,Z4604,Z565,Z565⟩,⟨Z1535,Z6620,Z1535,Z1535⟩,⟨(R u116 Z2582 116),Z7745,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3445⟩,⟨⟨(R u1 Z833 1),(R (R Z4847 u8 8) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1812,(R Z6855 u128 128),Z1812,Z1812⟩,(R Z2776 u38 38),Z3719⟩,⟨⟨Z1095,Z5958,Z1095,Z1095⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z7310,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,(R u121 Z2944 121),(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4408,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z1389 91),(R Z6462 u24 24),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z7641 u24 24),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3267⟩,⟨⟨(R Z643 u5 5),Z4668,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1564 27),Z6743,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2675 116),Z7809,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3519⟩,⟨⟨Z910,(R (R Z4900 u8 8) u72 72),Z910,Z910⟩,⟨Z1851,Z7065,Z1851,Z1851⟩,Z2810,Z3775⟩,⟨⟨Z1148,Z6020,Z1148,Z1148⟩,⟨(R u121 Z2106 121),Z7344,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2977 121),(R (R Z4044 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4164,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1200 u85 85),Z6252,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2222,Z7389,Z2222,Z2222⟩,(R u57 Z3106 57)⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z4492,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u91 Z1427 91),Z6514,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2434,(R Z7685 u24 24),Z2434,Z2434⟩,Z3321⟩,⟨⟨Z738,(R (R Z4753 u8 8) u72 72),Z738,Z738⟩,⟨(R u80 Z1646 80),Z6803,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u116 Z2697 116),Z3602⟩,⟨⟨(R (R Z1011 u24 24) u52 52),Z5467,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u101 Z1891 101),Z7119,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2861,Z3828⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4276,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6358,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2266 108),Z7519,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u46 Z3172 46)⟩,⟨⟨(R u10 Z478 10),Z4556,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1504,Z6560,Z1504,Z1504⟩,⟨Z2541,Z7710,Z2541,Z2541⟩,Z3388⟩,⟨⟨(R u80 Z807 80),(R (R Z4803 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1735 u38 38),Z6837,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u101 Z2738 101),Z3663⟩,⟨⟨(R u21 Z1044 21),Z5649,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1986 101),(R Z7144 u128 128),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 Z2926 57),Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4348,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1358 u74 74),(R Z6398 u128 128),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2313 101),(R Z7545 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3221⟩,⟨⟨(R u80 Z596 80),Z4620,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1541,(R Z6628 u128 128),Z1541,Z1541⟩,⟨Z2594,Z7761,Z2594,Z2594⟩,Z3463⟩,⟨⟨Z883,(R (R Z4861 u8 8) u72 72),Z883,Z883⟩,⟨Z1817,(R Z6862 u128 128),Z1817,Z1817⟩,Z2790,Z3743⟩,⟨⟨Z1113,(R Z5981 u24 24),Z1113,Z1113⟩,⟨Z2058,Z7317,Z2058,Z2058⟩,(R u57 Z2949 57),(R (R Z4011 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z4424,Z191,Z191⟩,⟨(R u27 Z1395 27),(R Z6483 u24 24),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 (R Z2355 u38 38) 46),(R Z7647 u24 24),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3271⟩,⟨⟨(R Z665 u69 69),Z4680,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1580 91),Z6765,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2679 116),(R Z7816 u128 128),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3525⟩,⟨⟨Z930,Z5317,Z930,Z930⟩,⟨(R u108 Z1855 108),Z7084,(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2824,Z3784⟩,⟨⟨(R u21 Z1164 21),Z6106,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u46 Z2122 46),Z7351,(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u121 Z2981 121),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4192,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1232,Z6256,Z1232,Z1232⟩,⟨(R u108 Z2253 108),(R Z7396 u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 Z3124 57)⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z4508,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u21 Z1455 21),Z6525,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2443,Z7689,Z2443,Z2443⟩,Z3327⟩,⟨⟨(R u80 Z752 80),(R (R Z4758 u8 8) u72 72),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6819 u24 24),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u37 Z2703 37),Z3616⟩,⟨⟨(R u116 Z1019 116),Z5490,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1896 101),Z7126,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R (R Z2881 u24 24) u52 52),Z3839⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4292,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6363,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2270 108),Z7523,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u46 Z3178 46)⟩,⟨⟨(R u27 Z518 27),Z4572,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1511,Z6570,Z1511,Z1511⟩,⟨(R Z2562 u52 52),(R Z7726 u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3415⟩,⟨⟨(R u80 Z819 80),(R (R Z4820 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1761,Z6843,Z1761,Z1761⟩,Z2754,Z3670⟩,⟨⟨(R u21 Z1053 21),Z5773,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1996 101),(R Z7151 u128 128),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2933 121),(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z4368,Z141,Z141⟩,⟨(R u91 Z1379 91),(R Z6453 u24 24),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2322 101),Z7564,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3257⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4640,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1546,(R Z6710 u128 128),Z1546,Z1546⟩,⟨(R u116 Z2621 116),(R Z7768 u128 128),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3491⟩,⟨⟨Z896,(R (R Z4870 u8 8) u72 72),Z896,Z896⟩,⟨Z1825,Z6881,Z1825,Z1825⟩,Z2800,Z3749⟩,⟨⟨(R u70 Z1135 70),Z5988,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R Z2062 u72 72),(R Z7333 u24 24),(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R u57 Z2953 57),(R (R Z4023 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u70 Z292 70),Z4444,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R u27 Z1399 27),(R (R Z6489 u24 24) u128 128),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2403 u39 39),(R Z7652 u24 24),(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3275⟩,⟨⟨(R Z670 u69 69),Z4696,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1590 91),Z6770,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2684 116),(R Z7852 u128 128),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3568⟩,⟨⟨Z934,Z5433,Z934,Z934⟩,⟨(R u108 Z1859 108),Z7092,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z2831 u39 39),Z3792⟩,⟨⟨Z1180,Z6126,Z1180,Z1180⟩,⟨(R u108 Z2157 108),Z7357,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 (R u27 Z3014 27) 57),Z4088⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26948 ok26948)
