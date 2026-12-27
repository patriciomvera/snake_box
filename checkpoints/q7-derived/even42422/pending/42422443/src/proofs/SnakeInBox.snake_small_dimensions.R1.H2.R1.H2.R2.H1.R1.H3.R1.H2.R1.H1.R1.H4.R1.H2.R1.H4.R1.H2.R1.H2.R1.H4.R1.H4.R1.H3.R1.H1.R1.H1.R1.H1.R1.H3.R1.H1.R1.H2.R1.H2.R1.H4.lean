import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s40217 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 8781695091172493295628) (lf 57349)) (node (lf 125905692565637) (lf 92369177608216) (lf 8707854103567829532742) (lf 125905692565637)) (node (lf 12819325103) (lf 9371756731943835041836) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229092) (lf 1071941381091909658) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 110511187370117) (lf 3260741) (lf 108861986488346) (lf 110511187370117)) (node (lf 7315234829) (lf 126455514972206) (lf 7315234829) (lf 7315234829)) (node (lf 1695939) (lf 9150620984139798331438) (lf 1695939) (lf 1695939)) (node (lf 139104127639725) (lf 1062958375723958342) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10404224882845128286226) (lf 3375485) (lf 8117288053041151606810) (lf 10404224882845128286226)) (node (lf 1466419) (lf 7084333434206809341976) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 9150593983432754987092) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852564565) (lf 6493947543058389352456) (lf 7852564565) (lf 7852564565))) (node (node (lf 122606218043535) (lf 1008913530189774888) (lf 8560289137286418513952) (lf 122606218043535)) (node (lf 138001394393243) (lf 9150539910550412492830) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701911) (lf 1044933529236733964) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872513900345131196) (lf 120955675049996) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1204363) (lf 3178785) (lf 140747018862606) (lf 1204363)) (node (lf 11745419427) (lf 94568469331996) (lf 8781695135152958406748) (lf 11745419427)) (node (lf 106115691421857) (lf 1135017068803883052) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870068535266164902) (lf 1112518861070893088) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1206988891270258692) (lf 3211609) (lf 140748226822176) (lf 1206988891270258692)) (node (lf 103915460010125) (lf 123158187999296) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 9371810782835944980538) (lf 1695823) (lf 1695823)) (node (lf 17114718443) (lf 1071978769118249054) (lf 17114718443) (lf 17114718443))) (node (node (lf 18143888236557) (lf 10604339230) (lf 8117414153830718210074) (lf 18143888236557)) (node (lf 134702859460773) (lf 7896161310237346398232) (lf 134702859460773) (lf 134702859460773)) (node (lf 1549304248956256280) (lf 9372063005305799114848) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 974935) (lf 8191093033839028895752) (lf 974935) (lf 974935))) (node (node (lf 53328528777241) (lf 1135002772938129454) (lf 8117414159328276348964) (lf 53328528777241)) (node (lf 68723570860061) (lf 9297942731852075089960) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194702) (lf 990890333842407438) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9408965512754617893054) (lf 9445426597056309575692) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074117765) (lf 3326251) (lf 8707601871202370748430) (lf 11074117765)) (node (lf 97318121824421) (lf 138549069316126) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630403) (lf 9371972904725949218860) (lf 1630403) (lf 1630403)) (node (lf 16712016101) (lf 1153011673150677028) (lf 16712016101) (lf 16712016101))) (node (node (lf 927837190347636870) (lf 3375461) (lf 130853695766576) (lf 927837190347636870)) (node (lf 61027123585039) (lf 125358553464916) (lf 61027123585039) (lf 61027123585039)) (node (lf 16040714383) (lf 9150593972437638709312) (lf 16040714383) (lf 16040714383)) (node (lf 1941737) (lf 6493884492663606050824) (lf 1941737) (lf 1941737))) (node (node (lf 121508719730843) (lf 14362435670) (lf 9445795899922336022554) (lf 121508719730843)) (node (lf 2023615) (lf 6641602571436743295004) (lf 2023615) (lf 2023615)) (node (lf 16846119067) (lf 806234502379896840) (lf 16846119067) (lf 16846119067)) (node (lf 8389615723) (lf 8707754990291166740488) (lf 8389615723) (lf 8389615723))) (node (node (lf 123708011454621) (lf 116561655914580) (lf 9445732855025110859812) (lf 123708011454621)) (node (lf 103916399665325) (lf 954873083440300072) (lf 103916399665325) (lf 103916399665325)) (node (lf 8657838113) (lf 13288128563) (lf 8657838113) (lf 8657838113)) (node (lf 17249067261) (lf 8560027917512914272268) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 11208351879) (lf 3522871) (lf 8560280120191559106574) (lf 11208351879)) (node (lf 3959808045) (lf 98967589650476) (lf 3959808045) (lf 3959808045)) (node (lf 8486466154191170060422) (lf 9150449847353957941294) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909419) (lf 1112518862144634928) (lf 909419) (lf 909419))) (node (node (lf 14429642887) (lf 3285391) (lf 127558113624156) (lf 14429642887)) (node (lf 11215908654132681343016) (lf 136354877866086) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 696403) (lf 1035945575461994582) (lf 696403) (lf 696403)) (node (lf 2023651) (lf 8559928836122088685576) (lf 2023651) (lf 2023651))) (node (node (lf 52228882915343) (lf 963877532842246168) (lf 7305757417884556427296) (lf 52228882915343)) (node (lf 12416622761) (lf 8486457122796149047324) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766869) (lf 806222408020246540) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926889492541) (lf 9445804897225986129928) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 55528894308389) (lf 1117015865977405536) (lf 8560289146082511536176) (lf 55528894308389)) (node (lf 9298023808194401697948) (lf 9150620980841263448104) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15772475619) (lf 17181892736) (lf 15772475619) (lf 15772475619)) (node (lf 9482770506747171569856) (lf 8117459182130410602508) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 286727) (lf 3244303) (lf 9445804899425009385484) (lf 286727)) (node (lf 8412490009117514285188) (lf 102264782405656) (lf 8707863110767084290118) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 8412553061706957799468) (lf 17114325167) (lf 17114325167)) (node (lf 1099008067021611172) (lf 806234503990509600) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 900803497552822404) (lf 3211591) (lf 129752707727386) (lf 900803497552822404)) (node (lf 33538393350157) (lf 105565196386356) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794243) (lf 7084387492795500675124) (lf 1794243) (lf 1794243)) (node (lf 16980484269) (lf 1112511168515915868) (lf 16980484269) (lf 16980484269))) (node (node (lf 10404369013426501148690) (lf 3473789) (lf 6493992588950267789338) (lf 10404369013426501148690)) (node (lf 417811) (lf 7896044216647034552344) (lf 417811) (lf 417811)) (node (lf 8120885333) (lf 9371981933915436531796) (lf 8120885333) (lf 8120885333)) (node (lf 16712114405) (lf 8707556831907562078216) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140627843104918) (lf 878307491996762156) (lf 8781695102167609573408) (lf 8191210140627843104918)) (node (lf 1126003273486450842) (lf 8264916056523206393896) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105785658228184424664186958) (lf 1112519959240359948) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2089087) (lf 130851279847436) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3227941) (lf 8781343811501069385742) (lf 1597587)) (node (lf 15503515783) (lf 117658213859356) (lf 9445804943405474496604) (lf 15503515783)) (node (lf 141300197728441) (lf 9150539918246993887276) (lf 141300197728441) (lf 141300197728441)) (node (lf 57731273498665) (lf 1153009474127421472) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918828891447050372) (lf 3195229) (lf 120957285662756) (lf 918828891447050372)) (node (lf 846773498580074636) (lf 138551351017536) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449862223) (lf 9298113878533520130106) (lf 7449862223) (lf 7449862223)) (node (lf 17114718415) (lf 1153049059969204328) (lf 17114718415) (lf 17114718415))) (node (node (lf 51129237069837) (lf 11678081070) (lf 8560181047596826542106) (lf 51129237069837)) (node (lf 1098979476296319140) (lf 9298113859841822457880) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6241869851) (lf 9372063007504822370404) (lf 6241869851) (lf 6241869851)) (node (lf 2023639) (lf 7305703361494888349704) (lf 2023639) (lf 2023639))) (node (node (lf 10625756950164884652056) (lf 1008908580441292858) (lf 8117459195324550135844) (lf 10625756950164884652056)) (node (lf 35738221912093) (lf 9297969753449839362088) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918370892693662) (lf 1153019920428040206) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023841345) (lf 7305631306099873546252) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1543577607) (lf 3309873) (lf 8191147080333092323342) (lf 1543577607)) (node (lf 97318121808009) (lf 98967321215016) (lf 97318121808009) (lf 97318121808009)) (node (lf 21743960068) (lf 6862999539014284247086) (lf 21743960068) (lf 21743960068)) (node (lf 136904835899561) (lf 846775148047990832) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161240211) (lf 3457383) (lf 122058407919676) (lf 14161240211)) (node (lf 131403384938639) (lf 123159664394326) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843405) (lf 9150620994035402981440) (lf 1843405) (lf 1843405)) (node (lf 2105577) (lf 8190984947447971807240) (lf 2105577) (lf 2105577))) (node (node (lf 121508719730829) (lf 15301959780) (lf 8117306070738196004896) (lf 121508719730829)) (node (lf 9076653869361316282518) (lf 6862999529118679597084) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718605853) (lf 891811141637423112) (lf 68725718605853) (lf 68725718605853)) (node (lf 17114833147) (lf 8707854069482969071624) (lf 17114833147) (lf 17114833147))) (node (node (lf 1008911880453079196) (lf 138551888470140) (lf 9445804912619148918820) (lf 1008911880453079196)) (node (lf 106115557138605) (lf 7896161319033439420456) (lf 106115557138605) (lf 106115557138605)) (node (lf 17248821471) (lf 15570108467) (lf 17248821471) (lf 17248821471)) (node (lf 17249067233) (lf 6936768482219049484300) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 7305658333200028598407) (lf 3178813) (lf 8560289127390813863950) (lf 7305658333200028598407)) (node (lf 1342130966965354530) (lf 116559775957036) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 128106595147913) (lf 1026930677881012270) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943843) (lf 891816092325429308) (lf 16040943843) (lf 16040943843))) (node (node (lf 3825410057) (lf 3359091) (lf 127558247841886) (lf 3825410057)) (node (lf 1369129474381414440) (lf 7084252369413516525592) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 7852499029) (lf 1117015866312949856) (lf 7852499029) (lf 7852499029)) (node (lf 2056403) (lf 84671522357256) (lf 2056403) (lf 2056403))) (node (node (lf 88521357615255) (lf 1116999920173121560) (lf 8781496943784004911136) (lf 88521357615255)) (node (lf 12953526425) (lf 9371954881531346681884) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218701) (lf 1112473779751305228) (lf 139103322218701) (lf 139103322218701)) (node (lf 114852675792889672658288700) (lf 7305550241306580729868) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88255274414894044026257412) (lf 1144037463741677664) (lf 8707908134668730171440) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 9372062974519473537064) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 792718200235491354) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 8781541968785162420236) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3162395) (lf 96766553096206) (lf 1138821)) (node (lf 1368103) (lf 117657945423896) (lf 8781713137456840015942) (lf 1368103)) (node (lf 35738221944865) (lf 8265006130714777223212) (lf 35738221944865) (lf 35738221944865)) (node (lf 108203214782563847118798886) (lf 1112497970349654048) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 900812294652502148) (lf 3342663) (lf 96767761055776) (lf 900812294652502148)) (node (lf 59927477723173) (lf 105565599039546) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925259) (lf 9371810779537410097204) (lf 1925259) (lf 1925259)) (node (lf 69826438291535) (lf 1112518865097424988) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 120409073885339) (lf 3408255) (lf 8560027925209495666714) (lf 120409073885339)) (node (lf 1466515) (lf 8265006119719660945432) (lf 1466515) (lf 1466515)) (node (lf 8120885273) (lf 9371954913417183887446) (lf 8120885273) (lf 8120885273)) (node (lf 16980549845) (lf 6936696422425988169736) (lf 16980549845) (lf 16980549845))) (node (node (lf 1318945) (lf 109962840858670) (lf 9445804910420125663264) (lf 1318945)) (node (lf 35738222026797) (lf 9297933724652820332584) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862875) (lf 12013649934) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358985951) (lf 6493947545257412608012) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 872488965) (lf 3424553) (lf 8117288046444081840142) (lf 872488965)) (node (lf 26940786647049) (lf 139648446742556) (lf 9445795937305731367006) (lf 26940786647049)) (node (lf 141300197695649) (lf 8412724198492798189612) (lf 141300197695649) (lf 141300197695649)) (node (lf 1621353597059760168) (lf 792723702357032996) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1215997190170861574) (lf 3342685) (lf 130852890460196) (lf 1215997190170861574)) (node (lf 1062952877763625100) (lf 15034024032) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1827023) (lf 963880284305670208) (lf 1827023) (lf 1827023)) (node (lf 140203773485231) (lf 1153051258992459884) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 51131384602653) (lf 12483387450) (lf 8707854079378573721626) (lf 51131384602653)) (node (lf 1564857) (lf 9371909843336049639448) (lf 1564857) (lf 1564857)) (node (lf 14967087323) (lf 806221308240166920) (lf 14967087323) (lf 14967087323)) (node (lf 8121032761) (lf 8707655911099364409352) (lf 8121032761) (lf 8121032761))) (node (node (lf 88521357631641) (lf 1008911878976176192) (lf 9445624768634053771300) (lf 88521357631641)) (node (lf 68723570810925) (lf 9297996775047603634216) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010329693) (lf 11006828580) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889590881) (lf 8707583855704349605900) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4764852231) (lf 3424565) (lf 7305757407988951777294) (lf 4764852231)) (node (lf 128104984289417) (lf 117659019165736) (lf 128104984289417) (lf 128104984289417)) (node (lf 1468229559387799623) (lf 9297969756748374245422) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 136904835670185) (lf 990890336124108848) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10268893331) (lf 3244397) (lf 140750105870396) (lf 10268893331)) (node (lf 1071953480082833550) (lf 139652339056726) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12470404365078758055954) (lf 963886881912307796) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1153052362330144944) (lf 9445363544462503018504) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 8117414157133615939724) (lf 16644595832) (lf 9445471644047699640352) (lf 8117414157133615939724)) (node (lf 8120639541) (lf 8264979100320919928860) (lf 8120639541) (lf 8120639541)) (node (lf 68725718556701) (lf 999897532694511624) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816747) (lf 8707863076682223829000) (lf 17114816747) (lf 17114816747))) (node (node (lf 303139) (lf 1117009268907638868) (lf 8191246178216592326704) (lf 303139)) (node (lf 139101174472877) (lf 8265105207707556298792) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101304993) (lf 15838576691) (lf 15101304993) (lf 15101304993)) (node (lf 141304224751809) (lf 8560081960708442816524) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1188972292462395396) (lf 3375425) (lf 9445777878926756741134) (lf 1188972292462395396)) (node (lf 4094042157) (lf 126455380754476) (lf 4094042157) (lf 4094042157)) (node (lf 876623) (lf 1144024268192858158) (lf 876623) (lf 876623)) (node (lf 1639378441399517284) (lf 1071960072789655603) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 87971199107208) (lf 3252619) (lf 129757942218856) (lf 87971199107208)) (node (lf 106114751783081) (lf 7822176175558769311768) (lf 106114751783081) (lf 106114751783081)) (node (lf 134155184283858) (lf 1117019164847833190) (lf 134155184283858) (lf 134155184283858)) (node (lf 1728691) (lf 103363220307976) (lf 1728691) (lf 1728691))) (node (node (lf 88521357582479) (lf 954870333855924252) (lf 8707755003485306273824) (lf 88521357582479)) (node (lf 16711622809) (lf 7895981169550786134046) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344076) (lf 1112485874379390988) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224719069) (lf 8707502790911056789516) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 125906229436579) (lf 1135033563021803622) (lf 8560181066288524214332) (lf 125906229436579)) (node (lf 4228341791) (lf 8412499018511429255212) (lf 4228341791) (lf 4228341791)) (node (lf 7047258149) (lf 990890334647713818) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 8707854071681992327180) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 122055320911886) (lf 1138823)) (node (lf 11342766243) (lf 138548666662936) (lf 8707863122861712195676) (lf 11342766243)) (node (lf 70922862469153) (lf 954873083708735532) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407143526599) (lf 1044933530578911264) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155085) (lf 3260747) (lf 122056528871456) (lf 1155085)) (node (lf 97318390243469) (lf 138550948364346) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679501) (lf 900825491073138746) (lf 1679501) (lf 1679501)) (node (lf 13503584176538449985582) (lf 1112516666208354398) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 8043618172539944263818) (lf 10201686040) (lf 8117360110635189665818) (lf 8043618172539944263818)) (node (lf 11363716799950966136882) (lf 1008916277895102488) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120967193) (lf 9150621011627589025888) (lf 8120967193) (lf 8120967193)) (node (lf 16443416757) (lf 6493992579054663139336) (lf 16443416757) (lf 16443416757))) (node (node (lf 35736342749209) (lf 1035923581135798318) (lf 8191147092427720228900) (lf 35736342749209)) (node (lf 33539064504349) (lf 8264925063722461151272) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862815) (lf 806234502782550030) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099734106334) (lf 8191048000041778364428) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 106501) (lf 3195179) (lf 6936714440123032567822) (lf 106501)) (node (lf 89462576903014139050622984) (lf 116558836432926) (lf 9445804952201567518828) (lf 89462576903014139050622984)) (node (lf 9445602264933595545760) (lf 9371954890327439704108) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16712016103) (lf 990890335318802468) (lf 16712016103) (lf 16712016103))) (node (node (lf 9961593105864873598982) (lf 3277151) (lf 120958090969136) (lf 9961593105864873598982)) (node (lf 7449485359) (lf 16913072252) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 1135017070146060352) (lf 16040714439) (lf 16040714439)) (node (lf 1958121) (lf 5239505895649074839560) (lf 1958121) (lf 1958121))) (node (node (lf 103914654638235) (lf 1638539) (lf 8781650062872800903194) (lf 103914654638235)) (node (lf 1466535) (lf 9371954879332323426328) (lf 1466535) (lf 1466535)) (node (lf 14967070931) (lf 9127780360) (lf 14967070931) (lf 14967070931)) (node (lf 1153058410315284664) (lf 8560136001704948105224) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 123705863954585) (lf 1135012668542779456) (lf 9445723847825856102436) (lf 123705863954585)) (node (lf 95509714830349899919622172) (lf 8412580081105698816040) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010329633) (lf 16577331248) (lf 70925010329633) (lf 70925010329633)) (node (lf 14167680482238421270592) (lf 6936714439023520940044) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 8117459183229922230286) (lf 10134560903)) (node (lf 8560081976655523119240) (lf 136350717116456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 127008023044231) (lf 9297996778346138517550) (lf 127008023044231) (lf 127008023044231)) (node (lf 8255283307) (lf 1044933531652653104) (lf 8255283307) (lf 8255283307))) (node (node (lf 10671546515) (lf 3162479) (lf 129755660517446) (lf 10671546515)) (node (lf 1450033) (lf 139653010145376) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 1117009269243183188) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 6493893499862860808200) (lf 2007267) (lf 2007267))) (node (node (lf 18144022454287) (lf 17047249022) (lf 8191147090228696973344) (lf 18144022454287)) (node (lf 3825541145) (lf 8265006121918684200988) (lf 3825541145) (lf 3825541145)) (node (lf 12839492372788973043740) (lf 1071955126732570632) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16846119099) (lf 8781695088973470040072) (lf 16846119099) (lf 16846119099))) (node (node (lf 15235063971) (lf 1117010368419266646) (lf 8191345257408394657840) (lf 15235063971)) (node (lf 139100905971869) (lf 9298167911833444024360) (lf 139100905971869) (lf 139100905971869)) (node (lf 6913040483) (lf 15973376110) (lf 6913040483) (lf 6913040483)) (node (lf 17249018081) (lf 8117414146134136815628) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 92919001325703) (lf 3547567) (lf 87971265249306) (lf 92919001325703)) (node (lf 3020201997) (lf 13423198254) (lf 3020201997) (lf 3020201997)) (node (lf 1679555) (lf 9371954891426951331886) (lf 1679555) (lf 1679555)) (node (lf 1639378441399468076) (lf 1044943972181000243) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 101165808427144) (lf 3449251) (lf 140753327095916) (lf 101165808427144)) (node (lf 11879686313) (lf 7895981166252251250712) (lf 11879686313) (lf 11879686313)) (node (lf 6376054855) (lf 9150548947436481200212) (lf 6376054855) (lf 6376054855)) (node (lf 8121131109) (lf 127552476479496) (lf 8121131109) (lf 8121131109))) (node (node (lf 122608365609119) (lf 1008893187278503966) (lf 8560280130087163756576) (lf 122608365609119)) (node (lf 4228341787) (lf 954873082769211422) (lf 4228341787) (lf 4228341787)) (node (lf 9298154428528259072156) (lf 990890333708189708) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139104664527037) (lf 90169349013516) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125906229469349) (lf 1144052853146370172) (lf 8707908141265799938108) (lf 125906229469349)) (node (lf 12953575611) (lf 7084360466799689891884) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681061) (lf 1044933530176258074) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178765) (lf 8707863078881247084556) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 9445777877827245113356) (lf 155653)) (node (lf 125906229436549) (lf 94568200896536) (lf 8781641079862801956934) (lf 125906229436549)) (node (lf 12819325087) (lf 7084387488397454164012) (lf 12819325087) (lf 12819325087)) (node (lf 1062977070778040484) (lf 1071955127940530202) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 110512261111941) (lf 3293509) (lf 120956614574106) (lf 110512261111941)) (node (lf 33538393350181) (lf 136351119769646) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794255) (lf 9298194936729743179822) (lf 1794255) (lf 1794255)) (node (lf 16980484325) (lf 1112518863621029958) (lf 16980484325) (lf 16980484325))) (node (node (lf 10404368998033204142098) (lf 3391869) (lf 8560009910810986151962) (lf 10404368998033204142098)) (node (lf 434227) (lf 9371756720948718764056) (lf 434227) (lf 434227)) (node (lf 1108003719927611542) (lf 9298167936022699835476) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852564533) (lf 8117261021547782684680) (lf 7852564533) (lf 7852564533))) (node (node (lf 122608365592719) (lf 1135014319756378152) (lf 8707863089876363362336) (lf 122608365592719)) (node (lf 855787295844221082) (lf 8412724190796216795166) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690001951) (lf 1112516660705427468) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513900345000124) (lf 122055186694156) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1335435) (lf 3211553) (lf 6051225688587089690638) (lf 1335435)) (node (lf 15503515811) (lf 105563585773596) (lf 9445777921807710224476) (lf 15503515811)) (node (lf 106115691323553) (lf 1144024268058640428) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 1071944679626792992) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95118293049477) (lf 3227993) (lf 96768029491236) (lf 95118293049477)) (node (lf 130304812884133) (lf 125357211287616) (lf 130304812884133) (lf 130304812884133)) (node (lf 6375989319) (lf 1135017069743407162) (lf 6375989319) (lf 6375989319)) (node (lf 16040943791) (lf 1153057309192093790) (lf 16040943791) (lf 16040943791))) (node (node (lf 33537319477275) (lf 11275427880) (lf 8560136011600552755226) (lf 33537319477275)) (node (lf 846777897163571364) (lf 8265096191712208519192) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1794139) (lf 9372081019704308629600) (lf 1794139) (lf 1794139)) (node (lf 2040055) (lf 8707601867903835865096) (lf 2040055) (lf 2040055))) (node (node (lf 53330676293661) (lf 1008913530995081268) (lf 8560136017098110894116) (lf 53330676293661)) (node (lf 35738221977645) (lf 9371729708147047514152) (lf 35738221977645) (lf 35738221977645)) (node (lf 8265145767599913156766) (lf 1044933529370951694) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2105473) (lf 6051252709085342334988) (lf 2105473) (lf 2105473)))) (node (node (node (lf 90169349832837) (lf 3178801) (lf 9445471634152094990350) (lf 90169349832837)) (node (lf 92919941079177) (lf 139648580960286) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728707) (lf 9150620983040286703660) (lf 1728707) (lf 1728707)) (node (lf 15638241481) (lf 1153019921904435236) (lf 15638241481) (lf 15638241481))) (node (node (lf 927837191354310794) (lf 3457381) (lf 140749300564016) (lf 927837191354310794)) (node (lf 97318524477583) (lf 136353669906516) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695945) (lf 9298167925027583557696) (lf 1695945) (lf 1695945)) (node (lf 15906709681) (lf 6936606350433440595976) (lf 15906709681) (lf 15906709681))) (node (node (lf 103914654638221) (lf 14362894422) (lf 6493992592248802672672) (lf 103914654638221)) (node (lf 1368215) (lf 6862963500321660567580) (lf 1368215) (lf 1368215)) (node (lf 9224371956933029675162) (lf 738665113665699848) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 9445624753240890982408) (lf 8389615675) (lf 8389615675))) (node (node (lf 123708011454617) (lf 117661167542358) (lf 8781695104366632828964) (lf 123708011454617)) (node (lf 103916399599773) (lf 1026930677478359080) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101321437) (lf 13289021510) (lf 15101321437) (lf 15101321437)) (node (lf 141304359002337) (lf 8707601870102859120652) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 8707854072781503954958) (lf 13355835527)) (node (lf 1342104577880981538) (lf 102266124582956) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8486466157489704943750) (lf 9298023799943902789678) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 1071953475719815216) (lf 16040960235) (lf 16040960235))) (node (node (lf 1253401) (lf 3309935) (lf 129757136912476) (lf 1253401)) (node (lf 1369121227842879528) (lf 138555109113976) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6241820755) (lf 1117010368754810966) (lf 6241820755) (lf 6241820755)) (node (lf 2023635) (lf 8707502788712033533960) (lf 2023635) (lf 2023635))) (node (node (lf 52228882882575) (lf 1008913529116033048) (lf 8117414157129253093408) (lf 52228882882575)) (node (lf 12416622745) (lf 9150539909450900865052) (lf 12416622745) (lf 12416622745)) (node (lf 139103053766813) (lf 12013633548) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889361469) (lf 78074720927756) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 55528894341157) (lf 1135030260728823904) (lf 8707863098672456384560) (lf 55528894341157)) (node (lf 9298023808194401632412) (lf 9298194933431208296488) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15504007331) (lf 806232304564568090) (lf 15504007331) (lf 15504007331)) (node (lf 3162371) (lf 8191246158425383026700) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286739) (lf 3260687) (lf 84671925010446) (lf 286739)) (node (lf 8412526037914533249156) (lf 105563317338136) (lf 8707908146763358076998) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 9150422824656682041388) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 792721498770374688) (lf 1892455) (lf 1892455))) (node (node (lf 900812293645844612) (lf 3227975) (lf 130852219371546) (lf 900812293645844612)) (node (lf 59927477755949) (lf 13423247412) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925315) (lf 9297996781644673400884) (lf 1925315) (lf 1925315)) (node (lf 9298226494919463764140) (lf 1044956066809086003) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87421711769747) (lf 3539325) (lf 6936714446720102334490) (lf 87421711769747)) (node (lf 1482931) (lf 9371783742546483036184) (lf 1482931) (lf 1482931)) (node (lf 5839167513) (lf 8412724221582542372950) (lf 5839167513) (lf 5839167513)) (node (lf 16712114389) (lf 8781343808202534502408) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140627843104910) (lf 810743599766863918) (lf 9445777888822361391136) (lf 8191210140627843104910)) (node (lf 1126004372998078618) (lf 8412490009113151242280) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105784551419033653416149022) (lf 1153019920293822476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023726687) (lf 140746884644876) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597603) (lf 3309861) (lf 6051252710184853962766) (lf 1597603)) (node (lf 8486285992611741450374) (lf 123155772080156) (lf 8707908159957497610334) (lf 8486285992611741450374)) (node (lf 106115557105825) (lf 8265105209906579554348) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500754985) (lf 1153057305031344160) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 918828892453707914) (lf 3244381) (lf 122056797306916) (lf 918828892453707914)) (node (lf 1062952877965025444) (lf 139650862661696) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6375989263) (lf 9298167921729048674362) (lf 6375989263) (lf 6375989263)) (node (lf 17114718383) (lf 1153057309863182440) (lf 17114718383) (lf 17114718383))) (node (node (lf 51131384569883) (lf 13087653934) (lf 8707755000186771390490) (lf 51131384569883)) (node (lf 1098981675319574692) (lf 9371900836136794882072) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6376087635) (lf 9372081021903331885156) (lf 6376087635) (lf 6376087635)) (node (lf 2039929) (lf 8117360100739585015816) (lf 2039929) (lf 2039929))) (node (node (lf 10625756967207516225564) (lf 1135009370007896122) (lf 8191246171619522560036) (lf 10625756967207516225564)) (node (lf 68723839311917) (lf 7084387486198430908456) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371950412022486253726) (lf 10737836064) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023808609) (lf 8117288045344570212364) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4764803079) (lf 3326257) (lf 8560081961807954444302) (lf 4764803079)) (node (lf 128104984289445) (lf 105564391079976) (lf 128104984289445) (lf 128104984289445)) (node (lf 21744091140) (lf 7084360467899201519662) (lf 21744091140) (lf 21744091140)) (node (lf 16712016073) (lf 891811144321777712) (lf 16712016073) (lf 16712016073))) (node (node (lf 945853788618670227) (lf 3309929) (lf 127555966140476) (lf 945853788618670227)) (node (lf 131404458745999) (lf 125358687682646) (lf 131404458745999) (lf 131404458745999)) (node (lf 1843401) (lf 9371981922920320254016) (lf 1843401) (lf 1843401)) (node (lf 17248886961) (lf 8559919828922833928200) (lf 17248886961) (lf 17248886961))) (node (node (lf 846764701413228684) (lf 15302418532) (lf 8191093047033168429088) (lf 846764701413228684)) (node (lf 4362543157) (lf 7084360458003596869660) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057749) (lf 990866690986631176) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599019) (lf 8781641045777941495816) (lf 16980599019) (lf 16980599019))) (node (node (lf 1008911880453079192) (lf 963886881576763476) (lf 8117414165925346115632) (lf 1008911880453079192)) (node (lf 106115557138589) (lf 8265096200508301541416) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101321377) (lf 15570722920) (lf 15101321377) (lf 15101321377)) (node (lf 17249067201) (lf 7305703363693911605260) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1122313) (lf 3277117) (lf 8707863079980758712334) (lf 1122313)) (node (lf 1342130966965370914) (lf 117659287601196) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 15638012041) (lf 1035937877135769646) (lf 15638012041) (lf 15638012041)) (node (lf 1126030764565946594) (lf 990895278289027123) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 88520954929289) (lf 3391859) (lf 129757271130206) (lf 88520954929289)) (node (lf 97318524526761) (lf 8264843990133075312664) (lf 97318524526761) (lf 97318524526761)) (node (lf 134155184283858) (lf 1144037464077221984) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056371) (lf 87970057289736) (lf 2056371) (lf 2056371))) (node (node (lf 88521357615247) (lf 1134990678310223896) (lf 8117459193125526880288) (lf 88521357615247)) (node (lf 16711688377) (lf 9372062967922403770396) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218653) (lf 806232303625043980) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180253) (lf 8117206980551277395980) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 95119098552483) (lf 1117018065000661092) (lf 8781695110963702595632) (lf 95119098552483)) (node (lf 4362592315) (lf 9372080988917983051816) (lf 4362592315) (lf 4362592315)) (node (lf 7315693667) (lf 806241100657721370) (lf 7315693667) (lf 7315693667)) (node (lf 3547567) (lf 9445624755439914237964) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3195163) (lf 103363622961166) (lf 1204357)) (node (lf 3154452519) (lf 123155503644696) (lf 9445795924111591833670) (lf 3154452519)) (node (lf 70922862567473) (lf 8412580083304722071596) (lf 70922862567473) (lf 70922862567473)) (node (lf 108203214755541699262988326) (lf 990879885126164512) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1155211) (lf 3162443) (lf 103364830920736) (lf 1155211)) (node (lf 59926403915789) (lf 116560715481146) (lf 59926403915789) (lf 59926403915789)) (node (lf 8634058124478226382986) (lf 954873084245606452) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 69826438291503) (lf 1071977664975962163) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 120407194820755) (lf 3441023) (lf 8707601877799440515098) (lf 120407194820755)) (node (lf 1482805) (lf 9371810764144247308312) (lf 1482805) (lf 1482805)) (node (lf 8120967253) (lf 9150621006130030886998) (lf 8120967253) (lf 8120967253)) (node (lf 16980549813) (lf 8117288043145546956808) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022470681) (lf 109964250431534) (lf 6936768495413189017636) (lf 18144022470681)) (node (lf 35738222026781) (lf 9371720700947792756776) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025195679) (lf 9530433550) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304358887647) (lf 6936669403027247153164) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2483101701) (lf 3457321) (lf 8707583856803861233678) (lf 2483101701)) (node (lf 57727649128485) (lf 95668115193886) (lf 8781713156148537688168) (lf 57727649128485)) (node (lf 141300197630113) (lf 8486511174787770613804) (lf 141300197630113) (lf 141300197630113)) (node (lf 1621361843598311464) (lf 846775147242684452) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 1216014782356905990) (lf 3162463) (lf 140748495257636) (lf 1216014782356905990)) (node (lf 8707709976289488437388) (lf 15302459492) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1958095) (lf 1008916280579457088) (lf 1958095) (lf 1958095)) (node (lf 17248936173) (lf 1153057310131617900) (lf 17248936173) (lf 17248936173))) (node (node (lf 51131384569869) (lf 13087752250) (lf 9445723842328297963546) (lf 51131384569869)) (node (lf 1515687) (lf 8486511163792654336024) (lf 1515687) (lf 1515687)) (node (lf 14832853203) (lf 1112466082901360648) (lf 14832853203) (lf 14832853203)) (node (lf 113643749955258445950943288) (lf 8781442887394336833544) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 106113677910173) (lf 1008913531800387648) (lf 8191345250811324891172) (lf 106113677910173)) (node (lf 68723570810909) (lf 9371783751342576058408) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690051105) (lf 11811577904) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889590849) (lf 8781370831999322030092) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4764917767) (lf 3473717) (lf 8117414147233648443406) (lf 4764917767)) (node (lf 128105521160329) (lf 123156577386536) (lf 128105521160329) (lf 128105521160329)) (node (lf 1468220762757849094) (lf 7084387489496965791790) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 9150634525732254580904) (lf 999897535378866224) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10671562903) (lf 3260781) (lf 120959567364166) (lf 10671562903)) (node (lf 1071961176731410574) (lf 125359358771296) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14430150867) (lf 1008922878186094676) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395718072385586) (lf 78074452492296) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 990895282651873420) (lf 16912572540) (lf 6936768493214165762080) (lf 990895282651873420)) (node (lf 4362543145) (lf 9150422815860589019164) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441861204) (lf 1044933528968298504) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816731) (lf 8781650052977196253192) (lf 17114816731) (lf 17114816731))) (node (node (lf 319523) (lf 1008923977362178134) (lf 8560181059691454447664) (lf 319523)) (node (lf 139101174472861) (lf 9150548923247225389096) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345474209) (lf 15839158380) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249050849) (lf 8707655913298387664908) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9740061028098481635332) (lf 3408193) (lf 8781713106670514438158) (lf 9740061028098481635332)) (node (lf 3288702989) (lf 136350985551916) (lf 3288702989) (lf 3288702989)) (node (lf 876635) (lf 8265096203806836424750) (lf 876635) (lf 876635)) (node (lf 1639370194860933164) (lf 1071960077420576828) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 101165808427158) (lf 3375481) (lf 130857453863016) (lf 101165808427158)) (node (lf 11879702697) (lf 8412471985918548705304) (lf 11879702697) (lf 11879702697)) (node (lf 16376365269) (lf 1135043458961997944) (lf 16376365269) (lf 16376365269)) (node (lf 9224480056518695862450) (lf 108860778528776) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122606352326807) (lf 1134992877333479452) (lf 8781541979780278698016) (lf 122606352326807)) (node (lf 9150449853405299277976) (lf 8264916051025648255006) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8265136760400524181660) (lf 846775145632071692) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224653533) (lf 9445372553860781031436) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 99517413531813) (lf 1135043454868357240) (lf 8560280145480326545468) (lf 99517413531813)) (node (lf 8523341883) (lf 8486285994806401679404) (lf 8523341883) (lf 8523341883)) (node (lf 7852630117) (lf 999883785980239898) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 8781641047976964751372) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 127552879132686) (lf 1204359)) (node (lf 11745435815) (lf 139648178307096) (lf 8781650099156684619868) (lf 11745435815)) (node (lf 96716463925156082222497824) (lf 963880282963492908) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9076870068535266394310) (lf 1112516662047604768) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 147336437276676) (lf 3293515) (lf 127554087092256) (lf 147336437276676)) (node (lf 130304007577765) (lf 13423345728) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906611405) (lf 7822284280641524072506) (lf 15906611405) (lf 15906611405)) (node (lf 13503584176538181550126) (lf 1062971565098647603) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 8043618171440365453450) (lf 13087473688) (lf 8191147086930162090010) (lf 8043618171440365453450)) (node (lf 11363716797751741530148) (lf 1026930676404617240) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1549304248956272724) (lf 9298194964217533874272) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 991351) (lf 6936714436824497684488) (lf 991351) (lf 991351))) (node (node (lf 53328528793625) (lf 1035935128356700206) (lf 8707655926492527198244) (lf 53328528793625)) (node (lf 68723570860085) (lf 8412499016312405999656) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610245099679) (lf 806241099852414990) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881521099734106302) (lf 8559982881516640485388) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 303109) (lf 3244331) (lf 7305649321597894688782) (lf 303109)) (node (lf 89464347826477860678582308) (lf 117658348077086) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9445602264933595480224) (lf 8486529189186280128556) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15638257865) (lf 1044933530847346724) (lf 15638257865) (lf 15638257865))) (node (node (lf 96217938911367) (lf 3318163) (lf 122057602613296) (lf 96217938911367)) (node (lf 61026184060943) (lf 17047289982) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893165199) (lf 8265096213702441074752) (lf 13893165199) (lf 13893165199)) (node (lf 2105583) (lf 76974940848136) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682651) (lf 1638595) (lf 8707908122574102265882) (lf 121506840682651)) (node (lf 1466519) (lf 9150611964845915668504) (lf 1466519) (lf 1466519)) (node (lf 16846151899) (lf 806229004821676040) (lf 16846151899) (lf 16846151899)) (node (lf 1121531563521933496) (lf 8781496930589865377800) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 123708011454623) (lf 1135014321366990912) (lf 8560289139485441769508) (lf 123708011454623)) (node (lf 106115557187765) (lf 9150449844055423057960) (lf 106115557187765) (lf 106115557187765)) (node (lf 8657838173) (lf 12616958003) (lf 8657838173) (lf 8657838173)) (node (lf 14167680482238152835136) (lf 7305649320498383061004) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 11208302727) (lf 3408183) (lf 8191246159524894654478) (lf 11208302727)) (node (lf 8560118005452542083208) (lf 138549740404776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8486466157489772093634) (lf 900825490267832366) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 893035) (lf 1044931878560006192) (lf 893035) (lf 893035))) (node (node (lf 14429642899) (lf 3211631) (lf 130855172161606) (lf 14429642899)) (node (lf 26941189365801) (lf 126459138850916) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 1135023667752697940) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 6936615357632695353352) (lf 2007251) (lf 2007251))) (node (node (lf 52229017165851) (lf 878307490654584856) (lf 8560081971703559094304) (lf 52229017165851)) (node (lf 8120639529) (lf 954873082634993692) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441811996) (lf 1112519958971924488) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2072701) (lf 9445777875628221857800) (lf 2072701) (lf 2072701))) (node (node (lf 1017911383462019235) (lf 1026943873429831776) (lf 8560280138883256778800) (lf 1017911383462019235)) (node (lf 139100905906333) (lf 9371954888128416448552) (lf 139100905906333) (lf 139100905906333)) (node (lf 7181492323) (lf 17180917811) (lf 7181492323) (lf 7181492323)) (node (lf 17249018049) (lf 8560136003903971360780) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 110511187370119) (lf 3178821) (lf 90170288537626) (lf 110511187370119)) (node (lf 7315234853) (lf 116559910174766) (lf 7315234853) (lf 7315234853)) (node (lf 1794253) (lf 8486529190285791756334) (lf 1794253) (lf 1794253)) (node (lf 15906726117) (lf 1044943977214443590) (lf 15906726117) (lf 15906726117))) (node (node (lf 1269787) (lf 3539321) (lf 140753461313646) (lf 1269787)) (node (lf 12953460909) (lf 8264916047727113371672) (lf 12953460909) (lf 12953460909)) (node (lf 122609976631495) (lf 9298122900026426048596) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131061) (lf 129751499767816) (lf 8121131061) (lf 8121131061))) (node (node (lf 87421577519247) (lf 1116979578335592478) (lf 8707854082677108604960) (lf 87421577519247)) (node (lf 8254873627) (lf 963880282023968798) (lf 8254873627) (lf 8254873627)) (node (lf 9298167940976408625308) (lf 1112510063635562508) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139104664395965) (lf 96766418878476) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125905424130181) (lf 1144052856904466556) (lf 8781695117560772362300) (lf 125905424130181)) (node (lf 12953575599) (lf 8264952087519248678956) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132901) (lf 1112516661644951578) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195149) (lf 8781650055176219508748) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 286725) (lf 3162383) (lf 8781713105571002810380) (lf 286725)) (node (lf 6641602578041397330052) (lf 95667712540696) (lf 9445723866517553774662) (lf 6641602578041397330052)) (node (lf 17114325179) (lf 7896044227642150830124) (lf 17114325179) (lf 17114325179)) (node (lf 1099005867797004452) (lf 1112519960179884058) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 110512261243017) (lf 3342661) (lf 122056126218266) (lf 110512261243017)) (node (lf 26941055082509) (lf 139649654702126) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925327) (lf 9371981913024715604014) (lf 1925327) (lf 1925327)) (node (lf 15906676909) (lf 1071965574978715718) (lf 15906676909) (lf 15906676909))) (node (node (lf 10404369013426501156891) (lf 3416479) (lf 8707583863400931000346) (lf 10404369013426501156891)) (node (lf 483379) (lf 900822190256504856) (lf 483379) (lf 483379)) (node (lf 1108007568553853078) (lf 9298185950421209350228) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852433461) (lf 8191047997842755108872) (lf 7852433461) (lf 7852433461))) (node (node (lf 7010483411371519295630) (lf 783720902490964012) (lf 8781650066171335786528) (lf 7010483411371519295630)) (node (lf 1126004373065261234) (lf 6420241649148895789096) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825498701855) (lf 1062947927746248716) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513899808129212) (lf 127552744914956) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597579) (lf 3277089) (lf 6493947546356924235790) (lf 1597579)) (node (lf 11745419399) (lf 13423050780) (lf 8781713149551467921500) (lf 11745419399)) (node (lf 141300197744801) (lf 8265096202707324796972) (lf 141300197744801) (lf 141300197744801)) (node (lf 1908841) (lf 1071955128343183392) (lf 1908841) (lf 1908841))) (node (node (lf 774704907278172292) (lf 3277145) (lf 103365099356196) (lf 774704907278172292)) (node (lf 130303739076749) (lf 126456722931776) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 8412670162993851039802) (lf 7449731143) (lf 7449731143)) (node (lf 17114718439) (lf 1062977067421630568) (lf 17114718439) (lf 17114718439))) (node (node (lf 51129505521691) (lf 11543863340) (lf 8707709964190497603610) (lf 51129505521691)) (node (lf 9002857885867424759972) (lf 8412670144302153367576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376104027) (lf 9150621013826612281444) (lf 6376104027) (lf 6376104027)) (node (lf 2089207) (lf 8781388844198808289288) (lf 2089207) (lf 2089207))) (node (node (lf 53330676293657) (lf 1135014320561684532) (lf 8707709969688055742500) (lf 53330676293657)) (node (lf 35738221977629) (lf 6862999535715749363752) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161194654) (lf 1062947927880466446) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841401) (lf 6493974566855176880140) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1105927) (lf 3211569) (lf 7305703364793423233038) (lf 1105927)) (node (lf 128104447402121) (lf 94569274638376) (lf 128104447402121) (lf 128104447402121)) (node (lf 1859779) (lf 9371981911925203976236) (lf 1859779) (lf 1859779)) (node (lf 15638241449) (lf 1153011673151234084) (lf 15638241449) (lf 15638241449))) (node (node (lf 7600842271574514024582) (lf 3408231) (lf 108864268189756) (lf 7600842271574514024582)) (node (lf 105015240155279) (lf 138552693194836) (lf 105015240155279) (lf 105015240155279)) (node (lf 1843407) (lf 9371954901322555981888) (lf 1843407) (lf 1843407)) (node (lf 2105581) (lf 7305541231908302716936) (lf 2105581) (lf 2105581))) (node (node (lf 121506840682637) (lf 15033524320) (lf 6936714450018637217824) (lf 121506840682637)) (node (lf 2023591) (lf 7084324429206577840156) (lf 2023591) (lf 2023591)) (node (lf 1810525) (lf 806241099449761800) (lf 1810525) (lf 1810525)) (node (lf 8523833435) (lf 8191345235418162102280) (lf 8523833435) (lf 8523833435))) (node (node (lf 864779649745649816) (lf 123158725681248) (lf 9445777891021384646692) (lf 864779649745649816)) (node (lf 139100906021037) (lf 1035937876733116456) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345490653) (lf 13288529990) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304359002305) (lf 8781388846397831544844) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13355901063) (lf 3506491) (lf 8781641049076476379150) (lf 13355901063)) (node (lf 1342130966160048162) (lf 105564659515436) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 15638012103) (lf 954873083842953262) (lf 15638012103) (lf 15638012103)) (node (lf 15906726115) (lf 1071955129416925232) (lf 15906726115) (lf 15906726115))) (node (node (lf 1677910025) (lf 3342703) (lf 130856648556636) (lf 1677910025)) (node (lf 1369129474381430828) (lf 139654620758136) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 761941) (lf 1144031966519083094) (lf 761941) (lf 761941)) (node (lf 2023603) (lf 8781289765007005958152) (lf 2023603) (lf 2023603))) (node (node (lf 52231030431759) (lf 1026927927625547800) (lf 8560136014899087638560) (lf 52231030431759)) (node (lf 16711622837) (lf 9298113862040845713436) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 16577036300) (lf 139103322218709) (lf 139103322218709)) (node (lf 68726792364093) (lf 6493893502061884063756) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88255274378863047984037892) (lf 1135030264486920288) (lf 8781650074967428808752) (lf 88255274378863047984037892)) (node (lf 9298010295745849426076) (lf 9371981909726180720680) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15772442787) (lf 738675004706947098) (lf 15772442787) (lf 15772442787)) (node (lf 3227907) (lf 8560181039900245147660) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1161947396767268868) (lf 3293455) (lf 87970459942926) (lf 1161947396767268868)) (node (lf 8412526040113556504708) (lf 13423018008) (lf 8781695123058330501190) (lf 8412526040113556504708)) (node (lf 1581121) (lf 9297996777246626889772) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 846764694902824992) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7379454317793297612932) (lf 3260743) (lf 140747824168986) (lf 7379454317793297612932)) (node (lf 59926672416781) (lf 117659824472116) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925339) (lf 9150449850652492824628) (lf 1925339) (lf 1925339)) (node (lf 1957999) (lf 1044956071842349148) (lf 1957999) (lf 1957999))) (node (node (lf 102815008792731) (lf 3359103) (lf 7305649328194964455450) (lf 102815008792731)) (node (lf 1532083) (lf 900825488791437336) (lf 1532083) (lf 1532083)) (node (lf 8120967255) (lf 8486511197877514797142) (lf 8120967255) (lf 8120967255)) (node (lf 16712114357) (lf 9445426594857286320136) (lf 16712114357) (lf 16712114357))) (node (node (lf 8191210140627843072142) (lf 837765197531136046) (lf 8781713116566119088160) (lf 8191210140627843072142)) (node (lf 1548349) (lf 8486276985408123666472) (lf 1548349) (lf 1548349)) (node (lf 105785658228184424664121374) (lf 1153057303689166860) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 115457138711704186634747966) (lf 5903651734897633214476) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 6493974567954688507918) (lf 7158066364012550996100)) (node (lf 1384489) (lf 136349911810076) (lf 8781695136252470034526) (lf 1384489)) (node (lf 141300197728417) (lf 8412679162496524402732) (lf 141300197728417) (lf 141300197728417)) (node (lf 66527500738601) (lf 792723697793630244) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7527046286980775231620) (lf 3277149) (lf 127554355527716) (lf 7527046286980775231620)) (node (lf 1062946280693858444) (lf 14228717652) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731087) (lf 9298185936127558189114) (lf 7449731087) (lf 7449731087)) (node (lf 140203773485287) (lf 1071986465699643500) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 33537319477261) (lf 12080734260) (lf 9445624763136495632410) (lf 33537319477261)) (node (lf 93696104730989123072213014) (lf 8265105198911463276568) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255168603) (lf 135800021213210) (lf 8255168603) (lf 8255168603)) (node (lf 8121131113) (lf 8191147077034557440008) (lf 8121131113) (lf 8121131113))) (node (node (lf 10625756967207516225560) (lf 109964250579008) (lf 8707755005684329529380) (lf 10625756967207516225560)) (node (lf 68723839311901) (lf 900822191330246696) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 10738393120) (lf 1843297) (lf 1843297)) (node (lf 70927023808577) (lf 8191075021639542636556) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1543626759) (lf 3375413) (lf 8707655914397899292686) (lf 1543626759)) (node (lf 101716168319113) (lf 13423149096) (lf 101716168319113) (lf 101716168319113)) (node (lf 178127595274244) (lf 900818893197967406) (lf 178127595274244) (lf 178127595274244)) (node (lf 16712016041) (lf 1112497971423395888) (lf 16712016041) (lf 16712016041))) (node (node (lf 2080579607) (lf 3178861) (lf 129754989428796) (lf 2080579607)) (node (lf 855780697969049742) (lf 136353804124246) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 123159128408264) (lf 9372062987713613070400) (lf 123159128408264) (lf 123159128408264)) (node (lf 1908913) (lf 8707493781512778776584) (lf 1908913) (lf 1908913))) (node (node (lf 990879889489084556) (lf 15436636262) (lf 8560027928508030550048) (lf 990879889489084556)) (node (lf 3825639465) (lf 7822230220953321111580) (lf 3825639465) (lf 3825639465)) (node (lf 53332555767837) (lf 990890333439754248) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599003) (lf 9445723832432693313544) (lf 16980599003) (lf 16980599003))) (node (node (lf 1008911880453062808) (lf 1008922877850550356) (lf 8707709976285125509168) (lf 1008911880453062808)) (node (lf 139101174472885) (lf 8412670153098246389800) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345490593) (lf 15570231400) (lf 141302345490593) (lf 141302345490593)) (node (lf 17249050873) (lf 8117360102938608271372) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9740061028098481635332) (lf 3309885) (lf 8707908115977032499214) (lf 9740061028098481635332)) (node (lf 1417261) (lf 123156845821996) (lf 1417261) (lf 1417261)) (node (lf 127556839325832) (lf 1117002670428586030) (lf 127556839325832) (lf 127556839325832)) (node (lf 1941613) (lf 999902477677985843) (lf 1941613) (lf 1941613))) (node (node (lf 101715631349897) (lf 3473779) (lf 130856782774366) (lf 101715631349897)) (node (lf 106114751783085) (lf 8412426949922274918424) (lf 106114751783085) (lf 106114751783085)) (node (lf 14765695186) (lf 1035953272043389028) (lf 14765695186) (lf 14765695186)) (node (lf 1859795) (lf 90169080578056) (lf 1859795) (lf 1859795))) (node (node (lf 105014166282395) (lf 837755301926486044) (lf 8191246169420499304480) (lf 105014166282395)) (node (lf 12416524441) (lf 7822176178857304195102) (lf 12416524441) (lf 12416524441)) (node (lf 139103053717661) (lf 806234502648332300) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067180221) (lf 8190993956846249820172) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 125905424130211) (lf 1135032463510175844) (lf 8781713125362212110384) (lf 125905424130211)) (node (lf 4362592303) (lf 900815594528817196) (lf 4362592303) (lf 4362592303)) (node (lf 7315726437) (lf 846761396367941658) (lf 7315726437) (lf 7315726437)) (node (lf 3383707) (lf 8191345237617185357836) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 3277083) (lf 108861181181966) (lf 1335429)) (node (lf 6912548903) (lf 125354526933016) (lf 9445804931310846591046) (lf 6912548903)) (node (lf 70922862567457) (lf 9150449846254446313516) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108608643271) (lf 990879886938439712) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1171595) (lf 3195211) (lf 108862389141536) (lf 1171595)) (node (lf 59927477723149) (lf 123157785346106) (lf 59927477723149) (lf 59927477723149)) (node (lf 1810637) (lf 7896161325630509187124) (lf 1810637) (lf 1810637)) (node (lf 13503584176538450182222) (lf 1071977669606621276) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 6862900449933387776138) (lf 3211649) (lf 6936768489915630878746) (lf 6862900449933387776138)) (node (lf 11363464596172608782372) (lf 954873082366558232) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 6510256153) (lf 9150612004428334268512) (lf 6510256153) (lf 6510256153)) (node (lf 16443547861) (lf 8707583853505326350344) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342749213) (lf 963877534318641198) (lf 7305703376888051138596) (lf 35736342749213)) (node (lf 68723839311931) (lf 6641611585233067819048) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862871) (lf 806232303759261710) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358756543) (lf 7305604284502109274124) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 73733) (lf 3522857) (lf 9445453619753585475598) (lf 73733)) (node (lf 57727112224777) (lf 105563719991326) (lf 9445795942803289505896) (lf 57727112224777)) (node (lf 7121298999747529801888) (lf 9150593961442522431532) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1621361843598295080) (lf 891811143516471332) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 1216014783430647814) (lf 3211615) (lf 103365904662576) (lf 1216014783430647814)) (node (lf 1433647) (lf 15436677222) (lf 1433647) (lf 1433647)) (node (lf 1695887) (lf 1035937878343729216) (lf 1695887) (lf 1695887)) (node (lf 1958125) (lf 1153052358504087662) (lf 1958125) (lf 1958125))) (node (node (lf 10478164998020239958042) (lf 12886040640) (lf 8560289133987883630618) (lf 10478164998020239958042)) (node (lf 1515671) (lf 9150593950447406153752) (lf 1515671) (lf 1515671)) (node (lf 16846135515) (lf 806222407751811080) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315284712) (lf 7305757404690416893960) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 123705863954589) (lf 1116998270033264704) (lf 8707854084876131860516) (lf 123705863954589)) (node (lf 95507501207548606221221916) (lf 900825489865179176) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8657838175) (lf 12013928496) (lf 8657838175) (lf 8657838175)) (node (lf 70926889394241) (lf 9445453618654073847820) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4765048839) (lf 3506485) (lf 8560136005003482988558) (lf 4765048839)) (node (lf 6789194545579406164104) (lf 125355600674856) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1468229558850871302) (lf 7822257252446690033710) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1925227) (lf 1112511165563125808) (lf 1925227) (lf 1925227))) (node (node (lf 10268893319) (lf 3309933) (lf 122059079008326) (lf 10268893319)) (node (lf 8781505959783715618958) (lf 136354475212896) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698586323) (lf 1026937276695609428) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 5682236760618164142088) (lf 2023669) (lf 2023669))) (node (node (lf 990895282853224588) (lf 16913031292) (lf 7305703374689027883040) (lf 990895282853224588)) (node (lf 4362543129) (lf 9371783744745506291740) (lf 4362543129) (lf 4362543129)) (node (lf 12839366271999406669852) (lf 1112516660436992008) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816699) (lf 9445732839631948070920) (lf 17114816699) (lf 17114816699))) (node (node (lf 811043) (lf 1026938375871692886) (lf 8707755012281399296048) (lf 811043)) (node (lf 103915996946589) (lf 8412724196293774934056) (lf 103915996946589) (lf 103915996946589)) (node (lf 17248821409) (lf 16577822828) (lf 17248821409) (lf 17248821409)) (node (lf 17249050817) (lf 9445525676248111906828) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1188972293469052934) (lf 3440961) (lf 9445795893325266255886) (lf 1188972293469052934)) (node (lf 7315267629) (lf 139649520484396) (lf 7315267629) (lf 7315267629)) (node (lf 181426532859982) (lf 9150593962542034059310) (lf 181426532859982) (lf 181426532859982)) (node (lf 1639378441399517228) (lf 990900775847247923) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 101165338640520) (lf 3408249) (lf 140753058660456) (lf 101165338640520)) (node (lf 12953460911) (lf 900814493674995736) (lf 12953460911) (lf 12953460911)) (node (lf 1761367) (lf 8265105231896812109908) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 120955406614536) (lf 2007157) (lf 2007157))) (node (node (lf 105014166282383) (lf 783713205909569566) (lf 9445624766435030515744) (lf 105014166282383)) (node (lf 1531963) (lf 9371720695450234617886) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344028) (lf 891811141905858572) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224522429) (lf 84671790792716) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 95119098552453) (lf 1135043458626453624) (lf 8707854098070271393852) (lf 95119098552453)) (node (lf 4228243487) (lf 9297942734051098345516) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 999897533902471194) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 9445723834631716569100) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 129751902421006) (lf 1335431)) (node (lf 11342766215) (lf 86871887822876) (lf 9445732885811436437596) (lf 11342766215)) (node (lf 96718788228421268288241712) (lf 1035937877001551916) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076870068535266394278) (lf 1062937480237834272) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 147337511018500) (lf 3342667) (lf 129753110380576) (lf 147337511018500)) (node (lf 103915728511117) (lf 116561118134336) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832738445) (lf 9150449853951027707962) (lf 14832738445) (lf 14832738445)) (node (lf 110621361574202983892762670) (lf 1062971569863491678) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 8043618172539877081226) (lf 10470121500) (lf 8560081968405024210970) (lf 8043618172539877081226)) (node (lf 103916265447589) (lf 1117002668952191000) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549291054145634328) (lf 9371981940512506298464) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1040503) (lf 7305649318299359805448) (lf 1040503) (lf 1040503))) (node (node (lf 53330676293663) (lf 1116988374428614702) (lf 8781442902787499622436) (lf 53330676293663)) (node (lf 33539064438813) (lf 8486285992607378423848) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699612319) (lf 846775145766289422) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445881521099733975230) (lf 8707556834106585333772) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9463472261) (lf 3260715) (lf 8117306060842591354894) (lf 9463472261)) (node (lf 89464347790445215167578120) (lf 123155906297886) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 9445602264933327044768) (lf 9150611975841031946284) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15638257833) (lf 1062947929356861476) (lf 15638257833) (lf 15638257833))) (node (node (lf 783713206178758790) (lf 3342687) (lf 127555160834096) (lf 783713206178758790)) (node (lf 7449468943) (lf 117661971955796) (lf 7449468943) (lf 7449468943)) (node (lf 16040845519) (lf 8412670166292385923136) (lf 16040845519) (lf 16040845519)) (node (lf 1958065) (lf 5682227753418909384712) (lf 1958065) (lf 1958065))) (node (node (lf 103914386186381) (lf 14228217940) (lf 9445777885523826507802) (lf 103914386186381)) (node (lf 1564839) (lf 9372080980121890029592) (lf 1564839) (lf 1564839)) (node (lf 14967070875) (lf 806232303356608520) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410315186360) (lf 8191246156226359771144) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 106113677893785) (lf 1144019867797536832) (lf 8707863092075386617892) (lf 106113677893785)) (node (lf 106115557187757) (lf 9298023796645367906344) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510321697) (lf 12617932860) (lf 6510321697) (lf 6510321697)) (node (lf 14167680481138641207360) (lf 8117306059743079727116) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 8707754993589701623822) (lf 13355786375)) (node (lf 8560118009301034123400) (lf 139649252048936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7896134315035445444742) (lf 8412580084404233699374) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960547) (lf 1112516663121346608) (lf 7449960547) (lf 7449960547))) (node (node (lf 10671546503) (lf 3244399) (lf 140750776959046) (lf 10671546503)) (node (lf 35737416622121) (lf 136354743648356) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569875) (lf 1144030867007455316) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 8117206978352254140424) (lf 2007219) (lf 2007219))) (node (node (lf 34636831121423) (lf 109964250251288) (lf 8707655924293503942688) (lf 34636831121423)) (node (lf 8120639513) (lf 8265096193911231774748) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218715) (lf 1153019920025387016) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732019261) (lf 8781713103371979554824) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1351717) (lf 1035951072684589152) (lf 8707854091473201627184) (lf 1351717)) (node (lf 7084401006900703232156) (lf 9150611973642008690728) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504023779) (lf 17181335680) (lf 15504023779) (lf 15504023779)) (node (lf 141303956119745) (lf 8707709956493916209164) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 110512261111943) (lf 3195205) (lf 96767358402586) (lf 110512261111943)) (node (lf 4094009357) (lf 123156980039726) (lf 4094009357) (lf 4094009357)) (node (lf 1925325) (lf 9150611976940543574062) (lf 1925325) (lf 1925325)) (node (lf 16980484331) (lf 1044943973187911750) (lf 16980484331) (lf 16980484331))) (node (node (lf 32437673631771) (lf 3187075) (lf 6493974574551758274586) (lf 32437673631771)) (node (lf 12953460905) (lf 8412490000317058220056) (lf 12953460905) (lf 12953460905)) (node (lf 122609976533143) (lf 9371909876321398472788) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566549) (lf 130851011411976) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014032031887) (lf 1134993976845107230) (lf 8781641058972081029152) (lf 105014032031887)) (node (lf 94905178124558541550665754) (lf 1008916278297755678) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 999897532962947084) (lf 1826911) (lf 1826911)) (node (lf 139104127525053) (lf 103363488743436) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 99517413499013) (lf 85772107743256) (lf 8191345269503022563398) (lf 99517413499013)) (node (lf 12953575583) (lf 9150395803058917769260) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079461) (lf 1062947928685772826) (lf 134706081079461) (lf 134706081079461)) (node (lf 3244301) (lf 9445732841830971326476) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155655) (lf 3211535) (lf 9445795892225754628108) (lf 155655)) (node (lf 8412526040113757855906) (lf 98966247473176) (lf 8560289158177139441734) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 8264979109117012951084) (lf 12819226783) (lf 12819226783)) (node (lf 1099008066820260004) (lf 1153006175592538138) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 756688309476966532) (lf 3162439) (lf 127553684439066) (lf 756688309476966532)) (node (lf 59926672416805) (lf 102266661453876) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695883) (lf 9298276001523035996206) (lf 1695883) (lf 1695883)) (node (lf 16980484301) (lf 1153030368271532102) (lf 16980484301) (lf 16980484301))) (node (node (lf 10404369013426366930962) (lf 3441021) (lf 9445453626350655242266) (lf 10404369013426366930962)) (node (lf 417827) (lf 7822257240352062128152) (lf 417827) (lf 417827)) (node (lf 6510272597) (lf 9371972926716181774420) (lf 6510272597) (lf 6510272597)) (node (lf 16980582645) (lf 8559982879317617229832) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191075032088930599054) (lf 837764098019508268) (lf 8707908125872637149216) (lf 8191075032088930599054)) (node (lf 9224227824150620029082) (lf 900814494748737576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364418591) (lf 1071955127001006092) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872510601273245884) (lf 129751768203276) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1335443) (lf 3178789) (lf 8707556835206096961550) (lf 1335443)) (node (lf 15503581351) (lf 116558702215196) (lf 9445795936206219739228) (lf 15503581351)) (node (lf 106115557171361) (lf 8412670155297269645356) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500755045) (lf 1112519960582537248) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918820095354028164) (lf 3178845) (lf 108862657576996) (lf 918820095354028164)) (node (lf 130304812884109) (lf 136352327729216) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302181903) (lf 9150539925943575281722) (lf 5302181903) (lf 5302181903)) (node (lf 16040911023) (lf 1071984266676387944) (lf 16040911023) (lf 16040911023))) (node (node (lf 33537051025421) (lf 13087637548) (lf 8191246166121964421146) (lf 33537051025421)) (node (lf 1098981675520925874) (lf 9150539907251877609496) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8255152219) (lf 9298276031209849946212) (lf 8255152219) (lf 8255152219)) (node (lf 2023655) (lf 9445471630853560107016) (lf 2023655) (lf 2023655))) (node (node (lf 10625612834976808796184) (lf 864793392365174842) (lf 8781496945983028166692) (lf 10625612834976808796184)) (node (lf 68723839311925) (lf 7084360464600666636328) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161129118) (lf 1071955127135223822) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023841377) (lf 6936696424625011425292) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1006706695) (lf 3244337) (lf 8117360104038119899150) (lf 1006706695)) (node (lf 101716705222821) (lf 95668786282536) (lf 101716705222821) (lf 101716705222821)) (node (lf 21744091220) (lf 9372062976718496792620) (lf 21744091220) (lf 21744091220)) (node (lf 136904835899593) (lf 846773490995847216) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403111059) (lf 3424615) (lf 120958896275516) (lf 10403111059)) (node (lf 131403519221903) (lf 139652204838996) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679561) (lf 9298185939426093072448) (lf 1679561) (lf 1679561)) (node (lf 1941681) (lf 8117197971152999383048) (lf 1941681) (lf 1941681))) (node (node (lf 121508719763613) (lf 15033983072) (lf 7305649331493499338784) (lf 121508719763613)) (node (lf 2023575) (lf 9297933718055750565916) (lf 2023575) (lf 2023575)) (node (lf 68725718605909) (lf 846775145363636232) (lf 68725718605909) (lf 68725718605909)) (node (lf 8523833403) (lf 8560280116893024223240) (lf 8523833403) (lf 8523833403))) (node (node (lf 1008894837821505688) (lf 136352865214584) (lf 9445795905419894161444) (lf 1008894837821505688)) (node (lf 139100906021021) (lf 1117002670025932840) (lf 139100906021021) (lf 139100906021021)) (node (lf 123710025212065) (lf 16577691740) (lf 123710025212065) (lf 123710025212065)) (node (lf 17249067257) (lf 9445471633052583362572) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 13356032135) (lf 3522875) (lf 9445723835731228196878) (lf 13356032135)) (node (lf 1342130966965370924) (lf 13423181868) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 13490512009) (lf 1008916279371497518) (lf 13490512009) (lf 13490512009)) (node (lf 16846266603) (lf 1153018270220443696) (lf 16846266603) (lf 16846266603))) (node (node (lf 2214797321) (lf 3482023) (lf 140752253354076) (lf 2214797321)) (node (lf 1369129474381430824) (lf 139654889193596) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 958549) (lf 1035951073020133472) (lf 958549) (lf 958549)) (node (lf 2056419) (lf 9445372551661757775880) (lf 2056419) (lf 2056419))) (node (node (lf 86441664369572614550798358) (lf 1035935126880305176) (lf 8707709967489032486944) (lf 86441664369572614550798358)) (node (lf 12953526441) (lf 9150593952646429409308) (lf 12953526441) (lf 12953526441)) (node (lf 123709890928797) (lf 806229005090111500) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658419772) (lf 6936615359831718608908) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88255274414891845003001860) (lf 1144037459983581280) (lf 9445732861622180626480) (lf 88255274414891845003001860)) (node (lf 9298023808193998979228) (lf 9298275998224501112872) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8634112179769926238370) (lf 806234503587856410) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3252619) (lf 8707754992490189996044) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 3326223) (lf 90169483231246) (lf 1106053)) (node (lf 8412526040113757855876) (lf 116558433779736) (lf 9445777909713082318918) (lf 8412526040113757855876)) (node (lf 35738356162593) (lf 900825490133614636) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616103) (lf 891811143248035872) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 900812294652502150) (lf 3293511) (lf 90170691190816) (lf 900812294652502150)) (node (lf 33538124849165) (lf 138550545711156) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794187) (lf 9298023803242437673012) (lf 1794187) (lf 1794187)) (node (lf 69826438324327) (lf 1044956067815817308) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 120407194837147) (lf 3383707) (lf 8191093043734633545754) (lf 120407194837147)) (node (lf 1466531) (lf 7822284261949826400280) (lf 1466531) (lf 1466531)) (node (lf 6510272537) (lf 9150593984532266614870) (lf 6510272537) (lf 6510272537)) (node (lf 16980549861) (lf 6051252706886319079432) (lf 16980549861) (lf 16980549861))) (node (node (lf 8191210140077751713934) (lf 864786795295408174) (lf 9445795903220870905888) (lf 8191210140077751713934)) (node (lf 35738222026805) (lf 9150359772062875484200) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424395685918) (lf 9529876494) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 115457138711704186634616894) (lf 6051225687487578062860) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1089541) (lf 3375401) (lf 6936696425724523053070) (lf 1089541)) (node (lf 26940786663433) (lf 138548935098396) (lf 8781713150650979549278) (lf 26940786663433)) (node (lf 106115288670369) (lf 9371909854331165917228) (lf 106115288670369) (lf 106115288670369)) (node (lf 1621361843598311524) (lf 806241101328810020) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1171471) (lf 3293533) (lf 129753378816036) (lf 1171471)) (node (lf 1062952877965025420) (lf 14362935382) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695943) (lf 954873085050912832) (lf 1695943) (lf 1695943)) (node (lf 131407411994799) (lf 1112519965682810988) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 51129505521677) (lf 13087703092) (lf 8560280126788628873242) (lf 51129505521677)) (node (lf 1515699) (lf 9150548914451132366872) (lf 1515699) (lf 1515699)) (node (lf 6376087579) (lf 135802302988339) (lf 6376087579) (lf 6376087579)) (node (lf 8658034793) (lf 8560081958509419560968) (lf 8658034793) (lf 8658034793))) (node (node (lf 10625756967207516209176) (lf 954870336271843392) (lf 8781541981979301953572) (lf 10625756967207516209176)) (node (lf 33538661785629) (lf 7822257249148155150376) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510338141) (lf 11006271524) (lf 6510338141) (lf 6510338141)) (node (lf 70927023611969) (lf 8560009903114404757516) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2617368583) (lf 3391797) (lf 8781442890692871716878) (lf 2617368583)) (node (lf 128104447385737) (lf 116559507521576) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630279) (lf 9150395804158429397038) (lf 1630279) (lf 1630279)) (node (lf 15638012073) (lf 990888681219186736) (lf 15638012073) (lf 15638012073))) (node (node (lf 2080563219) (lf 3195245) (lf 130854501072956) (lf 2080563219)) (node (lf 1071961176731410598) (lf 138552827412566) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5839167571) (lf 9372081002112122585152) (lf 5839167571) (lf 5839167571)) (node (lf 2105521) (lf 8781280757807751200776) (lf 2105521) (lf 2105521))) (node (node (lf 990895282853224602) (lf 16644137080) (lf 8707601881097975398432) (lf 990895282853224602)) (node (lf 3825639449) (lf 7084387479601361141788) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057693) (lf 990866692798906376) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 8560289124092278980616) (lf 16980598971) (lf 16980598971))) (node (node (lf 1335331) (lf 1026937276360065108) (lf 8117459201921619902512) (lf 1335331)) (node (lf 106115557073053) (lf 9150539916047970631720) (lf 106115557073053) (lf 106115557073053)) (node (lf 17248821469) (lf 16577790056) (lf 17248821469) (lf 17248821469)) (node (lf 141304224751841) (lf 8191147079233580695564) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1188963496369373188) (lf 3350935) (lf 8781695092272004923406) (lf 1188963496369373188)) (node (lf 3288703013) (lf 125355869110316) (lf 3288703013) (lf 3288703013)) (node (lf 745551) (lf 1135017068938100782) (lf 745551) (lf 745551)) (node (lf 68726792429613) (lf 1044938479656304700) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 828750302635278472) (lf 3539315) (lf 140752387571806) (lf 828750302635278472)) (node (lf 11879702701) (lf 6346436649659320827928) (lf 11879702701) (lf 11879702701)) (node (lf 16376307922) (lf 1117018065336205412) (lf 16376307922) (lf 16376307922)) (node (lf 1859763) (lf 96766150443016) (lf 1859763) (lf 1859763))) (node (node (lf 122606352326811) (lf 864776899690758172) (lf 8560181050895361425440) (lf 122606352326811)) (node (lf 16711622825) (lf 8264898036627138740254) (lf 16711622825) (lf 16711622825)) (node (lf 139103053652125) (lf 806241099718197260) (lf 139103053652125) (lf 139103053652125)) (node (lf 139105067049149) (lf 8559928838321111941132) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 99517413499043) (lf 1117019164512288870) (lf 8117459208518689669180) (lf 99517413499043)) (node (lf 8523358271) (lf 8264925065921484406828) (lf 8523358271) (lf 8523358271)) (node (lf 59930430971941) (lf 891811142845382682) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178761) (lf 8560280119092047478796) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3326235) (lf 120955809267726) (lf 1597573)) (node (lf 6912598055) (lf 136349643374616) (lf 8560289170271767347292) (lf 6912598055)) (node (lf 35737953509409) (lf 9298023798844391161900) (lf 35737953509409) (lf 35737953509409)) (node (lf 131407277777095) (lf 1112510064977739808) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1269899) (lf 3244363) (lf 120957017227296) (lf 1269899)) (node (lf 103915728511141) (lf 136351925076026) (lf 103915728511141) (lf 103915728511141)) (node (lf 1941709) (lf 9298185932829023305780) (lf 1941709) (lf 1941709)) (node (lf 13503516619794991923246) (lf 1044957171353976926) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 8043492070650799079562) (lf 3309953) (lf 7305703371390492999706) (lf 8043492070650799079562)) (node (lf 93091568025198314593337380) (lf 963880281621315608) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120868889) (lf 9298185957018279116896) (lf 8120868889) (lf 8120868889)) (node (lf 16443547829) (lf 9445453616455050592264) (lf 16443547829) (lf 16443547829))) (node (node (lf 53328528793629) (lf 1008913530592428078) (lf 8117360116132747804708) (lf 53328528793629)) (node (lf 33539064504365) (lf 7084333443002902364200) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025162911) (lf 1112477078420455438) (lf 123710025162911) (lf 123710025162911)) (node (lf 140203773386943) (lf 8117261023746805940236) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 6493992582353198022670) (lf 2483134469)) (node (lf 57727649128457) (lf 13423067166) (lf 9445804950002544263272) (lf 57727649128457)) (node (lf 9445602264933595545776) (lf 9298167914032467279916) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638257893) (lf 1112497970618089508) (lf 15638257893) (lf 15638257893))) (node (node (lf 1216014783430770703) (lf 3244383) (lf 108863462883376) (lf 1216014783430770703)) (node (lf 3288719375) (lf 16644636792) (lf 3288719375) (lf 3288719375)) (node (lf 14966972615) (lf 1117002671636545600) (lf 14966972615) (lf 14966972615)) (node (lf 16040960177) (lf 1153057310265835630) (lf 16040960177) (lf 16040960177))) (node (node (lf 88521223397517) (lf 13087801408) (lf 8707863086577828479002) (lf 88521223397517)) (node (lf 1564851) (lf 9298167903037351002136) (lf 1564851) (lf 1564851)) (node (lf 14832853147) (lf 9127223304) (lf 14832853147) (lf 14832853147)) (node (lf 9445854497302812360888) (lf 8117414143935113560072) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 106113677910169) (lf 1116999922857476160) (lf 8781641061171104284708) (lf 106113677910169)) (node (lf 95509714830349899919687708) (lf 8265006128515753967656) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 6510338081) (lf 11812134960) (lf 6510338081) (lf 6510338081)) (node (lf 70926620958785) (lf 6493992581253686394892) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9597689991) (lf 3522869) (lf 8781496933888400261134) (lf 9597689991)) (node (lf 8560118009301034123428) (lf 126455112319016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 118210990497927) (lf 9150422825756193669166) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 1044931877552939056) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429659287) (lf 3342701) (lf 127556637229126) (lf 14429659287)) (node (lf 1071961176664227982) (lf 138553498501216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916691) (lf 1035944475950366804) (lf 14295916691) (lf 14295916691)) (node (lf 2056437) (lf 6051171642093026263048) (lf 2056437) (lf 2056437))) (node (node (lf 1302559) (lf 17046790270) (lf 8117360113933724549152) (lf 1302559)) (node (lf 8120705081) (lf 900825489059872796) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861148) (lf 1062947927477813256) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846250171) (lf 8707908112678497615880) (lf 16846250171) (lf 16846250171))) (node (node (lf 11208532131) (lf 1035945575126450262) (lf 8781541988576371720240) (lf 11208532131)) (node (lf 139100905971885) (lf 9150593959243499175976) (lf 139100905971885) (lf 139100905971885)) (node (lf 1153045214564941984) (lf 15972810803) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224555201) (lf 7305757406889440149516) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1188972293469052932) (lf 3522881) (lf 9445804900524521013262) (lf 1188972293469052932)) (node (lf 4094009381) (lf 105564793733166) (lf 4094009381) (lf 4094009381)) (node (lf 1695949) (lf 9298167915131978907694) (lf 1695949) (lf 1695949)) (node (lf 13429788191944845590572) (lf 990900777659367494) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 828750302635278472) (lf 3424633) (lf 130857722298476) (lf 828750302635278472)) (node (lf 106114751766697) (lf 7822194189957278826520) (lf 106114751766697) (lf 106114751766697)) (node (lf 6376054867) (lf 8412679184486756958292) (lf 6376054867) (lf 6376054867)) (node (lf 8389599349) (lf 122054918258696) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606352326799) (lf 864777999202385950) (lf 8191345248612301635616) (lf 122606352326799)) (node (lf 4094124059) (lf 9371729702649489375262) (lf 4094124059) (lf 4094124059)) (node (lf 9298167940976811278492) (lf 1112497969007476748) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139104664527069) (lf 87970325725196) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125905692598437) (lf 1144050654123114616) (lf 8781641074365243818044) (lf 125905692598437)) (node (lf 8523341855) (lf 6862999537914772619308) (lf 8523341855) (lf 8523341855)) (node (lf 107598678076773038304280612) (lf 1112511164086730778) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326217) (lf 8560289126291302236172) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3490079) (lf 130851414065166) (lf 1597575)) (node (lf 15503532199) (lf 92369446043676) (lf 8707908158857985982556) (lf 15503532199)) (node (lf 96718788228421268288241696) (lf 1117002670294368300) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076843046387410583718) (lf 1062947929088426016) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 147337511141389) (lf 3162451) (lf 130852622024736) (lf 147337511141389)) (node (lf 130304007577741) (lf 117660629778496) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480269) (lf 9298023806540972556346) (lf 15906480269) (lf 15906480269)) (node (lf 16040943847) (lf 1112518865231642718) (lf 16040943847) (lf 16040943847))) (node (node (lf 1286173) (lf 13087506460) (lf 8707655920994969059354) (lf 1286173)) (node (lf 134702859493557) (lf 1144024266716463128) (lf 134702859493557) (lf 134702859493557)) (node (lf 1549304248956272664) (lf 9298276029010826690656) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 974951) (lf 8117306057544056471560) (lf 974951) (lf 974951))) (node (node (lf 35736342732825) (lf 1116999921649516590) (lf 7305757420083579682852) (lf 35736342732825)) (node (lf 68723570860077) (lf 9150368779262130241576) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579551) (lf 891811142040076302) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881518900173848766) (lf 8781343810401557757964) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11074084997) (lf 3309867) (lf 8560027918612425900046) (lf 11074084997)) (node (lf 89464347826474012186542088) (lf 136350046027806) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9445602263833815416992) (lf 9298185928430976794668) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 136904835915977) (lf 1071955128611618852) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927828394254614662) (lf 3514795) (lf 129754184122416) (lf 927828394254614662)) (node (lf 61026049777679) (lf 123159530176596) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966972559) (lf 8412724209487914467392) (lf 14966972559) (lf 14966972559)) (node (lf 17248919785) (lf 6051162634893771505672) (lf 17248919785) (lf 17248919785))) (node (node (lf 121506572230797) (lf 14228676692) (lf 8781713113267584204826) (lf 121506572230797)) (node (lf 1564823) (lf 7822176177757792567324) (lf 1564823) (lf 1564823)) (node (lf 14698569883) (lf 738665109102297096) (lf 14698569883) (lf 14698569883)) (node (lf 8523849851) (lf 8560181037701221892104) (lf 8523849851) (lf 8523849851))) (node (node (lf 123705863938201) (lf 1144021520621748288) (lf 8781650068370359042084) (lf 123705863938201)) (node (lf 106115557187741) (lf 9371810772940340330536) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010313249) (lf 16577429564) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304359002361) (lf 8191093036038052151308) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 10134610055) (lf 3473719) (lf 8191345238716696985614) (lf 10134610055)) (node (lf 8560118009301034107016) (lf 95669054717996) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8486430125394151096454) (lf 8486367060699206123566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255299691) (lf 1062947930162167856) (lf 8255299691) (lf 8255299691))) (node (node (lf 14429708439) (lf 3260783) (lf 122060555403356) (lf 14429708439)) (node (lf 35737416605737) (lf 139653278580836) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 1008923977697722454) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 8190993954647226564616) (lf 2056439) (lf 2056439))) (node (node (lf 52229017165839) (lf 954870333587488792) (lf 8781442900588476366880) (lf 52229017165839)) (node (lf 12953526453) (lf 8412670146501176623132) (lf 12953526453) (lf 12953526453)) (node (lf 123709890977949) (lf 1153057303420731400) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889492573) (lf 9445795890026731372552) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 55528357437477) (lf 1117015862219309152) (lf 8781641067768174051376) (lf 55528357437477)) (node (lf 9298023808194401697964) (lf 9371972902526925963304) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772459235) (lf 17180917879) (lf 15772459235) (lf 15772459235)) (node (lf 17248821441) (lf 8781496932788888633356) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 92919001325701) (lf 3227973) (lf 103364428267546) (lf 92919001325701)) (node (lf 7315365933) (lf 125356003328046) (lf 7315365933) (lf 7315365933)) (node (lf 1679499) (lf 9371972905825460846638) (lf 1679499) (lf 1679499)) (node (lf 15906726061) (lf 1112516664597741638) (lf 15906726061) (lf 15906726061))) (node (node (lf 50031738707987) (lf 3219847) (lf 6936696432321592819738) (lf 50031738707987)) (node (lf 864788446912544936) (lf 9150359763266782461976) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1108007568553951430) (lf 8412724220483030745172) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566517) (lf 140746616209416) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606218076303) (lf 1144001176099864606) (lf 9445723845626832846880) (lf 122606218076303)) (node (lf 105016045559963) (lf 1117002669354844190) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701915) (lf 1112511163147206668) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445872513900345131228) (lf 108861046964236) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125906229502117) (lf 86871619387416) (lf 8560280150977884684358) (lf 125906229502117)) (node (lf 17114341567) (lf 9297969755648862617644) (lf 17114341567) (lf 17114341567)) (node (lf 1099008067021611234) (lf 1112518860668239898) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3260685) (lf 8707908114877520871436) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p40217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a7407953418aee4d1294ec0250046004400c848701ae4a72988c41d0322251449a9311034a4cec48c859581a603ca20ec595083a24d22cad341269e06442ca843d07f24d5c9ac92fd087624a4498935d923a4d6e1e7826112494d660c98918a6af4d3c0c8859526ab10f419f80f2a6a7253c3d289568b2b4d3c861836b06d24d0499e894f12321e944ab859526a314444a05341a682248297ec09507f64bf29a7c41d0fbe24d29a2c09701264d147c8934d825e44629a5c30501fa0df29a4c30506f94d0620e8191012e02540c385972682250449a83fd0fba06144a780d30a2224629a0c191083a21c449a533b812e0254993c33506620612438c097012a4c9a20ec191083a430c3d488710b32255a438d341124110763d193412676064404b8093012a24842cc81870afa255c38e873f268e0fbc3c78919121a067c1aa890f123a21c40a8838d08394d1e04b8191012a034c0c2833101e54d1609081251f994d0e487890ca6834cec2068191012e024c0ab814d260524e62658938a6774cec9a085c521864c3c3d487b312ae253c39292a10c9624e29a0d33b267f248499ec097012a4cf488d815920914cf604b809502b6057c812533b8322025c04a8599030e171486187a912ad4ce6391836f0e6d4cde297816102054cd619f843ca667070421d5331910a4cbe272844890fb23fc43e532da56a112a995c77d0aed4ca63858786a64f0ff421e833503094c9640887f8a64700e498c809aa55b194495653218a32246298fc0df263b134c281531b813a4c66224880310de221298bc407059a0d0c0c25315911623c440452f3812a4bca989c191012e009401180110032121c04a9311030e167c2058185253a25140d28918a62324840ce8944a61f24840cc891890a323e4428530d921e218a4b5c9e3034a25aa981c91d26062482985c935129e1eb44ab53098242422a983d2ed06310bc610d82f10599192639186490e6d4b5e39192d6a5eb1c3c341877ea5df0ff421e47838dd21e0a955c09325dd279e1b383ff05fa10da42cc9e7255508ee11d832d10b220ba4f3d2f513cd4bee3d989a090af101497d47eb8fd6215a18cc30306314c1639287490f314c0e0ca8934a5a715ac0e092d2a6030c2c1e6835f0e260c9a969c09701264b4a97fc90f11e520ce4738832a5fb10f419982cc8b33025c04a8599030d4bee04b830d0eaa0e2a97cc09305f60abc049802300220bec342820b05514bde344860893cf26f43db89e691ef23e447b432b86160caa97ac7ab0f5a26c2979c6ab05a14b7e04b830d25bd4bc6185835f064d4bbe34482aea5db213c47a418b81a6102c0c24187830e0cfc0c552eb83524ba63fd92e791fe208a972c70f0d0617fc373877ea0ff41fc09490c6a5c71c4c3c148778fd621da970d12f1fde04848bc52df87f20e0a464c8e7119123a6391870d06ca1cda3f6c7ed11d21b4a96ec873109f241442752db8eaa1e72418c8f910614b6611386a70c414b5e3838736a5ab04bc83c52d387a60542968c6eb06914b3e38b832893ef04a40909096864b0c2c192432986160ca24f9c27904f63f4a4dac9f313ee1ea44da52cda3360a047db52cb8502196c33a42d38e921e6a168c2d1067a0b4a964caff0a262bda94fc1d704551e1e26984ee8f0b14dc08b432386160c8a304c7870dae1e12301c30d0705178e391929e84471c9c11185e30c3910fe30186d90c1103e6272901681e303e419a80f0887710fc198843aa58f2efc5db87ab17754b16616850d18614b0e38a85fea58330443d68c38a57f010492552bda51217b4465c8830c621fa63f488caa577024c152849f008202a295cd285256f4a2495ac8d110ff23c443f52b3867a10da958c36b0e79228643e88ff1141117e220845ea55f1c8c956c36f0e794aae4fb89df0f5e26d2952d2a5067e1e7a279c36706da072a276c4ed0db613ca954c6d70dd213aa953c29901514a9639285010dd21e6212fc21f0c41096612c833304bd4a8e1b7873aa53b034c06885a3091e00b2597d29d164e2cbc2838b34a5430dc439e529f86e21cea5e9d29f17a62f5c2838bcea53f4a7c5e8850917954a7e286851317914a765908b2d0a122c8a590c50d0a262c8294dc09501814a6611385dd0c394a5e3848734a52b00dc1429293813a4a46171928f8ff623fc422528d812a02fc060808b0112037c203836d03f5492e049924aa51723f441b52898bda00d42255287813a1f9e3fe87e710fe112a942c5ed0ce54a0e1af8438a5031ffc93fc8e1115949f62fa844aa4f717d401d844a907f1fa441f52798cc6124a0f4c03b089607a493bc883105722ec415483991fe20e293ac05124e70aec05a5271816a493e9278838a4df14f42495249806e492404e526d807608c4935c04b00e149a633082b904c9499e3838738a4cb2414475488791fa221a931c65b0ce521664878858a4c30924045525f906e23f43fc525d80a202d292dc24f0115496605a925788e2099292ac7f924a723f4402525181d60d22408c8fd1021493e47f8806a49b235445d8800a4971264054524983ca1ff4414c8f11051491e25a80c083f71c9c10f834883db07b40fd802ca48b0da40de80f2a487089c3115241843e187291fc5130a3214345928cf7247b035c2804d138e3e1c84689523b80ca118a308c5d90c2107d60f581f50059) (q (ReplayFast.packedGroup 6 0x1cbc7fb4387861a100c1c353a78fe24406073806e9f1b3e34096812302623e5a7c6d101026604ac7c651019f56049c88053a58eca2aa29d1c37715214e865558aa10f562a9a9aec5bf0aad030e04a80bf0186007c9ae539f861a0e1a281c7290886140a9cec825034d4e6e20882e4909721bc4255393801e4e4a9ccc23724d523ae47586d2a72f041c0058268a72b00741045393803a081240fc8bf103d4e460738a0aa71f0ad40ab936a919f233c47f933ea71b17a4339538b807217b494353898b7a15529c3c0d312a54e160738074a707056c2db938181ce06a29bfc01f09251fce26f857880ef23c43f9807580ee000403a537d89ca4c8a9bdc7f311e2211a996d2850bda4cb29bcc0390aee15c408f84df26ef4c640505375a49a028298fc729263d4dce2d0872901be140a9b8c8fd10f54a4e10d82ce9227025494985a3017e134c4894385861a0e129b7c05725351ce62988738a6db015c01e808aa63b1ca498e536b812a030a9b4c41103554c3e9878377107a205408253678b76340a9b2c5bb0aa54d8e24a85d109994d863cb85a6a6bf00fc076824d01214d763518492a6b71d3c1c25359888a1bca9abc03d014d4d562db80e7035d2ec625491ae97532ec41c78ba890c701cc4318836a6a70da421a53518bda112a9a7c5b10aad4c3e238930ea68f4a2c466497f851a25fa469c8d3077221ae470886aa68b0a2c1448fe6a68321bc401482591c2209299fc84505c94cf641b88fd1085244e02f8502918f231c47c8912a67714e4990c7290a054c5e1bb8a98a6270254969800f017d4c3e1bb8266a61714c42d353038a621e4c2e285a6a5ff1c443c052db81264b6a97ec09525b7015c05f52d3893a0254956c145014d4a76018809ca5271ca439285aaa4cf1ca439285a0a2a717b4800511586721bbc30e50fd806a17c411a89f99196112a4f1c147039926f60188070902b238440a49b984664a524dac973013926c614b82fe92ff19d4926809e92fb19d4218c5a9115d10962128431069125ee23c847f12f30c44187802c92e7493433a496d806208dc9494849917621224abc0210026127c0564461888207ec1a4845f08c2086424384b7005a136c2804953811602241b680f291ab05c40ba83488c23085430845a9917623522d2c5a9090616923e4c485091a168a2c8c7530e4a1f242c887988d531aa435084929243036c280491d8e4a101496d479d8e4a1e72487c30b06c60c9a0ffc097061a07fa44ec9b5113a26e43d289bc913b1eb43d989f8900b2014431c8fd0fdd20667d2812922ad1cf619a8331031d1ce62e385768707011c1bec09d0ff623fc3f8806e85e3227423a41ff88060e0a0ddc7230e710046008809703fe430c4a9873d038206ec178891d12420e34213842112da15141be8931061a215c1c589570dbe1b5c3d28739129d0df60c583050e860fc407e837d10c6243c40c813492db247404b90b90aa224f44b6893101fa41f24b6c097061a4aa41c5473d92a607fc861848f08fe251439e87a706d6255c42b83ff25e624c421b892926b615dc48e854f217125ae0a3843692830ddc093896c92471c8c956491980e221c647887f28e7b253c3d889448b331c8c1b5864b0e791076391873c83ff004421692df12a624c41788599036624843ed894f083a07fa2ccc94512a6123c23f8577123a153c1d091ca883b10b4178894525be24c407e891d037a4c820ffc953012e024c88a839b073e24b449282a9055e07cc0ff892312921afc316911c85e34b7c4988097038206ec48e8921074203f488a401185e21f7c0c5809721fa430c438843b25fa004421e83f9124224a449880fd26b90046178801106d64d4c4a9401190ae0ffc2cc801112410bc60c58095205a025c87e841d02c245644a0885707fe00460c5809721fa024c7d2802300220254498837701fa454c48e83cf0796249413082791252450c1788204883b062c04a902d012e24840c3887112d625043c98929057a457a0c5c41d12a624640c5819107a625ec21d49199232062c0c8897312f225ee4bd818b03221f144a0933e92e725ec20e848f08fe4d044b9497b883a254c48c818b03221f5c4bcc871124124660c58191267a25e448e819703264d144a289190b8a0da49aa4979a67a062c20e8979032225044a983d30f8a10ea4bcc18b083a4b4c4a94941891e121c2d389410b41243697f890c92df201c49cc8ff119d062e0c5893912de064404b8095091e061c24385a101be4cec4a28935034a03cc48c496f883a254c4b78939012e064404a81870b2e4cec0c5897921861f3c4a79351123125e63d1930b12ef1c8c933496fa68e24e24b5c097012a4c5a49cc18b0322025c049896b12de25e449c897692f3430c20e848f090e25e499e85ab12ae1eb4394930f129e4c444a9497992fe25f43d6897b0e464c44987496f92d6430c0c5848f090e169c99e897912ee1ebc4bf496b8316123c243929d0322025c049933f260617140a64939a67a170c9a2814d12dd062e20e8191012e025449c87c10f9226e44f1819d12d6062c4be49399272430c2e0931313614c461b89266a53b169c99f4941812e02541fe80df0309107620e894526224a744a08918a53b4cfc988841d03224a7299fc191012e02540c3933e928302540c88097033624841fe818501be143c4a0529d86d2) (ReplayFast.packedGroup 6 0x130406088d525f952762e98576a7df13049f7549b894a1834228528780720a142f89286a933201c3fd809ca92f199c33286f2a92b05bc08b549384f2502aa48c88b1155523e3f48634a91b13e4229540b8cc20744a05548b84e6198494e934105e1522699886f30cce124aa43c66110b9521644988b4a89f1294a275483a81e5206402806ca8ff0d940dd4027804e0822a3ad475261d51f61428231253a4f044de547b806208d4a2893df137951e629f86f2a8ef100445f526d850a49b4a3ad3c1253951ce26092daa8e31a5c46d88dd1072222c934946f8012115247ec8010ff220fc92988fca8db00dc0e880a124be49a2a35c719064d230e3fc80a0912f17dc4618896a8d30adc92e48c9895a0af4981432d91920cb2a33d25f04c9519605f805f0691518e2698500a8c31b0c302540f895a503aa2fc23700e24f7c224545d8e32243aa2dc5250aa949460769250a84f1494a135459a682026aa2bc45328ab514c224544f8be2513aa29c88710f551462f8844aa89f112c306887b110e1152a26c58b289722e44465449910e1fbaa23c03510fe4cbaa22c0090161510e1278086a88317d40e88677268e0992a1fc4d7019550f602e8088a87721fc22447938f26168206ec0d901ba00b2a1cd253016550de2918573286b137c224543382da046ca18c385117e1ba436b84ef0af150be05c924f04c950b63af8678a857074413254298dda181aa13c5af0aa949be25e926ea84b017401654238ebe19d2a10c65b1125507e3f7888708a54a9e15b9271254d50762609312a837003c05f54198bea4f32a0bd41104c950564538554a8274f44043541190820bc2a07c04724e55036272844ca8170af413254098a4a0bc2a03c4bb00c60ad4062540580724cbaa01c1d7005950064718696a7ff14a442e53fd8c1a11529fdc45527f31a5c9fbc8e3111d4fce01f93f2a7eb011c03753f38492021a9f8c03101354fbe163929aa7db00e4224536189f2244a9adc04701654cde146929ca607011c05a52a78cb60adc13352a585764972946c161266e43fe00380b29643195c15d8698922f185c22f491380a2114a482c4bb00c602fa481c0470ff223fe92980b491fb02d4004826491f32314459876891e313d4229423b806208ea477c4bf122523b602b928c8187130406148eb897a4d82308c71f0c21239e13789f291c31c9495248d981264a9a399c5191641184e38f86128e371c6c399478f8e3a1e3a3c6c71d0f190c561818314862f0c0c18b431b86060c6a45fc30d26b521e625f90fe90df12f4981486790f2219a41ac87910691f9647c87e4908321bc420482d90de20b240bc86f102d203e437880e912723fc449481b917e206a461c8e7118522ee48288ea9167241448148a59176245a436c8bb10d9228e47088a4801b23c4006489f91e2228a445c8f11115134647e84d090bb23f442e47e391fa1f8a44dc8fd11b1226647e88b28da723bc369489791da1b4a268c89f09a111d644c8474912b225c23a4893912a11d242fc89b08e921764498474865b217c19647e590ba0cb2006c7e500191f8e3f1800ca7d7025c04a8186a7d304dc053847b022d4976253925ca6231c8c98845998fb61662490c4db12410b4e39282d28c930dbc32452d98e4e4b624f3c7cb13cd1e1604b8784a5431c8c95052978e464a5a958c72325614a8e39192a2a5331c9c94c425f8e4e097a08cc0970231045604b81148237025c08d411d812e0472231c44108c5116e220845a817b025405e40c5812a031291dc44124751e66392879887170c341c54389861a0e223d0c7250f411e6e392879a822f025c08b40ab812602aa056c0930159029604980a48e771c8c39d47378e461cda39ac7230e691e7e392879e81970c44065432786160c9a30fc7270c3d490e39392428c471c9c311461b8e4e186a920c72724811876393861c8c431c9c310445d888211722f3c4450bcd076e18781da817f025405f5247812a491a054c0930151029e04980a6a47b1ca491e44ff8e5213fa280c7290a01141639485048183130406051158dca44529f3c4b525f9344e38d8d12a7cb137c2b953e38d32163446fc8df1173238445c53e18e5e18d29efc87d0fe14f761258208a66314d499853db89f211d4229889511fe22229ecc477090615ca9ebc2c30691238e45d88e2a7ab1e2c34c53d380720a4c2fa9286a7a3016402d8348a55b024c24e92aca79f195c34c423b937a01bc1ac823aa79b112c95a8672a6af024c24e814526ad4f2e2f68fdaa793142c03747f790de1fda048c0372149023e047800f01214f1e3b28556a61f012c4de52658096440242dc32d0da6499442d420f88de4c3a103c20f002a081a060c09500c20b2406053c582f60d22998c5330de54b9e01c9286a243094c1a44861865a21e4430481391fe204a454d2e7115143fe04a853d02fe4cc27c9d0ff1f4e3e4c0928fd8a1ff43fc090812f224143fe8b1812921fd4f0e11b8074a7831fc43fdc8ff0ff54efe20c8a9aa77b10643af8aa8a7771064868539980624e62456c8ad11c222029dcc5310ae54cc608b801b017d200e01c80a1100621bc99853b78ea61e729dac7650ce94dc60188237013a4a3e94782e897cf2f9c5ec87ab17d520de9b88836a76716ec87d53b1882600c404e93afa51e0b929d6c46d09994eae35d85d6a753))) (q (ReplayFast.packedGroup 6 0x34606a80d10059583e01a806eac1b00e404e560b9b32011c6a05609828e1dd42ba5607828e10b43ba83e0a73f0a34afc528d9022494c255928c978f2f1c9cf81caac0b011c0288ec4a96700e4a59560381b600b2b00c7190651464e14a8293232557e6afc91cd051e466aafcc289050a46927eed5f91fba0a0c7e14fc194da29ac2868a7299c73f042fa8ffe9223011c058478d8e7e1e343b488b312212c6667196011632143458e56018a22143c6744ce399be2c5c28c8ce28403080421f55ff80a2129c05c55fd85124c6aafdc23704663c8aafcc28d050e0a2c7dc55f7a17a3e14146931aaa271beca8955f5a61a240298dc0392635517e02880471e513d9602380709a1f00d4a2f4cf9a0964e2c7b2463f8c7e1cea597cb2f0e6633d667a850f0a16340267accf90a2a343a399c5170e66144467a55f3825e4c8aaf8c17f27cd57be1468674abdb055c2d15529aa521ffa87fd0ff020557ae2728552abd3014422a457bab724a722bac57508f615eaaf3c407059d579624c80a6a88b09d415b82e5108a210c41c9253288a5472af1c4070812169aaf0c0392af1577e93f855aabbb00f4a8355db896a1332aecc78b0b19575e9b585a711de564c2b855d58292574e14e80aaaba3004c05355cf913221ea4b9c9730141573609d8784ab9714f40b785a2ab930ad492355c7915a1562ae2c4670999570e1bb82f11082099aae0c4e52b7f11244568554ab7b05ac05f55bb82d64f9aa19d433022d56e60188047260602cc4de806f07ea033416d8213047556de1398262ab6b2004406809d000202caad9c65b04d156c60258452ab5f00e404d48bf801e006c29b813f02361e14056857708060f1445f5507893e541aad6c4c126dd56ae10282090c8223a2ad4c79f0f320cc436b81baa547194495155a78d4e5696113861cab4714f408c474d805a25e411083488e971d2c3a68492ab43003c00e820c85970b2cacfc17526d5567615c8266ab3711a402e8916ab3312740a28572aab700dc2f7955aab2f1d1c9a4539f87f24e7aacac06309764a6a3c6c73f0f19564e3e084090d560b4aac8c7a907de107a677c6a90f3533b636a86e309dd2f1e0868386978b33b45e38bc50c4e2f0a676ccef0c5a18ac6764cef99e218a4677558f8e921e729a7c525269d55260b0852f2a9202caac6c531097a124a318c6312b171fa4447558988161e82ac3c5730af6148c3ad958590ba233433a48d980822362ac1c4850f921684205879a90a720cc4295581827655fe29b8572aafb17143c9557b806255e6097809aaaef21c493254ab828a52aaabac53702351e4e25e8792a87350e43f75573825214a42aa557188ea49fc2a954958a7a5252ab7c00d0ff955b625f8177017d55aea1385252a0155a6376866aaacf0ad49b55565a4aa2322ab1c0311ef9558613d865b0bde19cc0f2882d905a235aaafd3fd0cae54b2924c23504f249220f2c1d103c9557649c8672aab719ccaacd24d0139555e0ca82e4aaab494c42155538b8a15daaa8c2b724a64a2c93980092a3949de93b844aaa9f0d8c079554d806a4cbaaa5c87d0891552640782f0a74f00d49d35547a802217a415c883110a20ac3fb81e5001201c2a8cc2b92a3155163a7939eaa8713e42c555198cb60bc440b88412a31550693b81e4aa7f09d4a78553d806a13949c488ad089154ee3fb8070aa734f5c0c0c181017d54de40988392a33546408155358b52217aa99c03b0bea1132a98c65b10b954be02884a7016554b64458894aa57229c9c45529a4fe4e22a93c4e52a4b4e2445388ab102221fc08180030891548e40794c4aa4312fc0c192daaa3f0aec05b551d8cb609d4132551b8cb60992a5ec11b297a045a476c4bb00ba117c476845caa33002c1325273895a49caa8bc49d027e029aa8ac75f0b7e156aa89c3510e35544615e925caa1f0d0c16754dda9ba1e12a86c899114d1d562bb85730e221d2c37944058eaa10143cd550b8a6e0634201811aaa1312fc0bf92daaa0f0a7c054550591462232a81c2bd285d116e033861d08b5540693f8474a9ff201ca7ec939297d53eea2d94c5101e22c29c3d387011153e60ac935aa71313949c454f78bea52faa7ac6570a462172a79c0df0a09228622488a10a3944861229120a82b14a4a6a85b310225052a78c65b250953be254885ca7af02fc9eb929aa9db1f9c05054eb88020e12a74c12f26f9539e16482cb06914fce02b93f2a9cb06040c18348a7af101c9eb54e3807e015c93054e189b64c82a2dc5b328b5537e9f89264a83f499402584a309f2507aa6ec17d0926046c3ab8384a9b714c42b853f18fe21fec9f854d983e200b2a6bc331031153560ad852f0205534e3308264a7fb12949fe53c582fa4f12a68c01d0415533e92780b6a99b06a4a65c825101553263f79253298b12aca6254c781e227f2a62c15f0165530e02884a702b20484a60c0b324aa026aa5fc6570ce549be331809724dd52f620188bea9770a049c554b986c603daa5bc0e727e952d601c85ed29671f9c04d49178972245aa58c5b10aa5496615b81d124b10dee01e80a686f30de41bd885aa95f127c1528041015952b64028070a957127c14f80aaa9530a1404e547f8e1a51faa4cd49924b9510e01f9442a94f1c34193549b89f2526aa52c60d19c1528e1b38256a94305dc25f92fca93f) (q (ReplayFast.packedGroup 6 0x118c30582232b4e43f401686d9216201047c4929921821b3c36382ef21f61cd487b872f0b6a53c294cd5d7091e23b429890ed0946436c255901f00c614cc29b820f120a05c406584892caa1194250850108c6088c016849521e6119c77e860b21fa42c40208f8925364a6415a848d046e25b495e826d051243dc345877d219d575eb2a84712bae119423390f31dfa596c7c4965d21ee0a0495c565d91da125425095d70882596c7c4965d21da12ac80f80950926083c2e886c70cfa43041399378acbb59542338efd08ca43cc10788ed092a11c4b20901f2cba43dc36390c104e6597e15b896cacbb52d494485ed023e220c39c85a90eb619c2b2dd6552bae119c77e846521e6110410788ed092a1284238809317f2124c136867f257243daaebc8ed041e174424a84a121b6129c251901f21da05dcaeb565591da083c2509362aca308c403847f3851a02720d7c419035d083e84f88ed092a1fcc86d84a321da14c42e1820f1f1200e4b288efd009644043f887fb10fa026c22493e5823e4f92b28c20f1f12427c3f990db094643b4253901f27ce05fc8458121094223b424a85c3099a11ac8798531296a4c8c87b84df0ae215cc3be814a841f23b43f990db094643b42e184a7203e125425084cd2ca23bf49f3803d2a1258f49b781572496422c08f8149056a09b41075651a13e01ac07380f108da1b2487d85c114251fce84f96511dfa03c401a80e70fe63e24b2a90f32cb6430411b80750fe221f4944945121ee4aec858565b806a23b424a88d92162514411a88850fee01d2b2ac0e72ca91fce84f96511dfa03c407388ed092a11c4b2a90f32cb6430436786c721f643dc2e0872f296a4a242f6811f0242220c440908b0b52228c29b86710a421d6c3f9565b806a08dc03a96598fe21fecb2bc273013959562328a0caca31104476849509420174233845f08ba594404a93e7099a4a6c20380df0b86089c0c485010a6e1ba437684930c3a1b04335565188ce12844768495203e12ac87695278b861332a6fd2890bda34029d9c031025e537a476c8ed21b6128c87684a7203e43949d98efd27ce52840ab817f213e422c092846f2a4d592622488ad0aa553c61408c34a76723b403590e509ca13b4556846d09961b249d98abe9a03220c2d4867091db43942508dd91a0243b4255901f00c65924233845f08ba23b494d8227005e00f401f8f89216253c4b28849721ee0a4c2fa80a10ffa594e43f940caca343b4255901f27ce037c250846f099a16b428084e50dda155430e88ab0d8221fca9990f6ac9f134cb26c0df0a01592e36c84f0ac93340487690e51dfa12ac80f8063094211c4b25802f2c9a43dc24b84e52c9211247c488831102010441f927f21624a6ca1382b5023e02ac136942aac9b592c01784ab203e018c25084e52c9211247c4888311021264020883f24fe42c494d9427056a047c055826d03a2546ab25c4e52c9200d42248f891102579493f811f284d592627284ab203e00c4224888124fe509ca78c12f0252427c8458d0982d62412680d0e51a0243dc27694f11f12139468454f1ac9243dc250964b2b8a3bf4b26846521e64a2444185a9249609b4a78564d8932128426655c589325712b25c4a10b96592c02e895388ce022422e80d712a5592e84f8efd093211bc053811f2a79592687b964b0b5a172c2e4909f21f61d7cb268f89007a010477e80f12162039c27285f52c922c94232843eac9b00bc2379459825e155ca2c88b0ac97139487b84a12c96126401e80412c9a1194266564da1ee42c42fa8efd21e610fc11a8cff179a16ec12c86cf21f5592e7c48d0985024c6a680d0e509da1394684846708ca3bf4879803508922204451964b0b961b1436390fb218216ec39782371a024abc5e5564b9dfa427c07885bd01ce2c8c29085c90e5e43ea684c4e50d8a1b046845649a13e3bf407880e71629342687d90f32c9258dc66a873525624abc20e86d70db21c1c6578bc106660cc466d86290c3a1e6c3d48d08ac9343cc87d92972c6d591e455964590fe111ab21c5e9296559060bb8904ac7f05fc482420f841e433ab1ec49906f555fe09f957eac771e2c34a56398a2632cab1bc72f19b158d629884b70b4158ce61a8517184958c601a94b6ac5f17042da9182835f17040d7562d856e02d2b15c1212b5d58a603184bb08b9589e06b9320ac4b0cfc19880f6945328b451385091451534600794d086fb011c018837cac4728b42898a2aac435344043561f8c9e0962b0ec3911511586e27a9619894e244ab0bc6dd0daa23549f3561585760b8ab09c16126b5558e14780a0a73f189c55a51f989f2334281fc4b5017d2fe624e814501552fde3be877b0bfd2d16205879e96832d0481f85ed20812d062f885f520d90ebe24e814901590ea62808b2e873b0ea41d7839d19110e665fb839316820e3c5a240918122558c761439397ee0e4c1cc8bf897ff0a0413e91f8968f0c2c9cf8b4717fe0e845a056078a02118a5fbcb4317ee0e946014b47a73e0e6c1cc8b46a73f0c341858c0d17ee0ecc5a14fdd861a0c2cb034fc99f924e7c7ee4fc9ac260a0413f8fc8ac2757e47e95611828e0f8a60bcb7f182e09f413b8fc2982f09fc5bfcb7f182e2ffc1c78c0c96ff2dfc601839b17f12dfe1ca83a717ed2df6069818e96f72df45bf850d16f5) (ReplayFast.packedGroup 6 0x34b4395490995ca2aac3d98ae6906720cc4845753895a4c0a92fd25f04d15b4602e846724c14c96182830704fa09a26edd3250201375e29b813b0aed374620c82e49b935d4c69b8dd11bae370423386c11b921b146ed872f2da15d5e1fd82d4ab6f1df4ba24dd780720c241838051001a20ec4048dd12b6e54446eb8db29ba337441408039060a0c1c04e88012eab20fcad95753aea636cc01c8309060e011c3f187f9253a0034404975505023742baac8c91baf1adc6eb575380720c241838047001a20ecadb5751849e023aba7c5250b1554a609795292bc15d362d895d8a81b17a4a06574785125d1aab7c309060e00e4ab795aeade700fcb79574b895e119c9b157498a62171c2b955b7860a0c1c15b95b6a7cb4fb49f295aeae8f0c14181812d08220ed2b07c04b2c1d53de14394f6ae8b14dc0a08578ae8704e41bf816d02295d060b7853d0272045ab9fc2a701515cf63068696ae7716dc27c84a30b1549d602884a72dae49d2930c03f24c15ce69f395e72ced5cde30689f8ae6b12bc22e57338c1a0af46354953807a01742578952ae63045c24180beae5f4f2422955478952551aa13c4e5284d56e698d887b110a494c3fb95b8ae5b50d49ec455d8aba124aa23d4470ff95cae26f931aae53011ca62524983a217c492457278a565c963f689010ed15c8e146938aae43124c9acc44326b1532602394c9220154ee11b953b25115c7e09f85370932024c25a95e529bb004c00b94dcaac300ccab0571d8e161cd2b8dc51314a55c663068ab4a78300c49cc93c10fe55c5e29284a310b9558611a9560ae2b012ca46557f893a55faaa0d54108955c4e118826f008e00cc92c8070ae23148c44a570f89be4fb292cc7ef24a61fc441c9258a4af0adc92b962caa7754ec442570d89a613fab85c1b901115c2629294eeae0f015c9f7569f89625a7ab7dc2d114f14bb6b7d92ed2a25506e24f80aca807579425a941a80cf11040339402a91b128ca4657058f3e24741ff83e29f271d0c3b44f8d9f1a3e4a37cc6f90c5a5c0e1ad871a909b4c344265701a0fa04a47bd56ff8ed221464288906a5471c2c95156fd8c9a4abab7dc6fb062d0c963898324adf31cbc7ff56f784f63ec2b7ac1472dd95bce1248208ade31c1c39a42b181260abc12482b090a3214418c56ef88121e7a96ec7a90f1f1cfc3c7487388020e2a427d2dd083d1fae39f83ef109a213c3f5934310e6242c3c7841f0b661da2b44d28b1022099c13184730016041aa67c4ad299e502a97dc4ad2d114bce204958e913b2274979898f25f62672b31c5292cc64c9404f56ed8eea15da3a3c7470f1d4fc6018804727e201c2b75c7190f0d07e61b0871703f20ca2b74c6b5055d245e2328916adcf1c34b73443987fa10e2b73c3650e7521ae43587fea5e31c6497856e58ba215ca995c14726555b8e14080a0adc321fc44a56df8882110cb1356dd928e2514016445781c2115c98e53e982d604dc9f480a7003611dc05f56db8e16178ab6cc79502f2169ab6bd31527f95b562768abe91bf1a6c46f8588ada7095c04756d1956e5b3e95092af011d22f640788bcad9b248c9508086ad970f3c21d56c9816e555417247b988261d8c3dc55438a4a550ab63c12f013d5b1601f831d049a0812b61c03d2cd15b06171835305c95afe0a496a6ad7b04fc05656bb83a249a2a54c03729515ae62169610ad6f1dec37956af8a6212c4b5756b5822a4dac1bf82cead67055c48856b180c600b2b57c5c30b4d5aaea0782bb2d55584e2559612ad5b58b4b55d55505c55a9e02096a6ad530adc171566d80820a8405450fd8a520ddcb36800b21f95a9e15080acad4b14dc0c456a380c20b3a1dcc41307715676330959cad4312ec031890508ba055c27a858aad3f172c266569d897e05dc989569b86c60c8ab4cc66103a209e434b968304c95a26b4480b4ad2f0174045569580a24ff2b49c66127fd5a46321843ead1f1ba436b84eead1b1c34487568b808e038c0ab9439a87201ba9cac00f27295a2640688e30d315a1e00e822308bd11562528454a7f312949fc8454999333243d78d18ad0b1a5cb41c84111c95a06257846700ba117ab3fcab72cfb132c56a45dd8bba186ab3dd44900e559e6007924aacef015c9235675807a492ab39c2bd14f159c6025926b28924ff2b37d291013d0ee63b183b893c710ac4f1566d86ee04ac083566b893a04fc1bd4169818e05a408b566982860292b33c063122d599612181d70409598e0948102ac771984b1d472b8bfa17e4379462f8e5623a4319862f045a17a410353e3817e4a6c0ab82b527c5598625f80be86370d4418d565d8eca195c4b9565b86c603d2b2ac2150bb2184a489c4a7122557b632d92b8abaf195c32f8896a4fb196c13f837708ea217c40a883f020e002cad94313807649f4441883f0b5217d40e8827b0cb607a4ad9867706260dd43ad83e4aa47127c15380aaa70f015c9c393e6a9e34d840289523112151ee24c88d8a89b012c27c944d08a54f1e294812502054af609885b30a4a4f1a94cc12d014143f6408928b020a4e3c1314913910e494c0288913016613d4af648ed808e51ea250c49b091a19f42bc445580961152107c4a111da083c2e896552bae123c24485310a6e14cc87684a30956436c80f846508ce018c48290f31dfa4a6c0b880cb0a02)))) (q (q (ReplayFast.packedGroup 6 0x184645d88c50c215f3e0788372af235e4493d5401894a5002be6d78f11055e46bc88882af97104409193690a2a069aa00c60d0bda195c22593cd13f2220c16d9400a78f000c40893c6af9313b459757c78a0a2cbaa87c33f2a1d5f1644185a90cf15f0e1fe83cf086945362fa85ed22995f0627290b8a883196ca2057bf80765062bdec3a725d95eee2fa9796839f073ca8d57b9807617d414393ccaf6f0c2c187820aaf6b177c24957b38bda252abd8c14905555ebe3069642af5b0c2c18786dd0dde17fc10557ab86860ccc07957a9867a0622bd3c24d04860d22bd2c4f90b155e8e004948caf43034c1a4539b85164e6abcfc0012f3b221c9fe579ba4f6220c41f97998cb609eca1557958bda196c13a9795000a4f32bcbc657279954962728529024a549293ec529025649f2bcad53f268e5472bc9c401059d5de61389778ac871984b21540785ca055ca03536982464da2733c4bb1ccd5e462fa978f8b52498a084c4bf02fe042408e578d8ec219d2931c27524c515562948554af130ae434c57878cae5612469c28b0ec2234c33a4555824a1552b5ec49d2d795e06143865b2f015e1620c85b903554af6b8b88a725795e06bc09746aec30ae413a9760af034d1ca15458b82b614bc2c5577f92722112bbcc41102460ddc172968910855dce09f97658a6e0462bb0cdf3268e53daba3c5f5050e19caaf3c9052bce5652b31c93929ed590e15c8696ab630ff421a5541827a0622a77c41905d122a609885b3257a22a49b454d9812a015c01f8978a5ab015c031846c93ef27dc96a9082a9a7080ca6c40278026009aa44c30b061e0832a2dc59b08c5503692184650c394c9694080a08303017c0c0525f8a5204a42ab4e9388560f9a738c06127ad39b6162936a9cd7018c482817127ad399e393872900c6118a250c49b09421a2a727d0970266424a723c1271dd138a616281750179388e91e86f124a13836215843321a1382e2f88e0783a25502700c72708c537ce0e894d29bdb126ca444de9825e516a6edc4a52b613726297885c9b77081cad08d2f85e64a6a696c5250cc253ba436c04b27f921ae123977284c70c2c18683e4801b598c006826d06120c141838039013a20043fc883f0fc601141319246876f139498d43b5897e05fc05f400d9b9200346c74303827605ac3c28109803602fa083c24d010d003608384b50d6a1b1436381091b660c241828039001a55b405f815702d605d43cf8303076a0a240938ddb01390ed63638e6d1cd639c4bb090d0860737b47038e011be60a24bb0400d82120c241838039008a00343fe97808213041c24b84b50d8e0c24182830700723a4c2e8877d028e15d42bb84df09aa123429185370a6a112498d868b10f620443f18045017e055c0848de9050a34b2083c6c71c46041c2f4977e820f0edc4358e23092e12d404a8305060600e43628dbb01362004436810705125d1c1da84131c51041e01c809b0ff220441848301060a34bcbc4868b0ed61ddc9ac84930a4614dc0838dec9b7736ac711812d1b750ede71186c70072391c705812d076e026a435ce230d8e00e44358e4f1cce026c3fe887f281a00e404d880110da0c1492f8e0d05120ee43628e28a4bf00e404d87ff24fe200443684972e8e5e2434586c50eb643442df97789ccf04ccbb28e0c9c9f1b1c711886b1c8e382c09995e1076f200441f886d264a590c24b830506061a2c362875b076e399a711c6c72f0e17a47278db329665e1492f86610d6a38040908e22af0b17a43be84972f09393e7279786af170ad4b3b5787af0e3a4c3be978a9d275e1c01c970510021ff441f887f08921394183827324d21ad4749578b892e1a2cbc4c65524bd51e62a09478af0f1b1c6d9577f8072112c44293412efd5e1601c974509be113444293412cad393e2f486c70072393cbc1c7e72e0b00e4b2b4e4f9c9e5c1470553258caa4c92bc0c6c700725dfe735809ca4bf0c14183803904e6497cb2b577d88f65dee246868a9cd709cc13e8e4690d700e47358e4f1c260a24ba3886b01395de6272855a8a431cbc2905777897e05dc9b557758c1a4fe2bb9c31d040d5dc623b84850d155dbe36b86e70c095db6bb48462a8cb2354a32576baed2118c23657698e52037c1a4576787be04341f34263856a098a1dbc415076d10e61af8438aecb04b40978e6a83cf0c1c18181e6a4ef126c3be81470e71079e93b81e6a7ab12a49ea57638c1a22fabb0c78b14e95c1609794b2acc737246c75541807655023f5c7a70fd5597614a965caa9312acaa4544184f65102953c275254d23be48288eea4b309bc92c5305a60a5c12a67c2bd299d58ee0949662a89b128ca2654f1894e53c245fc4a92c750e7624e88be87270e741c9555b8526556aa27c03b289d50560929414a8db09cca36575f806a4402976c35125d95b662e696d8a6c3129c9b0529980624a62b9fc2752bd9464e14691928e67038c399545180765142b32c03328a157a624f973ea5bb00fcb3243ef87de4b723a3c4a72bd10fce1f98746ab8b12bcae256558c52595218dc6fb063518fe385863eac13174cb0455d5893a5752baec4990155565e1f995968597130416546118c521842b5fc49d2d7d4bc61e592f0ac030d8cb00575b81ae4c72490c729124119263848648aeb3236c34c4de58cc209a2696c3011bca) (q (ReplayFast.packedGroup 6 0x6174a21803f020e190c07597b71bc20d2291bc0390cb64f342fa90b2a38b1af43678281238a1b3417592372bda3d829ebd7992391471614086cd222300e4c3e82eb0d9e43d22a3c547238937ee2a18492984734b4c1b4547a4f60bb641b8df285d7355401c82ed2e0e59dc611828105d6151a611cd5505da56ecb8394a10d9a00e4140911131450bb635e803905020bb42a3d8750d9a43ca176c2813162355425a86cd0072195cbcb85ed05d656549b5816b05da0a5c61187610a8e61fc894912f094a50d2611c0392f2e17b486542ed8f463554c58828105d65ddc25a936b02ea1e7c9238061001e565401c97970bda17a436693952912091ca328e990f1611b461142eb80725e5c2f685e91aaa12d436698b505d60bbc15a8dfb017e0bb43b098b29bf70bcc9ca42ed856a05ac0b880bb1bf60bb48654dfb8cae39fc74c8dfb27aa14bcbf888da85db21ac21593d731660c2c186875b07bd0bae16282c3096a55b40bb85cb001e605c176824705d65224a3258b5856a00e4bcb85ed0bd2355425a86cd05de5904c59875b316a1d8486558b59cce10ac4358e6b06160c341ef58b38cae5f4c466889b27aa43a2c07c4a9301e4f52c58c2810d9a00e4c51803930bf4fd4bcb51bb8eb64de2888c0390cae5e5c2fa85ed23764444c2f809cb147628cc1058af8ec25f4ac56c29710d562aec34954cb15317d4bfd42ed896a55b40bb85cb2eee0604007801d00c24e5416297b704160d241768363039526c621589b0b14f17d42f691c4b14b34b44664d179a2e349c3db8cc6aab3556433958a38bea17b48e14e059c0638141a458a189562172c4fc75f2fa562762d497d2b133181c32945598e2e243a23ac47524fe1562b59c6e90efd3556140938b0d7a355414086cd0d9e406c87a803921e6432c25687610a8e50d48704d5585024e2cc49829708560a0436686cf0072626c6aa811f028e5acc77c824905fe1af415a989c9aab624c14b842b05021b343678d5504920bfc35e82b53132627601c90f321ea438432d97970ebe19d42f488cd2de64a2c0e758998856624c14b8d550d7a092417f828100721744c4c81c90eb6101c16b81d72de617a4c354d5580720a042159893052e626c6aa86cd1df1626e366901aad6702843fc9253052e10ac1c193f114ce038c11682ff09965aca6aad29d0ff21ff492988710475354e6aa8d530691626621585d1039212541f198610806174424a987903921ce40c754358ba21254a1a58978eb662562e884950aed19c632b8670b1271b3414093f525cd62463b08678a7eb17d4c48423b808e4fd44de80e3045a071411d82feb12317b48565439808e50e2c47c7b715b96236680844ab1170c2c18683dcb11304cc873588788e6154aa1ac0390cae19d44b988d1023e21fca1a9586b10b139486949138a62244abe2c5f52f8a49eac41c761136962063d487a5196d61fe3b0812712e561f62f69796b0f700e4c3d40cd895a011c3fc87fd24a621c405980b5019a01baaacc0392ab161eeaac9284b0f3073406981c8b0ef195c95c58758cb64cb22a4c88310f622142d4885d268219dc2a480a0b0e712b415e88fd91fa0272c19c09d10021fe441f9253306561c623b85a2b0df2024c36c88b26c160cec1980b4b0d7196cbfd565da4a2504a2a3c1332cb90fd62a3885c8477055c15a8910819b03341fa82bf047561a6bfb887aad130ddc09396891185619e3fd887d27c95ace15a96b303956196097935caf0b04840ad9784a6bb1d7c9ae586389ca425ac30c537028215dab97c04b2e5d536e24a85c329b5610e9a09842b0bf60c43fc53c99bb6012c9e4585d80ae496ac2dc3772d1161662e3930aa93f015c083949eb0af049c0909166b0ab195c942535180724d42bb2c13b2ec937262518dc8b0a708dcb38452d8cbe14b442e5851844e1882948d2910fe5613e0a38574b09b4a1c7ab55d78cba575ac25c35f0691612611b90f0b08f0ab4533584590fa49eac21c281013961062f492e6a4b700fc92d583f82424272c1ec52f2a8d59a60209668b077018c25d845f3073565411395e6ae6360c443d53e9ae624fa2ae3c4e52b8e5532c1bc87b2a9960d64569426b0670024a8d583189523722c16d54d0a5260b2c17c5c70a6223aac16d7f310f560ae2549786b0530ddcace58278cae1a5ac12c4310cf1608e1558bf8ae63003c009816b026e5cc2c10c65b2799605693d85f505226052c0fc5292109607615a979ab03700ec9975669854259a2c0cc5292f0d605e39487250b4960563b297c4b0270ae433081d1282d521ea43887a9c0f17c41378e06b0234484928808eb01f14bcc06c89311b5602e3e282d2b01313e44e558078e2e0c9ac02d45d064e1c4c2ba58039242118a083c03f01da041ac00c21b04ad5ffe1fd8436affb0fec16757fb88965fe695a8676afef221cb8a57f58cae5c22a6ac81329a95fce32b84a510b95fc632b84a511255fbe01a882ba4f617d4143823110555fb609297eb8a5254f245dc84911755fa614587652f0d5e3632d827f2f1943f609590fcabbf577c44057e78eae0e22bf2c87d2a995f8e28b8632afc307642f357df8cb609d433a57dd882222eabedc2b92ef15f66116820aafaf553487148d38826234aaa9c5312aa55f5614587652fa7195c33a57d18b8a15c2462d6bf1de122ee15c827105c9) (ReplayFast.packedGroup 6 0x30ec5c5862b18792d8641d887f28a243c20ecc6c703b21b34b3b82c327ce073c04c970717ee09b49f893f304925b4406980f306d20d8c1b88621040e1b3c9728b6107ce2ffebb3814c96c313b404c975317fe0554beb8b6097ef1b1c0ec86cd2cee0ad49f381cf2e0e4c64c6d916713ee4fcc14b817b01e60da41b198ad2ece1b3c97241d997ee09b424a86cd2cee0b149f398dd29c64fcc01f824901a603cc1b18207040a1b1c26581d9258617fc38797b52d4a15c2c6ecbf72d8b073c36393f097ef1b1c24a86cd27ce59dc16282b5039e5c1cc6d93f30492034c079836331ba0a5cc5696c503b24b0c5fb97b52e8a0622c6ec1cf00725d4c05087fd10fe112c2f482ef040d636e85790f731370bb48784c0986ee3022714c0571c524fcc01f984b24a14c6601c80a12fae4c62b47cead1d5e0d229ecd89b2d1e4f62af6c16b2bd91e0e36d8782ac0f1bc488a9606b1b310cc2e981cca0ff41fc09381332105635e3c58ad8b1ab073c84e58d3a8a237cc9194e218242422270fce1f1c420d22c68c8e30d29633e0698188b19b13bc1d458cb823a045c09c838485db0bb4a2858c98efa6182c62c77530c15ade3b796b6a5a31b7c96858b38f02628e36c866ab137120c23b93d925fe15da50fc281143d624e1b480f2820b1c5427586ed0c0904060808105001611cc134423bb12608ec0e786bd238643dac2bc75b29b54496c2b9125025a4412b6bd2c30dda13ba50fc27d143d4d9e3b193668a4316ec2904b61967e2d843158b62a98b0144a2754398b96072211dc26d317a073c11d989328725b5cc4d803901361fe49299323296617c42f481cf213a42bc01f82492de6081c0ec8321298a5f5e27290e2a98b073c6e98dd526625a5c86c805127ca53148755753a13a04b486656d7839e60fc84e9089025e438c29b8279215e00fc124969721b24f94a7890eaa7cb125448985c30ff221ec9f25439b12608eca1c98bcad17151c97d5439839e50e412496d121b2626c02889b1056a1af492e96d721ed15662ac8204a873073c9f8c279215d08ee0e798c5312608ec9f88efb0072026c3fe8871039e011c880909ca7e36314c49823b039e3bec023983f00724274844812f3166438a11dc1cf1df608ecc51803901361fe49f8822d24a6073c4d886bd056a5d4c87b423b839e3becc51826d085650e408f81cf007208ecbeb5439823e10ac0e780390ba21af40e681c92d1643da1bfc4ad287109061238241069105b60b6837f2ec96316c5e81cf203a631477d58c78be242bac62c8ed215d459e8b3812d026645ea8b3d167025e47d2c1ad835280908ee43d888524a61fdc11d568b895a5a2ac61d31b3183139487058bf911620eac5ec6c731795cd602e84672e6962f636681cf21e162ee003948cb173032427742258e9a08941a458b7825e431aab7c3332add62d6073909cb16714dc88084950fe21fbc3fd887d24a64f94a6285c321d562c6866813321c5628e0e7989b84fa4332c49c1cf203961ce90b936123fd57660038100aa5f0ddca9749138962170c489556f86620b5aa97c46f08e24e5a992c03902664c949ebc763269d4ee627c91c58b6a1e2c68851c38cc261ca8d2c4ab2871468e2e193b8943f09e48d2486b8a165862417c8850fee44023aec77d09361a2a267c6e309d51286256852f02c2576211ec77d0941073e01c93d710d60a0411e9707099e073c2f6987d089622149a080a10e8f04b486741cf899e08f49eb9677056a4f9cb8382810d9a0bac01c8747025a028440087fd0b5220fc43f844b24f617a43ae803f04924fcc06980f306c6073c105475da38662bc36798a68e8f1b3443590ca899f08f49eb970705020bac01c91c530fa427a11ec28127160a049eb86cd10d601ac175803901320b648e291a303ba0924b6890cb025a028440087f90ffa16a4929888710fe112c22485f30bd6626cc49805124ba1d1cb0c956f042e1c7c267952f02aa287c11e882f0fda19643ae8674aa5f221cb0c84f524a654bc0ab8051298a129c32d951110ba148c87990e90966170c2d158938d9a435a8d1d1c505021b344358039234604b405087fd10fe49ec85651a3a7a6468a8e2c6cd238961fea3f81bb0e12082a133d24f04cd61d62898a6ca5cf050408d83c52e894986b8390b090d70a049eb82eb312600fc12482970d9a4b9c2f4886b272a081c9308087099603ccb7380d71f8161ce01c9872b0970c2c1878204ad2f119cb4b53d7a9764f5abdac495096a025429894db25861114bda57f189be536a9ebc6cd27ae3be2bcbd47f040d4f5ea5d93d6ab9308d40f2544392ee06ec3858578a7af00e4140809d10021ff441f88710d9a510c9eb975f2389510e3668281238a00e404e87fd10e258c480d5435825e42a29ebc009008a5724a8d52378616612a8e2c2eb2135444644387f89c1b0024baf4d5586ee56cc00581008d971e9497645478f124e843d687af15a90bae6aa91c52cee355417591c500ae38a4161854727e61b2c14097070d9e444475a8eb724a1151e1758d55238a5c1c36582b50d9e00e4c53844b110620fc9eb828130fa151a365cd55238a015c71482eb04a250d49b784810d963834c2e944329b218ec94f8de124a1383617591c504a250d491b826d052a383417f55ed82720712a1acd550586471412880571c520bac3658281246e))) (q (ReplayFast.packedGroup 6 0x1c9c233847700ba117424a849908f603ac0df924524a2388c2d3830b061a64bcac983df02a50b5e890968108ce11dc02e845d32e61b3435e822705ae187419f83fb080e1bb4a1c8500b2e75a0435382d0a2435a04113872708ce11dc02e845d29424f9cca881710a021bb43789251011e4484ad352e580724b92671d96f19c54b9697280a0b2e30a34b37596f8bda17c47e1596d80ae0b32c00c2f3300165ae24f837ab1db63b4404596989da2ab2cb3c7fd10fe5012357c6af044e5e72ae7c4f90b5e5014ae7974ea9f737a409794fb11620004abcd3412af15ceea46944b2e7552763b9949cb0670a3415b9832b2cb493c1355963854e0ebacb0d25324e5657e15c8273272e10649d740cd8ff2494ca0780ccb2bb04f443c595b876a05fc08480612f264daaa93c4b12a4d57360b795ccaba7050cae9470b8e161ceacacc17f0b4d655eaa6882f806a011c41758658b8229f2c09c28d2d8e20043ff85a924fe508c23998648a07170c2988181012a59dc35586a30b42140cac657bd86d203d25a7c13d2d4d2d2e137981290a71eccbde4317862e214c11f4b498c721cd420e86d906661872308c71f0bb218421ccc12720150e4e1cc8393169e2d241c88b4a969f0e8c1cb8b4e81ab034c06a80beb2ab1e9455459538a8e2b6298fc0d9021650fa437c28123851e4e2988793263e21baca8d29b080e02fa735c4bb1cd5653e094809ab29b136c06d80cab2971c2c0dd539784e65b1a40bc81710824e5aca4c77f07bd651e02b8339066e536416784812535651603184bb08bd650e0029268b25f14f41868311325d5e0e01c85e92f0565063be984e9c0f08cc703593f846a08cc6a2593d846a2952c9dc30f061601041528204b25b0a8cc9659398286548ac9bc273238564d61398e58ad630254187831108825ac271dce3b29263a9ac99c66309365632c98c4f912850dee09b837ab25f05bc08e592d861a0c2c3be814707c964ae93482b9267b4cf4171592984e609e47175927855a2912c83cd6102b2641ac92c2731b091fae37f87eb062d646e15c991ab2470ae4750592185723a52c8fc30f062201fc03c802cb23b39ec1198e34b2370adc6d35919808e58b2c8bc03d0dde1b74187830b05420834102824f0bfd645601e80a8b22700f4af44b11882224da4c4c41113112ba692797988337039c500419395d2066c0c98b5895d32c440cb8ae8b2230adc53b590f861a0c2c544ca8915220e6c554590d9ab208c471f5555aaaa4e6a14cc2b7148d092e37786dd061e0c2c14c8041049617fc106590b8bea2acaa12c0932849092e14c80410495642619c8337065e0cec6ea5425807a5092c83c157061a0c446b08d6702be047429e8d7cb20b09f48e1424b8496612a9f9c24927e55096187831108825092c81c15b0a5e5132084c53d0211640637f8f9294c70abc531524da49a52fa714ce291f7d1ef639787bcaa5f204413f952f2d25637609898dcb1ff5c243fc58fd8eb626d2c7dc50131f31ba4ab458f7829a27f2bcec5e10c395396c3e985500025e7446645dda9ca39b41a4425f84be17741118208b1eb09dca1558f38f166346c68888eaaef55dc41d58f1afca2222c77c7fd31db21c4baf5431893a04fca8b85370026045c08d840328616276c4e8882b00b0d8cc0252e5a5ca1ff2a8dc83f2a3554e625f9538b193126cc6457d18a625f4245fc8e3117d63ae25284f92e2a1e2cc74c88d117216222c5c2770b1559c601996708b170ddc2c5535d8a5204949ae58e78096557e252955eace308d4b3858e58a4a638ea969714b1c34a24a29886ca9bb1d7c3384631893a0254a8b8537027e537222ac60d046a17bc3188454b1bf0a7409e975cacf7012c11a967b27f963763b2855a8bbf177c335546f8ea219aa46ec657094a1a5c46d88dd1072222ca37951ab1b7612c14d97acb1a7183425286570d2e236c46e883911164ff4004828104c918ce3f48632b17712943c585b509f2163aab1c0372ac562c69508d18b13716dc27c8d0caf6b1a242bb5767919a19caba9cd2125422ce2b62d3ff114d585e33088010ff220fc4439616ad0b021c19985949be71984b428df2ac2f099400493fca4c317bc5fb4de58dd21e025fdcbfb1712078461840d781ae14125b0cceb11c2337a2c5c1d11bc9079613d81e4820713e40ad858b0a5e048c45a88b71026222cc5d810283b32d84a3d81d92d892d86b0b926103b359dc0ec82ef2ce90766b3b82b50d9a1b1c0ec8b612da23e1c32b8f851efe17b4252860d0d2e5cde46d88dd10fa222c225800127f95c1e2658d0c96c3585c5b04d5584fe35526eacdd51ba60d22b0bd6172cea0bbcb3b4181897e0602b62d70703b23e22b0bd677056a1b1c0ec9616ad4b00ecbdd5617af363e1a6b4cd691ace0d22a71cff70e5e3ff29f9c03f30954fc62f89736a6331b840ed52e590fe11328b3c4e51f0138a63c58fc696c307647bc42c3a8a23e120eccb6104da1b1c0ec96770586073c8b382491c51459eb628b618d8e4f9c0ec81710d9a56ecb3b82c505860ad40e780572e0e2d8487b989b215e4fcc08381b703624c64968961731620e2c14b83e30d9e1dfa5b0c6c703b21b34b3b82c3056a073cb83974b0ba21b3c31082f505de0bcc5b08e299baa38a25b0c43f215e00e45b098d3110a4d04050811f21e207342f892a117ef) (q (ReplayFast.packedGroup 6 0x1eb430b549d89365272ae7c39b320150360d997c29cd7089ca064cf59cce39aa399c73319e92c862568b20a73b171c9ce55bb84de5aea125d2bb0495549e24a9526ab5305e4c17556388d66172a70c00f2a2d2f0606f8bc081b7036ca7053e389524f8a1bcc30506f1237e25488de8c5f18943174755891a1d52a96c6612a5a21b245fc86d0c1a22fc44755498ea2124aa9ac1372bc94f1eb40803d0c7a5a5a9c4c1590b7a139429493892b7e4f1c453551f8946573aa61d2e92b5d50e6019967aa7ef0adc47e539d8a625662968c03929854a562da852f31d5495e26080c1059651928fac5c92191473614082732399479e000800524ad472e02e925aa38300ccb2851938cae54d4a5f4fc98c1a0ae49fc4de1807653dc2fa965311a136fea0797e5100d33de44488910ff61fdc40794a90af533c6136931a99cf195caf74ce1857626e266bd40f100a4f0a661c4ad2a3d3256363823a90174e7440540c7801e491a032c065018e117406f87849927071cbde81c8860712d41814bc18b2e518a4bdc75f0eca4342487d3e700ae5c2a475c4c900f120c609995628e4f139420dc27326350fa6094908085af47fcb9191ce84a35a5411cd3f702a508462f68f8482a7183432b84a50d2d01e611c82f304a201e4116849509da03ac2638153092e126423d8477056a08441fd8407081265440e485a7023e141416b8cfd2dfa1aec16842d789ca42e48b399712fad084611c82f30436084435d82ce8423094411c82f308fe11e4c8f821b24a2131c24a84ed0e461ca467e8db90dc61b5407580ed25a201e410884970efe378416b8dbf059a56ec9f380cb071606c40db81f507c50b5e1c684132ffe0b5a11cc1530e4e084401f849504a213b407584c708f6022c02b823905a21aecb6783e9080e23ac2828cfd155e141c55843e980b665b211cc211007e131c0458c250e4e125cbd6815325b2077424a825109da03b40c8806b05b20bbc17a8c932de6081438b85ff121e1b84376838d27a2589c1f48cfd17a60b5c1a9841b10ea20c411c821519e233842868ce68e4f084426386cd30ba1ae4168421184a203b42638153092e11ec23b8727042225ec36486b9192a06ec5e0924331312f0637686e71781325636d86d71783589c5ad85a092f70844a50872704a203ac2638153092e125424c92d9087e13b45bc823b12f6139485490e1250e42e24bdc97b26421b6c2f18cd527ea2f148784b7989da459c6614b5b8d5610243cd497b88f611dc2d08cfd0f8e4a82108c25101d6054c2828727092a13b407684c7092e1264035897b22ce33f43918cc30d921ae431c864128fe4c440dd96ef192a1b7437a8b79080e06c40db92510422336c5ad8caf075a2f02661c43f19c63352649c6cd0d9e4a824bdc49712f6076411d497b892e125415a897b2fae139485c9781215125ee24b897b02a609440758505092a13b4263849919fa4a84b7386bb0f9a1f6c67b8cc297832f0466a8cd7192618a40f08e23869a0c5a67bc49709320b4415693e703620f9a661c2b3198630624bdc25101d6054c282849509da131c24b86cd0d7233dc67e897b2b760b4267eccd319a2143466c4cfb8026006c0454cf7afae139485c90e50cae388a661d1932bf125ee36486b92b520944988947f0c82131c39384970d9a03ac0a98505092a13b44bd8cc316fa2de464accd3192a160c5e08cd5192633747e48cda992b33dc5e48cfd192a33ec2c28fc983c21e9c8e04b7d880e2df2711d7b92151330ebeb80f909ca434c86f908321ca014432b9548984b007400a808a92f703b40dd86d7262251fc24a84ed092e126423b93e700ae65440d881b7055a0e2c1f28c171f9243444bd91f5234247dcbb091ca92f713942dd8c248e4f094407684c7092e125424c847b08ee0ad4116807904360bccc0086c90d721c9c16a83fb080e10240e485a7023e13b44bd8cc32172479c8b38e231fe9479eb379121850a0a348da4e238b6a334a661d1b323b24a547f6497b89ca334c2dd85af1ffa479c8e082852cdd1c9e23b84f3b2a20b3a128c4c702a6023c10d82f304a213cc32686b905aa52849f381710a0a2c62279c4c702a60944279897b066a1414a508727011d25ee394808f300200fc044805927a21bc499047278436094417982cc89e7131c04784f30d765bf458c44f384a2131c047846185e64a4a128c3fb080e072a0a9c47700ba5a04233845d044e448426486a708c20bcc31e82d504a20fec0a94461ad02119c26486a7224211dc02e845d011e13cc128c6a7044e1c9c23d84772b4e445437692512bc648f20a9c05d08ce022401f825104da0cfc19884070802054c0e24251ad021c9c233847700ba1174128925b007e4d7c044808b12f603ac23084070812132423d84770b4e569c60fc6ed2479094612891212d021a9c17782d08c2f1e943d58cc285af58e465b4251a242119c23b805d08ba5a0423d82d704a20cfc19883fb080e10242008153037e169c353923d0dda569c279c6cd05a1054e233847700ba117424b8495093211ec04481cb002617542e5811d0a02054c36d86e906526522128c2d722425a04113846704a206c404782f30d4e0b52128c2d72242125427684672d02388c04784f30baa0944b678c1e84a3089c128861705a9307e60f8c190a2e2bd2279c4f30c7a6002711d681044e) (ReplayFast.packedGroup 6 0x3cc11e833d08ee5dc40db842d084a125c34584cd09221234333846719de169c21180d71452153482f921723b247f493a921a88ef11e4245868a884b018405f421faee211dcbbd85a680ff0d8c10f807f01e9087e1b1821f0aa2580210fc0ad07920bf41e5941b043e08b4206823d084a596c122808532fe1f7c8ed8fef0e8700e43a147df956e4e7c5594743acae09cc9474425815a0f2c1b183cd067a0bf42c284250a9516160e187df0879109605683cd05fa0cf41b18425087a1f7c2a64425815a0f340e1854c815b0d8c21280ad2d36154612180f48a9f5b744a78513127902b698080ac884715f406b85828743144c4a840ad86c6529c05683a132e62a5c1b18423084a0cf421a81c332e6144c54a43a1815a0d8c2118425067a10d40e1968d086e1e8c0db854f0aa21bf41d08743175e241c48088f7261a0c9c38b858510ce144c5b786f91705219e2118363084a0cf421a81b7147d16161f8934a8a9f0d8c2118425067a10d40e18ad70b0a02b6a2e8ac506c6108c212833d086a06f40e1945d0aea2afcb4683630846109419e84370f4610d40db997328ba153c0568b81194e0fc407e83a10e864d24433890b064e1bd45d740adad1a153c1b18423084a0cf421b87a3086a06dc0e1834532e6517418586f716da22cc31688f5074242d4119823723423cdc9e8803f064e660436d8717247e1f2c05648f5a8ba0d8cc038ca491671e8c2a786f72e0623d44598a93175f0e847c94b6d96da2ebc1f880fd07421d0c9838f92ad1b5a34211842506c60cf421a81bd03865174c02d805145565ee02b80bcb00b60145135977a16a09d4866562386b6084c11f4a43972618b462044259486108ca2e84250876070c0de8a2728fe588ac02c513145944ce3d887a716d510961b1830b32fa0d0421280f2a0ff43341388fd29f63189430f8bc494870d8ccbd8a4296ab3ec48664ad195a24334098812b22092b46866917b024644c2056c11f300a5a6cad1847716aa41fc05681ef005a120424485a69487047ccbe83fd2de665cca2e8363064e4c04c0286db0a9a290cad1923d0b06437a521c11f300a5a6cc97907e8a9b047ccbb854c947742d4099812b1f21161e897872f226516162898ae288ef11dc23d85a68b07161c2c18a430b0228ea2c1c5830b0a2b42cbec36332fa48dab44c27d2d11661e0ec846c96ab0d8c5aa598586c665eacc1c49d11b165ee0e180f2a24b075c1044fb1a24a3ec283fd07f32f63df2cc0c097012665ec83f8fd8b2ff1f6c474458795b22b242c38a3ca24765fc8b29123024a47cacbfd97f220604ac8bc597f8262048c897442386c6601c21156f38e4a0ffc91b4d2b8f561ec4695442386c603d41b183270daa0becb4d96f303ae48dc21180f2b2fb1b541934fb19f3a048c7d8597ba0fe3dd40958f809a531e945ed4b55864e1b6c0654b53971218b461a4b5196a22d4c3d58b549a4f34a469387a71a2965e62a8854f139965de2a8854f157d40fe030903eb2eb141c4a1597386c60fe419386d70709152e2a68a2b0a96289a2a6ca2f158a153456b59718bda42f210ec21d05120a548f1421d9f9e0a2c7fc4219843a0862cb6d42729225232ca4d5a508c564be02095e4aaf316d4c6b48f191e2572a3e4c75f15711ac635582ce8b5712342d587c90d6210242e4879a916355e4458591f8b921b4292fc5bb0ebe497ac81c75f269d640601a941ea34b057c8d258e98d8a4332ac9c5c30a6205dcbbb96af11de564ca6d586d82be62ecc3688b6a7cb14c49f247e7806a1f9c94e58e589f263a49b058a982be330a192c1f30649086610c802cadaf190cb6b58a78ea21e62a89c4df2a25626627c85b50a354dd601c937530a949e604a84c124f1617648280bf00be1412af7c36b288501b6019806c9e8f3d1c8cb95ef1e3d3d1ec2e91db04623d1ac2ec233046a3caabd2d36128a649eaa81c6612a05040e2518102a04f44dc0af9026ae775c548b554d5857a09420adc5b70a5e056c25197a52e7622d400394d4b05f110423657ff8a52639abe1c59729e5572637686e70a854d1e01995c88cef196c0e88677268e09a2b23d0cd06ee44128a6d14d2f86461a2adc4e52c8e156abf2c03b315137ee32d84a331c9179601581db0dda1b9c2f28dfaac971bb4b25537f896a4dfc92357bd88825ef2be1c5ed0be2453abdec4af09255c860428b2e88b32484016845901c2141207bc06b01ed5c2e0f090acad771b3c366841caa7700d4a9d4fc9a316381c8a8482d8cc23f2240bc81711ad07960f2882d24c559ee11a8e0a8ed71dac33e87772e41544e08f932296b712c42e5817703024daca898b5b26414bf60b592fca51b04849465625ac4a633a946d28d0ff258aa975c15b02424bacb15566f8062507ab32c5b73205594e13d940aaca31c443c3563989325a7a26ac4d709aa046aafacf650fe221f4b324b5b8dd214e45ad85a6aa27168c2d2853b16b54c1eafa9348a59b18b40f08852864b0d841925107b14e48d2644c377220d2dd63ec8b4887630c2c1b08348873f0ec41cf8c8896e71bec983951293e727cc9664b7196e230ac5b9858718712dc6b1c8b710b022dd2b1cc5830b0a30ba645c39107560e8c6454fb9a19a287c13d8fb88c6718cc4474f1b9e3657e611895ef846e42b278dcf3904663c6aaf1c5f52159473613e91cc8c2f))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac44bc893712b21eb44a840c78d7a36d41e686bb0d6a031c35c8dd312962ba41168baf1b220adc171884510861fec41c925316dd2ba635c80c70d6a1aec1e6894b1ba60c3c1858ae9007e082c2f48b35175f362c6b08d6b320e1064a224b3597023642574c6b9018e1ad46e98ae9215a36646b685ed17012ba635c80c70d6a1aec1e68dd30dba1bbc300832f0d7a0cdc4a5843d166a2ba46d185f517012ba61198ae8966b1b7437786011b163604cb78d6b046610645dc494b9ba62cd4116894b175e36041198d6c975f2ecc3fe887f24f64e2c8564b839d5208cc7214b359ba62cd46ee86dd09660cbc39b8b83175e20045d9c0390fe52ebe2d4884905c62ebc15b8da0975f1d7c9654b838dde1b7419c86f1067617449b1974b2642187c2ff84ef1b965c8454c4b35865e1b7439b86ef1b16360456ec72f0bfe17b456e494b807e5eb21e6c6b5018e1ae41e6894b1b0a3a9451c965f1b49252e4a58b351a6234d45c0d263119a235c929928b26822dbe8f387f2966b2cd45b78d60966b2cd46c08b6fa66e5e3c4004b35846e2a5615b92632efe0b8a547c339066e0cbc19d85ed1aa526e62f68da2929717b46e543cd8d7a1ae435a8e5f1cb235bc1e6929d0ffa21fc94440c78d72031c35e86b51cbe39646b7865b2ab638bc4a592b90799252e72c8e5f0dde1b74a6c85ff2f65031e35a80c68e8720e4a1540c785b21ae419c832f018e1d0c12e97ad13711d0e37786b90672031cb58861f0dba17fc19786bb0e6e0b6404a80572cee25e43558927129a25644a58951055a189cbd68ea91b0208b43d68742818f1b7435c86ef0bfe031c16c8339065e0c2c547803f04ae0ab45228a6f14c217b4b854a8f801e2a3c54a4ae98bda0ab45c54a8f865e0ce416c86b904ba1b7437785ff0d761cdc260929b0d4e2a6411b8a8f1a612a6652c8a570c4e295254ac6b91b9526e62c39926818f1ae46c289b91aae0cbc19c82d904ba3a94924896d1c7a0ad406397ac93733a94b3b82b50072595c4dc88011c7a212401f82e3045a5eb2372cda91b3a17b454a44f189321aec2599425066e0ceca3984f12cd64d5c281818889e31b74b1e9675065e0b64a0686e50676024c19b8311007a015cb3b874d056a1cdc375877f09e25e547548e191d1a1d7c20c89ba89e358f436e86f1067652840da81b109e20ea254ac6eb0dba0cdc197830d06160e343b084370f02331c64b838f19592a3e6ab865b065e0ce419d86b9066e61ec6a94a398d6a355a2c3d5f906720cdc197833b1aa608cc6a0454f8dde1b74c9d860489b70104bdb44d7963a11fe2658b34879b1af46a241f98072129cc1941f182860aaa08cca8f071e2a6207fc413321d03f615b8ae928d102b607f95b2814b32fc3d98d1480ff2b5456b87a515b101eeb2d998500fe02b41e583bb079a0d8caa781b7084210b496781f90406029407e807b023103f62ba871709de110c29984d70aee11fca6940a589da02b403f80a5330a553c2168363259e07c4101854f03f210840db83cb07760f34104811901fa601208cc30b011633ec02d93d1022a5bcc08c40fd80f62a5451c893f15862afc54980fd0c8600b4286858709b62af254acb6f15aa5b7454a8a3d0a12190c07e8ac909b6161a5b7c5070a262544566802d329a136e26d95a32479153e010801909da153a5b6c1d9010210f2558c46b087d2a5e3d28a5c8c0f51843034a3fb07e38848824a2d87f60bd421e4423884609cc13c919693e70ffc3ce466f93ee19bc7c044cf897e109203fc07f2cb512467ea875f1fa501fe05683c900fe580438c849106c60c2c2a580f30842133c928454b807e152a49ec2751fe119be7bb81251ee9153613a89f280ff661403f408187fa0feccbd407f814a02b41e4893d015a0f2c1e68209014a020405683cd15622ae403f866f16da2b7203fc49100fe438a052c70d015a0d8c0524081815a0d8c040870d014b28b40dd4081810202b41e484cb12790206b2d8a3f330a2a5c248807f015a0f241e58081014a15348ee82811f9915361b1854c96db144c5604a97815a0f2c1e68208947f0d8c07a80ad2a9e10840db81c3147e0f241e583bb079a02140408a97004e449408a96f3023248da54bc0ad0792553cb6181c3092201fc1e583cd127a08245144a418f621e9c6234a29a24228a251fc0ad06c628b621680f294533fc41438fbc927b29b4539851314d123d6b7b8fa284c32ecc1308ba2916714dc29980ca89236614248455184e627ca248d65b015a0f2c1e685752c020f2401f84910a97090c8924491815a0f2c1e683bb06165bccaa781b70842494421697650233605c248407f86160d8c05683cd07760f2c1e4807f2de6154408c80f2843f4b8410f8f9b025e440a10fc54b25c10466bbe81c3036e1084928842d0232087c248455180fe5bcc05683cd07925df41e583bb2972070c0db8421085a046410f923709231c8c39485831bee3a8c2a8849090cf0d14738407f86c601fc2a6c0ad085603ca2a5c12502523eba11ecec11fa208d47db42098a9a152a03fd65b00fe02b41e4823d2c02075c01f8208847b1ad411e47dfa11a1cbc8434585a1ce04a47c545518aa2161407e8a2b0f6228ba2c2ca990f622a522a8ca3d0f622902248ca2d152e03f451f44239f9a09bc7de423d815a0f341e48363067a0f2c2c286c132fe) (q (ReplayFast.packedGroup 6 0x1bee3d497d288e33ac46c2841300824334150984a88bf355c6ae86eb0dba0cdc1978d47086e1e0422f438f808e0cdc375879b06720cbc19d8845108624e4929940f122202d4b478eb502ae11c4255942306b73a84b578e948427031c19b833905aa1fac53c41f7ad0207dc10980c70fd60cdc19c82d508d629e20f8d63d03e259d2109c0c71d4e368c73d90ad2b7620fc40692a483ef01ac03480c7007e2dbcc25868503ee5eb40ee8339066e0b5437586dd065e0c3418586c90c8210dc3c0821306b62e5c6258c5318be318c1a686ff10b10d6e186830b06b60d4c4298c5118b2321c641838f0df620d2429c353061a0c2c4298c8118ae313c10a83950dfe0c5a429c30d06161ecc42990d1072a31221adcb95173e214c5d0421384260b743728e7305763672109c3370dd61e6c186830b042633346488ccf1942332c5df835b0dee21661cd8835842a0c5a109c8591552084c186830b106a323464e834d0dfe0e6c18b48358dee588c3d2883511f65c0a42cc30d06162e9c5d58bbb177a0e6c36541f780d22dbc01f984b0d0a17a415080c703ee369c6d28d610cc255620fbc0c700fa361c6c286612aa25d9a03ec0c71702470c7564069818e0ce4197822d16e601a412e968114fe031c197833900d2097412b803f066e0b5436e830f062207dc265807d010a1cec3f596dd1506146450242b19cca183472541f785620ce403480c7066e0b540fb87ebb236399415e8d9a83ef0cbc19c8257018e2dcc36e88590da21fac5f68c6d18d607dc4cb47eb871a077418587db0f9a1f1c3ec8c4d18b631c46378c6706961faa42cc6c526722662158c0c716e60cbc19c806904ba5a04116833705aa1b7415886c52672216453f8995323626666358bed18da1a144cbc62718d1265619c833705aa39946cd97331c952166197833705621b1421b80690dba4ce437580c70f360ce412b8b7304ba5a0401f822d05aa132c03e89971cca430c6cd8e591c96216430682bd1329265e1978337086e1bac3cd833905aa646c524899713323ad47398413274126663068e871b3e216425683cc932f26644cac99b12f10ac60638b73065e0ce4034825d2d02095c01f833705aa1bbc36e86f106760c4456f84cb00fa17fc39d932129120ac40fa8b833236267c4cb850d13292e0e5c18e5895bf01a40638b73065e0ce412e968104ae08b419b82d514fe2b7c0fb8ba91cca366c725860d057a2fca5d4c1f7018e646c52f4adf818e08b4034832f067209745b9968114fe2b7c5c1ce651cbe53947254adf95be2e0cc2a94e511ae367c425961495bf0ce419b832f06765a3c2f68ab2952b53946cf4a7f9cb229267538da3152a39ea034c0c716e608b437586dd066e0cbc322864f0d921b0453f824f00d2399475a8d59149210dc3c080ff81fe39ca524ce651326361c94e88011092646c171499380820a84a44464d893259b222fc4130ec2318a034c0c716e6191432786c90d8229fc1858069095e117cad0864d13260a8456f49939492397a494c66b2f7919360638b730c9a193c36486c100d212bc22f8045045a0ce419b82d5125124ae15d84ad2d5924a619b86eb0f36646c1718a8315022a14422869112725ab46d28da90f4a5f7a034c0c716e6191432786c90d8229fc1278339066e0b5419d831100d2264cc8d892b125207d452f499386720cec03483111b362b7c15e8093132607d45f64ba58f4a1e9c63a4adf9b36470c6b74a7f86720cbc12a9681066e1bac3cd822d05aa0cec56f8a7f2d1e642c71f4a7f94fe2e0c2fa8d99152a38d25c1cda5152a3a0256fce651c5e397c2fa8a7f95b629fc3498ade96e718f488a4b6f807e5eda59ac05132c12ba6466928b2b752b76bf987f8952b014425382bb2d590d461a88b7294730c341858ba707362eaa372c30d06162ea4186830b072a0e9c5d24299818e0ce419b82b92b760b3c5c28ba325161a244218ba10f520b82063c6b505321ae436e8339065e031c51c86bd0d76097439b8eb11d4a397c11b872f14b1031e35e80c689e31d9498b40c785321ae406386bb09e21264197833904ba1bbc36e86e5149259b43008e2f327e17bc52a4a49a1861bac36e8337065e0c3418584370f0239243b08119321d1b9619786dd0e6e126419c825d0dd60cdc1858a952cda10dc3c086e5046e29645248a4b14b60e9c3d990d0952b1bbc36e85870c0217b452a44f1818e126435d832f06720a6435c825d0dde1b7472c84f12cda161c30090ad129717d452a44f18dd61b743c084f08dcb357407f8d4685331ae437786dd065e0a6435e86b50d76397c72c873715ba430a30fc65b2f7d0f3649596ad008a25e214cc3cd015e0b6437786b90672031ca12861f0dba0cdc19786b50d7658f42ff86e504ae252c0a18149027a0b3414c9425323a2a5475280fd21592a56b1e811f0466382471c93891bcd252e16c832f0672095c36e87370dd60cdc21b878109e22a641198b8301fe38ca372c6dd0dde17fc05782d9007a1bac19c8337065e645cbd682cd086e1e0411684f10dca03fc75885ed056e29fa372d0cd0bda2a52278c2d9065e0cdc21b8ea901fe39ba1e6c0c70d721ad435d963d2cea0f346d48da51b460b6437786dd0bfe1b942f68143079e2a8c20c8d94879b0cbc36e86bb0e6e59d4b1e86b505b200f404994732b5a13c402b940d0d56) (ReplayFast.packedGroup 6 0xd6e19c95e70cb60cdc167832f06760c3499b88010ff216a442492630bd20794c9082b91c0a0424742971732450796187830b14be0b8cbec82ac81df0ce419b832f067605dc0b58df51c0634ec6b48df109521494a45409180d20cdc0638339059e579cb3b86eb0dde19ac03e8db5012a0cbc19d849526fe148c29b80911c0634ec6b48def15ba4cda048c07d00d20cdc0638339059e12d49b586eb0dde19ac04a849526fe03bc29b833b0a6206249b185d1248e003caf396771b6a0cbc187830b06b606dc1c786d104ba1f547ee82af040a2d1c2c38e33012239bc2f781e4871f1b74378833b0c9663321adc65b061e0c2c1ad8fdd31161b4415686430c9e082a1adc30d06160abc1c98d471ae6432473493371b921fe2077c3370a6e0cec2988189061a0c2c0a3856303660abc5bf8dbc80fb01a425a8095018e1bbc3758339066e0cec24c835b059e19ac923936b26fe003caf2810f071e03bc969807c81df01a425a8337018e0ce4167936b248e003caf2810f023e148c0ab95e71b6a1bac378854302ee166c2c9845f01de356469d847188e2352222fce251c1e11c46f140ef893201a4aed8337018e0ce41679247001e579425a936b065e02a4a06811f02ae579c6da833b08be097426d82371496294c0d280ef1401136e7538e7b1bf211c6252951888bf1b7419786f10676192c27580f5165d0e3e0348337018e0ce41679247001e579425a936b065e1264054940d0dd61bbc335809526fe043c08f852302ae579c6da835b0dba0cec6ab8ead1bfa3a0415c8661094a54dc44488db10da1a6475286c91d624f5474e81770a62164c70f877f2bb6185c20c864b18c10d6e19c833703ed0b566958d2683ef0b3cb3b407d8a620622034c0c700d201f47328d9b03ee0b546a2835b071e35bcab2929c879b18a47b2438f8bd2397c26d85f51c5d0d6e03e8d9b05aa351402380c71cca07dc72f8657095a1fac05a955d100d0b5606387eb018e01f473281f71cbe195c6cd84ad00d20cdc37582d51cb21b243cd835b1c965a0430586370d2e2dbc46d8e2f0bea53f21add0c31cbe195c1ad88cd0ce617a42fa8b6f1c5d0d6e32b830d0622494c44d97f32bfe4f5429181571ca60474b578deb0a52394216ace651cbe189488a968104a2392a0fbc07d018e0ce419b82d50dd61b7419786c10d8a445472c879b21861cdc3f5835a81ff1a14c25407d86720cdc06382d50dd61b74197833b00fa03fc312991b079a07dcb4786c50f361cdc1ad8eb483ef01f407f81f72d020e3c22f9275238635d222fc0c700fa03fcc8d8339066e0b5437d83cd00fa07dcb4080ff0c4a01a419b80c70dd63a04362993b0f363a1c71a991d05310f36063806900fa03fc0fb9681071e646c3128339066e0b54336845f095a11c4049803d0df60f34bd6991c8df718345404471b0aa233446b889b32c24d040a98001013a35d222fc66d0c4a0ce419b82d508be2dbc2f484711702361a238c03d2f59117e33686250dde1b743008e3f046617bc5cd438f80fa07dcb4080ff00d20ce419b80c705aa367cc8d80c71b4e18345ce8bf3046636645b785e90d0a36940a994fd11b507de03e80ff0c4a01a419c8337018e0b5437586dd065e07dc1c78da51a6a1b1411b879b0e6e36a43f58ba313322e7c26587ab17310e3e03e80ff00d20ce419b80c705aa0e3c11b87eb148d0e3e0fb807d01fe189419c8337018e0b5437586dd065e35646ab82bb0d8a1e6c39b8d5d06b72664265830194fa2a0c3d58a8483ef01f407f8625018e07dc180835b1ab22a3c69883838cae19cc46688d724a64d04939800101390d6e11b80471256361cc8d896c8603369c69a89b91ac2084e926929c83ef01f407f8625018e19b40348339066e0b5437786dd03ee17fc26d41f78c4a031c2c381f7042617bc71f960b1255084e063866d0c4a1b7437786010b0e646c5cd41f79b4e61dc69a407d9b22031c19c86ef0c46445436086370c1601a40fb942516de01f475682b71b0a38f4256969880fb031c1098d871c7e17d403e4213857612b432b869711b61fec49c8bb329ee35b20fbc0c7222a1b0431b860b00d207dc6ac8d57057612b432b869710de236c698893909b653dc6a041f7866e1bac06391150d921e6c360806906720b54197833b071e5a3c75a81f71b0e4a743fc9253100216a43f5865b26062444a1184ab02ae0d6a0fbd115066e1b0419d8339065e5a3c31b84db321a252c71f40ff80d2031c19c8337065e0cec0fb80ff0d921b147538da31aa63a9415d84ad281e011cb568807101a161c3fd893910920b9494e8d8109b601042f4984b0cf24a9c15083951cdd03fe0fb806906720cdc06382d5065e084c2658383060210dc6c880ff1ab20aec22f40ff8dba1bac3c0838f01fe3ad21c1c339066e0b5436e832f06761b047538da31aa61cdc75487eb008e198453e8a830f564bea180c213098e132c0fb806906720cdc06382d50de20cec36884650c964c846898d910602355c1c78eac86030ce419b82d50602356432b886f2f7234c4b368d4086030cec3789321071e3a147e083012fde0a8471f4301806a129c1808d87263633dc4358382871f011c15d892b071e0b94118940f100e20343fd893911c64a742388e431c7a1064c4f8b211c1238e43d785d114f911c6238865716421bec6c5938d09b5))) (q (ReplayFast.packedGroup 6 0x3ac411a8bc50be22f742658bdf0f562f52052cd630502002a034c0351192201c404887d10e20f34225400b81fe029400580c70dde1bac36e8337065e0c2c36686c70d9e44547528eb10f361cdc03481e52b2a0bcc17785ff0a9e081c1c7862717ed01a600586cd065e1b743678737066e1bac063879b049603fc36390cd1d623a9488a80a503b207dc03486ef0c1a153c17d82f9052e180471e8bc5046a132c9638be50f5a2f822a7cc1d188a310c26587ab1865092e00580ff014a07640fb806906720cdc197833b0c0e153c0f2824b0d9a1b1c3678ea51d623614436860d11121fec94c8e1f0cc222fc9fc8e9d056a5dda2a7c38d001603fc05281d903ee01a406386ef06720cbc303862303ca1b34363854f1d4a096c71e82350c1a1b945c68be305f628e2303c38d014a002c186830b2b2a0bd41778b7f0a9f1bac36e86c70d9e1e020f2c0ff00161b1c74040ff80161b34052800b03ca0bbc17c9247001e636c197833906760cdc00580a503b203fc2a78d531b0200c4c2f806881ff002c05281d901fd153e00580a503ca0bbcaca8dc30016079417780a5248e011419786dd0d9e1cdc17c82fb018e445403486570cda076437784a50c1a153c3008bc509964ff444788e30d2a183430385ef08aa34943978d5c8c0f390c3978cc88a9f002c0f282ef014a491c00782f931b5079600580a503b203fc33686ef0dba17fc19786dd00161b3c39b80a5096a031c88a81d906720c2c6dd825b071e079475492611c850e3e61e8b8f17fa310c16ac6292e15079600580a503b20ce419784b5061636ec12d83370dd6031c367879b03ca31046008b9314865c2a0f2c00b014a076419c832f096a0c2c6dd825b0dba1b3c39b80c7222a01a432b866d0f161e943d581e5151e0b545e284cb16a50b56186830b215a360474b803317f625cc08485cb0b86087a0f2c32f0dba1cdc3758bf7187e30c474b85c30efd0296034800b018e1bbc37586dd066e0cbc0f286cd0d8e1b3c88a879b0e6e5a0405293f32cea18041c786fb27ea30ec6208c3d0d261eb45f882f5182502960f280c700161b3488a9681065e1b743678737066e1bac3cd86c700d20bbc17d80a51b4a3ac47528e810c1a0af462f8c850f5a3202052c00b03ca031c36691152d021b7436786c700d21bac2a7860727ea02943ad87810cf20a74466928b05aa0af454a42d59b4638ec6c040a580161b3430381e50d8e1b74377860127ea01a436780c7222a5a0437d854f05f20bec1978737066e1bac3cd8339014a132c7d8862a814b345c16a80a48df73aa4a728e868c0f002c17c81e50d9a181a315c2bd1b45153e00582f905f60bbc0f280c70d9a445419b86eb0d9e1e6c363854f0c0f00fcc6d454f8dde1b7430093f509b70cbc36e87371736317463e8c7f18f61eb43158ea888bf524c92788c88727240c94e435b8f5a2aea0f2c00b0d8e07941ad838f847636121adc00b0d9a07941ad81cf1b010d6e03486572572002c36381e5047634c20f2c00b0d9a03fe00586ef0dba07940ee86070d8e0ce419781e503ba096c01d86dd01fe1cdc19b86eb018e1e6c88a806900160d6c2f88bc517ee61f426582fb053a07dc7588781046a03ba1adc03b2f763a920f2c00b0d8e0a640f2947b21590a66a3d8e3c83ef1b1c6ab41e580d2002c32b92b928f6350207fc6cf001501a60638dd88017031c19b8069067207dc0f280c701fe002c3608ea70d8a3ad419786dd0e6e0cdc375879b222a36d419c8d5904ba08dc14c84cb0e5e2e3c5f48bd70d121e9c5f3429989b62f120f2c06903ca565207fc337018e01a425a833908be0cdc0638069067207dc197833700161b141c7843d0d821b7439b86eb018e1e6c88a8db50672097407f85870532132c1ad8a99065e1b7439b8e191d52106496342999b6a002c360832f0672097407f85870d8a1b7439b82990726136e3428b8687271bbc19c8337065e0cec7d88e7b1aa651d46c0429980161b0419786dd0d8a1cdc37783390a9e3ec414c8ea8871f002c6da8069096a031c19c8337071e0e4c238c2cf26d50e4e19783390d820e4c12e8497096a133436e86c50e6e06d423895e501fe1bbc36e8339066e0cbc19d86051f6239ec6a990ad24da3602238c339066e117e00782cf25350e4e25a8497099a0ce419793e7328e06e4b69438f80d2031c19c833703ee002c360846c86b70cbc19c800b0d82097426586dd0d8a1cdc19b86eb018e1e6c6da86850d062e245c88a4106b50a6619b86eb018e002c362879b0d8236d414c90ac81ff03fcbdb435b9d523a1c4168d5c83cb0ce419b80c7059d03be9638be70f521ecc3da8d20812300c4c29400b8016642203ec03930f9002e0348337018e0ce4167967700fa36d425a95e7248e4dac0078157012203bc1ad800b1a9a648499b88010b52212493185e903c9002e294812900d20cdc0638339059e59dc32d8db5001611c46ac400b9b6a031c0189337136a2004b1d875f107e002c9348e851d6a4f043648ea686b701a419b80c706720b3cb3b8d311b0e35d46bc84a50a525e1ca96875f071d03be06380691b6a01f419b8339059e59dcaf384b526d602440779247001e1bbc31186eb061a0d6c6c38d751ace0ae40848a810f4235f43068a850f160e3e6c086c91b150d6e32d830d06b6356469d8d4d1a7a04249cb98ff1aa1) (q (ReplayFast.packedGroup 6 0x15cc26f87110f021b1cafe90c298870cd499a4c3faa0a147261dc6db1bc9040e2db81029853011c6874c1d84e60ae44b64c138a4a16c4b244be18a4a16bcb244b9b97c22e6c09681311f0130063e883cc97fb434414490c297e762f48254bf184e61f9a495c28d12560aec000929097db621ca114be3894a4fea5b7c36d16dd1efe3a487070f7e1e025f0ce4f1eed2f7696485150a3230a25dec7b30f5a2faa5ddc7c105a52e6e5dd98b717363f625ddce4f1f4d2ee629e84bf32b12ebeb22889487fb0ff41fd936a90a32144ae747d38ad61f4c97b410d821a100c197432587ae0c9217bc36705ee10da5d5c1bd26a52ea61b382f708692e9e1af83c908692e8e35d86b90bda462a5d0c5310aed1c0eaa48cee862f1c0c0f08316973f0d7c1e48436973b4c9cad84b9b82623df25cbc29d2ce92e5601b828f01392e4601d865b04f64cb25c7c28d056e60cc32d800500020994927962c971b59dc10d973891cf14a488d455184da59d42a6c54d0aa2239c7e14b8784fe65da23dc48308f613325c1c4e52c912e0614283b696e700e4cb387f296df086c1e34b6b8be208cc39785878b0e11325b4c5ed30d514ae29587ec8ba7174cb764079abb601e4b3b4b678c1a34325a9c1c930f21cf407a4b4789f216d43c58b60847308e4a4d4adf8a46625256ec23327e12a5639798988453188496c8229248d2a3e30698d110d92a163be87750da12a0e17590cc95031d6c6734a7fa7be4f0a53ec7f324aa49ca524c04b291a128c30698f29487348469187b31989290632d827b0ce528e63bc82a308ed13ae38884ea8ef31db43bc9358940b14943af94b08de309bc37849b9846200cc33c499f8e964bfa432c65b04ea4cb240fc59b2c990fc61f8934902ce207c432418d87fa06324cdc525095255c24ccc38b07c1265e29896f4932b4ab45fc8993801e252e177929a92231d7cc129902920725ec6824383851a0e0a034c8c9101a238c33082bd095a01a434b408d80ba11a404648fb850e42d246ec28704625aaa46bc1412ae922fe6cb8e671c2114e62588539092521ae2728a7a90b321645b587af16cd21663d687b716d1214e11b96aa906b12ac15d878b0d351faeca881888e1b011ca9d46fb856e5e52378c2b91be51bbe30682b911b91b963b2954d09ca577a36ed33d2b7519e60238f65100a49ca315c7652f89034606880f28c0f196c13f93b48c0308d4afa45958e5e161ea4788828ad3222cb4a455d8a8a27dc9be454f84e6650cb2b44db807204a429495be8987010405344398ad21572203c1b70b290f361b58736878f101cbd0438f87b24b8a1b2c3cb08710cee3868365065103860709602865f0f1caa2430f8292548a186c013022d0c2e23985af2bd50bc6178805b00b26042178c0890116091492842b18b6a63aa14cc657095a0bc214bc27f03d307442fa865b24f65f940f4888307365d52131c2792385098615e827905d9092e15e979a83ef0af401b827911f9079631298bc83c717d456040ff8eca156a063c467146d02f639780e7142d02963af8cda8017029406381e31cbe02f472c800b04da03fc717828104fe35bc85a804113261914c2540ff818e02940f180ff1cbd078e05280bd018e1b0472c40c7801609bc0f180c7017a1b0485641e3801609d4063800b04de38f2063c0c725761b0405e80a5001664d46c040c78016031c04c81e2818f031c0f2800b04da0c3c185824b0c8a07dc106424b801609b4187830b040a07de02082751b090796052800b04da0ce4197825d03c9031e005826d007e612c12780bd014a002c13699352cea360205ec00b018e09cc005826d03ee0294063992904fa189419c8337065e0c3c186830b216a1ad43628039059e3994125825d1a8a0814103800f0bd21a0c22583df04c621ec21e81b324a602f44648d9a849718940fb80a50d6a4454063800b04da64a401c803f2d02612ca4482b1045a17a44fc41f7818e029400581f70502397a0fbc0c70132002c0f1c28d3249031e31280c703c6092c052800b04da0ce419782751ade07dc717424b814a002c1368339065e38f46c281f783ca59d412e41e3818e078c0528d6f257638ba0f1c337014a0ce431280c70d6a0b3c88a81e31b0e07dcb4096771aea49d46b041f78c4a031c35a81e31b0e0ae46b686c51b160cbc36e8737066e1bac3cd80a5001609b419c82cf061a0c2c12e8d31040e08dc3418261173e1e945d041e38c4a0cbc36e86c50e6e0cdc35a80a5001609b419c82cf2cea097495d8e3f1c86161c15c872f173d031e06380a5001609bc13b8e48818f031c0fb993903c507de052800b04de35ba0f1c625065e031c36283370dd61ad43cd80a5001609b419c82cf222a077412b830d061610f41ef868303c607dc3f541e38616136c0ef81e3172907de31280c70d6a4454052832f0672077412b86dd0d8a1cdc19b82cf2cee64fc54c40c7814a002c07f826f1cbd02963638dd3018e02920f2c6ef0dba0c2c2ff8206818f1b3419786dd0d9e1cdc35e91150d8e002c13686ef06721bc419d967528f6096c9258601001e031c9fa81e5215a38fc7218d41178a4a24c7084c3110638d42d494dd0ce2581c27798571c71079606380ff84f6002a063c6cd0d8e1b74377947b0c02002c1368339065e59d412d86cf0e6e0cdc37586bd0f3644546ab82991d4a) (ReplayFast.packedGroup 6 0x1ec404889b287f326cc1fc8371135a192c20e43f992b60fe428a89ae87f319044d643bb87f20d7c1dd843685ab165c0c4420b899626b20f4c025081a07a43c487a91266132c4e44091899602420f4c025081a07a404881e9004a132c24541e983d2082c4e4864712c9082e0f4820b0c962722105c1e913f611dc4f888e91392248c4d289ed0056005c4c1820b05a911de31c84768c83192cb8e41e98d8600943da891f0ef25bf4324864113b6249c0f446498c962712320c5e9130200ac00b88e908ee082c4d182d513b907a6324864103d1249e34289268d871b0c012496592ca60ba499c779137e26ec3d389b2925f1c943a4800b26b1249e22287090c8217fa322c645087d1946328820a87f70bec21d42cd87f60b3223bc445088211da428c71109dd1ece325893a8ef31de44fd87af13c91de63da87a913d1122e24589f50f6e2792169c40b05a51c3e327893a8d871ecc4a8448b8f661ed44f044778d4a186a14dc33325650836392874926b107a6222802b002e56ac3848604812326b44e387b3139100964eb90f91472009414d86c3126500964eb81e9004a401c04886c72185024642881e9004a3b4401a900313ae401c38798530d6a4022012c85113ae1c3c012848908f20834861848b08ee02447af918f2732247c3f898670ff65784913447785362ff4493409190a24a1c00589d70e1e0a6cbc1847712ce1de404886b51d6d122e005802510a2083486189d70536122c23c918b1eb63aac91a892f0ef21a2c2f48bf0841b275c10686c72469083622089d70e1e1af43638c950452083491c49d793d6073c4eb49eb93ae0a6c0f4802b002e27ac2f485ed0bea400c9ee8fc693d707a44288ed1006a112c44287f703d21c3c4288ed1006a00949328fb493af430c13a829b124d26261398039056e52624b8c813107235524a5c377020124be5fe90c30536009449790d09267430c139892690a3247c428492f8876262248fc4cb1275214642884790902133423589651237110c22089510a32143448d9627128521460158017003e00a4b6e46fd8576195c97d429b83d23e2c14d848908f200a437e8cf109be4b9c5e38cf08dfb4234136960d0ffa21fcb8789eb02420a6c4a5838d123e24fc1ed83d5079e0f0c4aa892f126e24cc37e834b10a1252e0f480250a8a05345e3897085db0af4176429b93ae430c4a5829b04da1af436386cd03d23254801900729ca40224ebd0d103d2009416c843b13ae2c447da49d7804a0b6421d829b21a209b401c960d10021fe43fe884924a6221c438887f2636112c49b841113ae24ec868802505b210ec49b8411053609b40f48445003e110492382b505c65ba48c89243129a18a48c5846b27923c5a4ebc025201a4a948c886b51746463a14dd0d104da07a401284411fd645d4096803901421ff443f89d7088207a47f5894b317a08eca28829b2361275e4eb90c29297007c240894a94733e2c0f4c02503d228e449b8479002e02a405395072d9528e60f4802514720a7c1538c16947311e400b80a883d307a451c802508f2005c0548be1014d07a6a3d81e897c35b2c49b4a3994722f8432690d097c30094a3d8be0982f43445f0d0c30822428251cc1e9218642ccbc890f883d311e400b80a904da0a7485990d103d243e24f7c719065527ae01290a093af10ec58849d58be2471a35bc6b70475257611b8678841b18344a6402593aa009410689d7305e2714283851513865b7c4ae49d793aa083460b8f8b0e1e275c01a848908f21ae45e390fb30ce12943f888892e5d1c3e22090dc841b0094220820d138211b44ea864b0e1d275e0128efe93ab17442e5820d0882275c4ea920493af110c22084ff13aa64c490e49d589ca24fa4e8d3f52799273e0a195e492cf357c7af8a391e4d083626f820d1f1613b4624811f028e434401c8449110a4d0413e80a0841b005c95684ec804b00942e884ed0886110401285cb09fe1744106801712ce57947f58ffd178e60224b3c443088200942e584ff041a005c00f8be1037e272c044808712be248c28889d0804b009423c8481099a11ac4b28c450e1f273438789d092cb005c00f96cc8e1f110c22085190a1a257cb1389ca804b13b4622847909021334235820d088a110c22093571fd6400c012971d0e1e1ad4804861b0c1a27744f785190a1a259cb1389d68e1f400c22284430882401c96185ed13b627ac28c850d12ca589c4ea4025a0063634005848908f2111401284810ae21dac80385ed139e1c3c2ff4c45841a2f8260bc4df091256645e34be1978e4d5c7c5420d841a13b449f8bc789ca439a1d0c4e509b50bf61d096dc841b2f8408f80170886007c24085d126c6051c10682fd017e55b40b881b1010e248c1d442fd8072110464a8bfd01421fe43fe888710fe4fb481090dd0056005c00f80292c32141cb6e420d89022f840a385d1003e15b410681b1017e311464a8bfc841b2f8422184ef0e321c5436b856d028e434409d85d1013200ac00b801f178e021c17e8c4504da083423b8c1685fb0bf45fe8c45891211e49bc4be197c231246234be1923e311486880990052161484697411892439c5f084e5099627025f0d0e721de00e4272997917c13126244844309da13bc3889894988f122423c96e4988b247cc4480290912049c1c6908d023611e4c4a85d10e9e)))) (q (q (ReplayFast.packedGroup 6 0x3842824c4b883216fc0d54c4982ae311e25184f90b5e5d3a619d76f186531161a1833300b6032c3a64c33ab92150c36d860497e32fc41198ebe8f871f0cac74c179e3642d2600c4dd01952ff62769167144d2fc6afc823c97c73bc40998ef497c304a47744bc784e63bba5d4c24913611f562a787d49747525c24944f389e64a6a5acc12f21c9216642c8b58971b0b7c5504b118ff65c12575cebb2e2a3e0a571c8e32f5d1d7624d95b685bb29e416e8a9a860f0a8c3ae4269860e09a256ecf7502c23e0a549c763219928e62888ab692b300244ac49bb8cce26ea42dc6652fc11cc6330978889ff136427f472d8e621cb442d49fba4ea3dea4ecc9d91e4527d629a849293e3004ca5e49ed8a4a2d2a4f5c7d1100d27a609993d693cb4ab4009849d2baa14dca194957827e14dc24e98c90aee1a044ab94bc93c3273486649ddb17252f24edc49f32290c9e198832693b3076482049d792aa1ce2300c0350c01274e16c838d082210ec5da49cd8c1a247a080c27102010fc630683f09397477495d919693930eac76d40a7807a127caf4814f014d271e1bb8a92934b269477649c5aa6221ea4e1c4e51559270687195dd1de904060ac8377024604024dfc1372929246e2f6891a937714ec24949b7a36e0a5c8fb49b38876265c54d49af83b2405a3a1c74328d126b60ac9088934b076480749a38bce4cc24cfc8391301265e3f190c3082a42d24c1c03d0126548425f805726de0b3c9498333044203440434981a09656ec8374979893a024c4b4c531097e124a4b2c67f0925258e0408ba892c3036c08e474384de0adc3a188068e4319ac24943058e3e1c842284269860a09a24afd2a5057655524add71323b9256615c951c925f494ca8847e388224eea1f8c051125d033e3f180cf07e11c0e01b908e802f005c3814955802e267a21cc0170871037600b80dc844b005c11240e1802e0382068c01701a1086600b821892a3005c93c4459802e11624a6c01724dd251e00b99329287005ca6c493f802e37b249dc01712f11d2e00b874a926f005cac6474d802e1d32354c0170d5107b600b81ec8927005c24941f5802e07d2016c017005924ce29985350e565df22a7c7fb1072153a497c2bd0cc22f8a48fc27105721984a38491b89ca111a486c277281523ee9b5805f08160622056c03b0159206642496a88fb74514703916487131d641c446ef84ea1bba3ebc03b15b91f5646d96428f3b04f43ce47d1907256ea3e3c5312af90ba620982e88f6714a45d7479d8a5241e236ec2b9046209bc36e43098946067633082b9301a4f520ccc30706121f8a0c9c193033a06640ca8aea815b196c0e8927b110621ec41f885d015a1f8a3aac5290a5a54aa3a4ccb71966143465846f58f521eb4571461b8ace15941f345e3802e1014c99891c88f3005c9db95490f39111629293da88873d641198f2488831104090934c8883206483c422b80b608aa1fdc04b0a4a557a1f7cc33186218a45c4434d812a0b4218bc29111f50bf637b83570e3624341f7420d8246422a0f4cf8704ea3dea048d207245a48ac8f090691fee0a34042c2bb00725262015c34d062d0096a9992b52e8d005e49d84cb002e009404287cd1265005e00b8091126e00ac4a34091810a1c1c048894683c30a2c84e4091802e24dc04287af125e2562015c7b712a1005e04287d5010a002c00b8711041a07844ac40298faa0fea00bc017127d007e1b483c6802f00ac00b801f0052024448f96dd010a1d2439284450886002c3798707123502464ac809103c3078448f894683c3009404287ab12a21ecc3aa4091810a00ac00b801f00521f5c3e882fc810b25540f48085002e007c0488087011601acb6f84410c361f643ed84790c965b9c2f186f5128665d44c089db134626cc10a862903c21f1a4a1c085002e007c04880870116186c32596db127d1f1e1d38e228c371f1c4a84441810a005c00f8091011607a44a68445088218ec35d861a8f8f1f1c0428091005600a400b801f2dba021cb6f850d12851f1e0428017003e0244265808a8e1317c42fa91e88123255404886c9305e24ea244d1d523c6040c88f4481807253b223cc709002e007c04580870c8e178a042c9550882110c04880850996173c2e484ff01221f644a889c30a1213b44e04085812211e424084cd010a256c3e3848892b7258c951896512c2256c4af496592ca256c28789cc92cb274c28a89ca92c7258c4b289d30a3227624b1c96312d214344b044898912110c240844109fe1c3e99080df0b4d021623c8481099a1c3c042496780d611b24b2c5110a1e27824adc50b0a0e258a3e3c7c7126700ac00b801f0052246cb6e4085810a60ba245c12b0915249e246958280f301e49c346b188121ac2487c1d917191c1613898288ba7051c2e943198e0a0c6229cc4430a7117162e28996875707647784079921e01e21cfc3ab073d207e01c844a8fa70f6c3e9436583660d92203c369080d1e4e25a95bc8ef312548d147558e0e3002361c4d9103d19261ff980a81231d6c0484503896a140a066c031019914b640890fc89174a2ca97447d88fa1d5223bc12527110fe62e28792841712a429641e78076079a0f4c95501230094048891f0056005c00f802912a21ec4b6e40918122166449d409183d202441fc81e90415024601281e9136e) (q (ReplayFast.packedGroup 6 0x372e6d191a88b1744ac2c591ac9b875b1c47e800528cd36f650291e49b774124b2991989b6b65340334da9a8d653426d3c53d0925369635784929b4708cc0e8826f3255368615c8d9e99ef0adc67b4d9f81ce427a6cec231215d0c3609f8537061a545a6cdc5a92fbd31ee2088c7a9b3304847744d758c16237a6b4c2710cc235d244bc49b012612dc29884930cca26ec0a285c7293a249c9338d688e8b501c0d3471d85b2108a2ecc69b2bae224c34c86970e8a176444b469b8e3a1c7c34d44a18cae52142504d61896e35826cbd89d089136563b082912f893646786858b1e4d362ec5e8eca9b0f127c04984bf137605fccae810929d64daa6c2d56909dd3606a8787ea93e3127429b813f2a2e27c42bb4d7d8a26285a39cc2c52b3d12e60e78f8287f312740a28739273a171c2988093097a499c4aa84b907f135d629795c29ae761a493d4d6f84fe3d9a6b6c3772261270e27689c29ad742a43e3c27903a2519cb0644fb9a5a3fda25cc49d012624dc33484b9028a4e742e3873908fa255427d87c69ad313ec23e4d67857a47aa6b1c1472e9135863c3845c9abb5a2478246ad8d5a118a6acc159299a53e26abc0332151355601990b09aa73df4bc68f8a9aa314bc4ee4c3fae2a13e461f4d4d86865ea26a4c0e71eed351ea1a91489a8b05bcbb24d418f16400a69ec40118e934ee098812b20f134d63618d31b072118a695c0e72121045e49085010a7e045a694c45f214534968648f5124fa3c120fbc66103ed25be89d858b21591d5e3ab896e87bb0f741b181cc98eb0e143ab8c749a47422c93e90ce8b1714a433094110b15347e29298a09a2f20fca49496f8eb2124a4b1d4f712de330a040c05712c602040434d15aa12029a026c04d20b131161a28c449a2754c43fc96e29a0b1d843b191dc99f7196c140928499ef0ae48374cf189a615c2677c5f531212666b008535133133a601686ed03b5013690087f30ff2494c40088e3109239d40269200813b0a3465b809c99b74d14866828d1fad333e13a91cd20fd31ae3c58c6a996f200465b87f8999b104c6464ccba54251fc95792972c4133263b091ee89d713ac38896b2809b39dc0264c4f98da081a210c42708420d2259ac1292c76000c627404d809a480a484c45d2d0e2422571cb3510f511d62728474827304e40e4472d8b9a05bcae6813b0e5a036c0e487c50b491cb6298816f2b9a375c06d9870890317b424044f780722da20b2c4a929362b8c44741638b1205940b184f70e59331ea2996949123224440795fe998b00d4a644cbf800265b265bc84911c6494c0264771827e14dc24e957f0ee215da658d20b250e46b2656c4ab0a5e048c656408d849e0232656cc5326d1329e2fa97cd2a65009632b802493bb128cc7147718ee22772652c4ed2fae2ab2650c4e529f53276272945526c10a6614c940e992f0a64c54430b80a2128c9b0844529220c2a648c0630976579cc1c980300cd31361398c4c97e31bfcb7f4baba9e66172574d5f917e102060408baa9153057c454462b850e195c574867288d314942d787650aa50c5e18b862a865b11a48e5404d851a195c15d84ad070624ac9398b21254a330cb608697042a595402683f706590a66407829898ef31dc7c44c8f8832323615c82730a9e4cfa4a5c27d1295322ebc292e92c55321e01c9458990b629c3cc87530925320e297819c98d70ae46354c818a4a0676254819c98ff22e42c74c6b8cc231acadd4c7b851231ea63ed4a9100220fcadd4c7ba75e583263cc83f281531aeb418698972b2e5494089e8917b12b40b084a1117a02e25eecbdd18d531de8728129211515e62b881c10af131d662e8603012e124a1f4c3e921a531c69908b2e93cb04dc4f24443abf2110a547c4a5151d110604c844097cf4a5c5f342fd8f5a0bf2433c33910cd250e4a1949e8bc7215c2f1402987a200a242dc5f910b52e1e3368b868ed7002c3b5467784f619da433c34310cd31be25695028b5712142d54b5bac822d6a61bc7152dad30460df808e87d30fa47bf435b99d20d6c6594243987230443d48c3680f700fc1a1833304864b7403d941298db5bac2b843a380c60e8a635d63315f531a637492a90751318e075807b25ba49425f3c8e9255e081a569caa3311e2b4a572c03500723aea2a3d3a10a8e654c3db8ae48b0b16148464437886e07121d1c4b9017e65441d14bd7940629cc5d2c51714d12426ca6802c8deb242437a9955154d2a5e52d8a9714b12ae663b8ba518f12ade5f38d2917ad102e2058478952300e49bb43a782320e9a544cab9156e1e9455d4a43945e44cc51546179486185c68f87a919812a1e3948e00874f0e5c86843a3801612e4aca80c10d4e5db21cbc54712110e561ca83972c390e5654383a3152104665448119072a0e9c5434b7f89ca431a1cfcc6316fe0e7c6478397193d318e2068c8b16fd317e40280b498bb1d641c24c5b9eb608cc8614bd997b22eda62cc0630972565448286a728b5315e205958e97b755349ef91c097b32f643d48bda8fd71fac05f4c5390462084409925321fd31460ac815f221d313e00394c08bcb008c2f24c4da3ce027213bc23504ed0ee61bb83b890d3224440780b8877309c409583b930b621a25f8cbf11d9509de13b8e0a87330e6480942578be2120210cc21904ad141621d8a3481c3) (ReplayFast.packedGroup 6 0x1bf68478eeb11ba427214ccf770d9a0a6480645a38ef22e84388842b8f0e168a14cc2992a4e424484a859521310a6623584cb0d921b04325849d1dd6424484e90a105760a6432b81490876011cb45405b8602016c21586c10d1a051416982f1325e10cc37e873d0e9e403cbb0901c8e9f413481b90451ae6412239eced71db25d8477146fd97f209b40a295e5005e1744256873d05761bf4023940f101221c403780e3038e07340ab840d2d911bf639e82bb0d1a05141698bf904da579400982f1325e174477686fd2aea3794abf874f078a1c4436487808dfb1bf47a88f091e824d840b088908e7b1a340a282d308662fe413695e500260bc4c9785d128be428c155873d2aea0f146f2473d8dfa478c88f81d102c231ba37ec4ad0cae49ecbf2887b0eb62b7c42e44338ba20514aea873d13ca4f640a2843316a66362215c42b0601168e71185a285a70bc429886c90d820b4c7004595b0de4a92243d2fb10121e24445961b0b4110ae02d86cd1ec610ac75d82f11efe3dec5759315281d10ae75d82f10d921b047008789008e3dec37e8f8685e312bc232936285a71744c4a82d30c920722133c52f0cae277205ac657095a0af413f837704ce02d2070c4f919c9016e9ab846b0d921744ba5952700b61a347b48f6d168e3dca02dc46b0ba21b34a93974b0d924d5c346805b1fd63f8c7e5878b0b6a0aec63396ef19d5016e23585d10d82002c9b1848708f6549cba584950d924d5c215824f007e496cba8935f184a038402d805930fe16540a3857319da0bc4210816d03922df4b394595a7b204ec0d88add16f510ae2e8952708563e0cbd28f8688571a347df8e291f8e13e42da8b6086030c0484b830108563e0487085951c66405c77a90b910a626e413692bf215116562ca90d3217249d480b442b8602438421596752c7a050c34689090602275c52a90d2950f0b4453d4a5584da0c04252860d14aa49d448f905294ab0c0471094e523b9275e346890921a659d4136806b29ca2702215cf8106030c0484d842b1eee365480690911dd608dc01a86788857426c7bb963d12a6052421592bb1c32275c25292750c1a247c81749d79b46451a215c953085659d413689d7212a49d4a72903293af254c70191548857254c16c95dd1c06383a1d3c78926150c062158145325e4d5c569825917f209b4956802f0126174424a868d074e42b44eb8a55095e002cc2f8a87112e1b143448c850aea0b4467b971d148e0c04afc8c5a950f3d5c4dc906c94ab0514c9793571c3e11b421f8a4d156657e49fa8f5693af2b4c00589d71c3e380c8e943a7828a64bc9ab8ad304b22fe413692ad005e003c04985d1092a1a345d4985f1a4212bc543800b14aa225c1878e250d8a1a2464298950aea14cc1c484ef2e3a1b6438c83a705361874231923d0d86071a52ac02f04da617c10095fb14aa2d042f886791e4534860a2992f26ae387c23695fb14992ea6569800b13ae387c7048e0e95a70b64a55800b13ae35ba14cc035281e201c43e9437053126c62f68d20885710ac4d88f851ec63dec75d8ae512b926c67c2842b1ec65d2c4fd8f7e88572ea47c28f630d9e1744363868d15a6354c215814713c661e407a836d2ade26c2569c6cf0ba21b1ccb7843f15ca354c215814713c6072407192a102ae2b4c1bf8ed09c731fbc47fc2bd11fd2ea67c2974b05b23864ba58f7f2e962ea2486c90d2d29348632b8e392511277e69089df190938e6441887b0b5221743388523312d38d625b85310925161e11985f10b0d242624c8093095e00f402e846706f62422719ce2f0b2b1b3c36390e128f6438c8548ef521ce17b494482350b2938be01e967505f25a5a6cac6c70d9e51ecaea909d211e424c6ca90a093af024c24a84af0d1a5d2c9568bf9028a1744020873d13ae225c36286850d12321486185752e3a428c85e8d278e5e17c469349d784da00bcc2f90be8e7b17440a28bf901261254aea94ab0d9e279417d81cd039261e407a873d13ae4e72712c0970a6e1dac6eb4d539f0e2b942f6844b110616a46a94387880a0e1cc2c4e2385a61682465c5f10466232c2264251857609447c34e219c321b1c85c4e199c321b1c8488e1f89364d5c5fc81450ba211b423d97b49c331b1c7bd4e118f16430a707d0b71ade4252701ce03217a5754a3d8d6f22ca42b48c38e0b80760a44c2f4e039c064244704d357255a2fe4017804104da61f479896712335380eaea947b1ade4274a7298e104da59d478782911e2135be9ab846d1c052ea67c3860d094a195ca728e0502a61a5415a87890d9e38045c88e29175253546b74e058bda5cda701d363028a1744aea86cf27b138062e18495096214c4b5785a102e64c749908d631876536a081c103216d32661bb8c989bfb467cbed910c9bf3399c6bb45d98e0217626fbca2d06665d5a0edc1db00592436c5f890c9beb02bc11d4de5893a3792682d0b51a0a430a6f2c5371bc9128629784a09be73fdc48d8fec9be349ec22384e51f79085e10b87e4915b22b448d4def887e4fd427684e515811476272851c9bdb246c7f24deba3e2379ebee95511085379609f85769bc7616c43d4cef852233ba68fc65b1a3d2cd60ac8b349bbb1cb4ae6816f1a8a101406d85a49bb3015cb3084bf03064a6c9499685059d040e85d810320f9374e88481032331))) (q (ReplayFast.packedGroup 6 0x6f4a3d8459095a5afc3468101027e52bc3e882491e72379c7ab4101ad7e22441248f391e0e05646618807102620e408048919e5e447401a80e702b20dfa22cc1bd28f60104448813f2d7a52bc13684590492275c77d4891a8f65afc40782bb04923bc4bbc8ee8901f41f41d3c19102b23bbc01a8d2b06fd06f6b5f8041093a024c34688d92cea4aec16e826d074e42f487881bd1bd50e9e1d3927513ae43621d3d0b729ca42fa0ded0f112be432a03bc68d074e01dc4078891215a412c770823101ce06f403a4891901e09644489011046606440788a01119f039c7694891901e3b5c81b80e72bf201d43f887f510fa212494490412fba0c3c81c480fa03600f4049868d2c7a0b740a4880f20221f5c80a480fa06e40ec81c87bb894a27320dec99f0fe101de1d387bb00ee42b4256868d0fa206f4448849d012619841378743299e3cfc0af81591e9e203c783489193723d5c4b1802502be056426f8f4f1e0e170cabf47d19e5e359c14c407780ee368c22cc4ad08b23bba03bc7d100ee3bb2407c5c312ae38d23e8c4ad08b23c6203bc0e72bf201dca0747bb874e024c346803d0f76658cb3582dd101e42b485e87d1100e4a9466181592251203e4078da310d342d448690b6901f428c93a8dfc8f770e9cb1e97b12ce91a668518569a4ea429a1d3c6c7074e406c2b4900f087e2d04aea819101e21a64073823515e62c6c367892316761cbc81046999dc6382c4e44569893a00f4054826d0ad2407434ac03b30bd15a624e803d1c5e02a4136806b13b240eca7290ac874f0e9caea819101e215a434a4697abaa50c22b4c43f095a15a43dd84591ead15a62b48efb01ce1a622b4c6970ad20a5c77847bb9df2039caf18a148d3317c450a46978bde29bc1488ef101ce285234ac19101e218e621f8eed01ce28549fa90ae8ad3039c11a82f914010e9e24e803d015209b471782bd074e43c4bcd90ac874f0e9c857940b107615a486c43a7a9ca5e6c853434d91225a5214cc04718be5d7a124c047069902360468f8084470af49389652811b02d414c8f6304461b04046822304920e9c31c80e7198a3f3c66b8ff68c733b2c7608ec93152203445284870c2b1b1476844878b6e1eea1d3c68d0b860b4436284ad074e116602388dc874f3b0476882bb30c9092636382239ec6023412483a7090e549c2328459008e088c929940f1ef511662568ecd1d963b0432b84590576201c46d869919861e240ab96ae890f185475d43a7874e02342438615808e088c92997291f05121e0468eba874f1b3404683a7008e12b447f8222874f023412485c3095e12b47668ecb0cae0af422c880711b602dc34c8157074d11662f6893910fa1a54338434db1da503a124c08d04920d347628cc51fc50d36b02834d119e5d7a1a6c4ad10d23b22124c08d2c0a088c4898f7e84471fbcbaf8eba811b3d8c11186c104461164b408615007e0234b9a84af08d6092424a81910d1a121c15d834d247a1ba429982d10cd6124c04b93eb12a90d3630a860b095e12542e1834d057612b43468e350caa1a5c472880f1986055ca37930a890f088c22c96810c2a00fc046973504921254346818b090e48f437485331251121e25786c9218617040c58615092a1a342e18e350c720b4433582bd0e961d4455c4459844611ac124848708b116562e798c4890f121c7bf85951f05121e1a682bb092a064434685310962170c24986c90caa121c7f584190b8232cc6fb8c66890f0144243925c88b3088c23582491f961b24861845930da3f3a22cd0c30b821a342e182d1057a319a111cf63049200fc0c8868d13ca5cd4b40822305a227ec22c809703164fac15d895592ea057c4aa49fb88ce549a3ddc4190e5e1e2c3dd49e584923dfc4fd8f84869b1a340c5834d057626424ebc657265a4a14000996111991a56223825f8eb65fc2124c6c70d1a1b34b688249007e275c7b78f711ed2183432b84a529ca381413681530d2a097c15a82ff0d9e4ac47b985c10e5e1e2c68c85c31ed9275e36689d690d3057ca4682bd10d1275eb68892f9f0a0fc47bf4299816a0a6449749619b463b2a497c92f1ec525560ac8f98925f3aec484c047095a237671c975e919f24bc3f748bd9d9a3b14bd28ec8905f20bc9444853a4f63b32378c40512c10a6605a82991ec6214c36088531ef622f4b4086c90c16233c25686f0919f0aec2568fc31f8e195c34b88e5109615446e848bd9ef6214c2359527119e22f47f385951ff122f614388dd1fc617d445e48dd8cae0aec92e880712725d1a467cfbb0b2a3efa45ed4ff3151214e7c28f7b1b463de214cc2991ec51bf62e18ba08603307c92042dd895e5cd4b4084672d0e549c22c42998d8e3e1c1258f78837b011ca0780e7006608c4a40407780ee202205ac05b212e0c0402d82990dfa405c34688530082193495d953505a206f477a90c721c6420c02380b4837b0104c9786c9278e11ac127935f2ea258e46128c11037a035cc3f84ed17a633f416e97c090a7214c85490b913723bd2429c46b2c7212641bd93c70d92434c85c90df2106439c15d80510b6a22f237ec6cd06010a667c0805b8602016c7bb86fd05311cf62e1877912aa2e8237ed00d278e1b3436486c121221bf4b5f909d05761cf4a07880712724284849874f83c262ba39ecf171e22078420988cf315d) (q (ReplayFast.packedGroup 6 0x12b42488ecd1f3a553429494868923023427284ad0cae149c2948ebd006a1242293c4e5175e21742f6887b2a9a362a248c657095a1124441887b0b5221742948f9b0bda5374367881288bf023422f848f8d9a3dea22fc48f1fa23f2c22f8ec0891f12c42e584ad0d1a1b1c3678261101e19841f88fe71f2a13942f687b288bf63c4b4a437f801607dc1bf844d865a017425b803f0d1a172cb6884672e6a5a04b4b81072d3e11ec27e81fb092e5b64368437f811a151449782e78b961b3436488ff21850b0e85f90bd29aa42da135c5bb0c2d098e87190d329aa4382130c16f0a7a1bc2111c4ad0cae1762067c4ad044502e615e866103a263d413580b910ba14a429380ce83ef0414256826103ee423a130c1051eed079ec8f84cc82c71834319410585ce19e41618163326e041404681e7011a12b4272802513da1b047fc41e7857612b47df85250b5e36fc75f86c91c52079cb9a88dd2d01079ec728fba82c70b9c33c82c3020a189425681632172079c1318f191c6238b427295b92a99079e08281632172123c36490c308d61a348cc803909ca1e2c64e91952e6a23842768cdc82c71b24360837e820b041430a810502c6079c5c081e709ca0984233996884c315a485641e7a1520a1494394a9010a485c8ff8e8b1d1e200465b968111c6487c30586c5106a488a0b1c2bb011a13947bc803b004a098429285af193a058c7ff8fe52e6a5a0427a860b0d8a350446f4163807612b411985f103ce11345d788cb0b0e21ec32e865f0e3e183c347889902c61632130c03b09ca3fdc38196810c16232a082c261020a12442a488ed0a4a117c27284ad0be219845d748eda3c223b47964549a15a01a478c44918a92465a082c259011a3f3c11e8fd11f6e3b0427285af0be2553444187e9020a17549f090c2820b2f540828bca84c31244130848f214524368f0969523a109868ed8261232d1246256808d1f9e3f447db85250b5e13942f8803b08962ebc64e887b0cae3f2c44c8fd32e6a13d43628e110b110b0e1618491121a64dc04684e51b7e3afc01286c11d99243615d84b10b9611ac26688eb14f11246161867905ce172c36486c121860dfc24888ff89ca16ecb6a486983622d72248c039232e477414997ba86ff02347db84911fa6139432b95330bea3402161c2e705860dfc30ad937011a21a401d89b909ca00947658ecd0b0e1cbc30a486989ca42b46148ebe86ff64dc1bf460188ce2ab21bfcf790962172c8b3837f092e133423386c51f0a00ec5b5886886ff459c7bc80251f0d0b0e33c82e705860dfc8518eef11da42f22a4d1db11da3caa1bfcfd11f6e180476042c38962172c16190a306fe125c2668467216e0144a2790bc86ff428c47f843f06fe119cbe084ed0e1233521bfc037095a0dfc8f494050e12195c149854891ff476c2f8945110f6221cb4a91cf08ce5a7cbe084ed092e10fc66a42c39fa23edc161887b110e5a547e584672d3e125c5bc445f88be3cba46ec4f51ae92366139839291233cac7a48d4f1a96027233ccc950cf1192632b864890d353147f548139f4213943d9480f9fca3b2c7ff982d1f351f467648fe308aa3fe238ad54d09f621ea33cc6c70cf11c0ea628fe28cf30b9c33c86cd1f091bc6ae586f10b4d19e60468f7922ce13b47c38625087e17bc66a86cf099633fc2dd8f8a8c931d7c4cd45d9adc254ca247c4e5091e4fb2244c4e10bb10dfe324848885cf151402d82e70cf20dfc381845f0e2905860b084df2b0241f238ad93721451c0e01c8d391a6e3bbc04e86ef8d823bea34cd3b91dfd19e6173854500b60dfc33c8703212236b46d5809d0d82427233cc49508d65d2cb4f86c1007219e434c8285010a58346e08dc5196e436234cd0b721765e9485f4679a14642bc6d88daf01390dfe17386250a8a62f402d42e786fe0b9c33c90ad217a26e477c467985ce0dfc2a2805b0d3200c433c8d288d333bb46708eee8cf357e433c43a78f16286a1bfc54500b60b9c1bf83a70d3264dc8ad46998a8a098402d448f9a2e220a1d3d74b074e42f4142808521ad0e9e94383a7028e12542e8868d0c9212243be994124ee1b14c4a971d2186120c2478533190a13bc38a8d268c930a4c34a4489a98a47521d3d28710d10dfe85686992e96423a1bacc7911050b9e2a28c9500b5092614a80a0837b02d404681bd074e1a5c09f819101e20924173803301ce1224073849d0d1a331485d837f0962170c5d08157261619240c942e78d2e092409f849d05ce055c0af87851dee03242e1877910a22e82173c13f299e0b9c13683752d7a004caba43a780ee06f436682490dde0e9c774815913d6330a124ceed0492428a377c0e7101e122601980470462520a1d3c3a71e01116616e8c5113fd0b9e2568661057a0744cb280b685bb039c77641bd80ee4f1c235963d2cd61b34a9381490d8206440c381bd05ba0b9c8138a3685cf056451b42dd85ba43240af8c9712c614bc88542dd8576257c9cd90a72cc621120ded0b5037a122485d97a5216d06f66e9919482030e340c8815914662e7453b407780ee040480d810128f606f495d90112d7e0b748668ee308220ae411b80e727864dec17342dd8cae0b7495c8ed285bb0a2c80941bdad7e0104049868d2cea4aec16e826d037a116482e84a513c111663779014837b4114a72904c8203) (ReplayFast.packedGroup 6 0x2d405984ad03320104c97947b0c9a54d408f90c91a4a05a46df88e68333027405781910122026405a84e5016606646df80251e41066604e8091015e064404c80b50a8a13b427280b303320b0c796419989321b3436795d3087e15140cc42c3aa9a220c41f8dba813b02bc0c88091013202d42728499016612b401e963d06f6273c08f809d21d60986330956a82db509c453888726c2436204ed63d023e139425686572ad64324c0f816881230b0cc9b816d01660644057810503ba024413082c3060202746118f30865b02bc11d90be860302bc7a88e9b019a08ec8f1426181220644057810501661a3404e816d058600e40f28261193a4362130d1e304c248220f2c03f065a0792161c0911f0d05b604e8091032202bc05a9937217d027604880af04763e1a048c86f012202740b684e50cae02cc25682c30a4a16bcb84957110f61d7c48d954d05cf3b443648eca85873b246df8fce82db02bc0c8886f0169027636680af03220bac05a85450122195c05984ad0a4e14947fb8df30bda220c2d494dd0d9e3ff2048c191015e0414059803f05ce05b4048846b0a8a270a048c5450cae12b434681e501221494b84889510f6222c48d93611fca02748e9409181220b0a0b6c2e7032202bc08280b3095a02d401c83010d9211ac196975124b64d7c06b8045001629f486190bb0b6a12841ac837f239e393488b816d27a10dfe27c90b90ba2337a1acc6570502620c85a4301815e064405a82e7020a00fc059868d03ca02440578191016a0274180837f23a50c069b08889060242f2048c09d015e1a34048890d11120c0643e935085cf195c0c880af020a02cc25696d105d61b3405a854505861494b84889510f6222c9b08dec85873f8c7fb8cc71be50b060a182bf853a5d72128c0b321d50846235975083cb119c02e97352d025a5c180808882d312b432b876508e9059e2fa953305225fe2059c191095a02bc34682510166026405a854502d2172cb1c81670d8e4aec36299392c3e1b040f282bb05a2084415f84e509da36442dd8c72857f57e45234211a1a2305c2dd8b9883cb05a405986c12c7264e436286c70b96127c0578191013202d42a2809304a2430c85a85bb0ec61394276846d1a061a2433e924b2f7a00bc291964882d302bc0c880b3013202d412884e502ce05a46df8efb004a07943268eec83cb3ba425685292fd23bc20b4c0b304a2059c0578191013202d40b48efb2a9a21ec84484ad2d2505a60598499015e064404c80b509ca05a43268143139e02ac017826d053a1124c2f88830d9216a4c4f90c282d3195c05980af0322026405a854509da09440b384e5095a05a4aa6887b10ba14a483e85450d9a51ec367843f0333182430a41699dd214a41118eef28f63bb20b3c5cb02de14f409b81691925033601c82bb095a503c4ae8807101a21f4471844b09124fb2059c191015e0844c9b80cd09ca0644057821127da21ec92988c901661b1c1288eee819b02cc0c880af03ee084412886c105cd02ce0578191042202cc0f280cd09ca09449f6887b24a6232477740b3815e06441088251192a033427280390afa12b49f6887b110a494c9a087f70586011c9818199016601bc4de994f057e0b041ac80e502ce20746db87e485873cc41bf8f2e819b02bc0c882110b9609440fb82e703ca18940ee80cd05850fc643791dc819b12b485c8db71b660332161c0af0322084412881f705ce07944378f3084a30644057868d04a202649ab80b505860b6415d831789da0b4443542c3815e064412883172576172cae2963928f611ac1614317815e06441288099016a00f49ab84e52496172c4e784ed07e242d418b90bf0d8a1a249b390c2862f42d418b90a287e3064405782512c7211ac9ab84ed007a273ca9a85cb2b8a026405a84e5095a1b1c3678ab10c121854866858b07e225ba30ad3f51205161e258873c81030f3c04040ad84f602b2213c03b0b0d0f7621383dc8c1f62d477d45d9807e332a2d3c4a32a851636093894a8a071254281457b85b2333a2b4c4a52f5d15261998866896f125c4a84491892e2532222c4a30889123e0c889d288bf129448f444d8d0e1daa173c1dd095a172c64a82e71e5e476c72d8e57019b12542989867019a1fc4403857a85cf32540348eee84a30844c9b825084c32b8ca0241fb8962172c01f805d2d2e119cb9a9681020e133423d84fd092e1b44b6c911503f5027601c8383051a17b40428e791cfa0272128c25104c21514173426189621b342359363217109461088261192a1a3416885cb09ca15142768251217e1b1486185bb057a31ca1bfc28100f9098610881f70d1a0984ba596d108ce13b4be082d1057a3192130c5cb00721a3464a90b91bba098493b90b5216e0fc488e8d672d11098685f825180720a04c3e90bc842307dc046837f042236fc75d4211857602342a285cb0962084423584cd11d6459c2768c6484231a34108844d222a5a02108c2d90962172c046868d05a208440b7853d2b9609842d380db2db21e44c65421189ca172c15d854509da084463985bb0d8a3fac1f890028423117c1088fff04a23f9a108c4ad0cae084222fcf9b04a23e52108c52904222eba1bfc37f091e117c7bd84b7011a15142e586c7092205bc29e91670b4e1e2457284491106238c7c384ad057a4f3a248c6c7011a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaeccab8eee8577027402682bb05ba0bb49128ff328f62e5c4db42ed85763e0403589c128f61ae48708b9121510b7604e82bb009a0b0c35e90f70b7a0134a3d8b972c7a1b3408f80b3219d0b0e04e86bd03790af67f18a051fd50aee15d8f8101e251ec77a84ed008e039cbaf8a0f0fe25f5cc2290a885770134cab86bd1df90986218951483cf02747bd41d180663de2066c7650ebe03320dec04d1f11027604e832c82bb24dc05bc69f2d0102766fa809d297642f204ec6b91bea024602690c0811b436ca7890ec810b013487240699b3e3bf202cc453111a228c28f404d815e013404880b5326e0274026806921210136057804d0122021404c815d010a0164048804d03ce01a477a866112a64aec86987432151021602c8091015e64dc0464059812201340f3809d015e021404680b700b2057695d81bc80b319b4795803d2bd2016205bc091010a027485c8091015e023402681bd027e52ba042c09d095a05740e895af0ff2494c15e8085016d0746090907c82bb013404e815d2646137cbe0875d320a42d20aec2bd0d1a027405782d1012201340f3811f025a42d477790b931921d748e185cf0b8609b4861930521761e2c0af8b7717825cd416140918a8a13b427282bd0d1a02740578a86810b056483e4059895a42d488c924b1396198415e837702b2048c13681d1285650bc1a6883c809b027434680af01220aec026815d013202142a28077037a0104b5f90cd0822098412782d12c7a11ac0458a772ea201649224085809a02148714261809a079c77d415d809a3e1cc9b8090809f172421d404d81220aec04e80690d1a02bc026809904c2151403b81bd0c4a5afc027815d2cd611aca9382d1030e43240af8a3282bb024402680af04c2151403b8625009e079c04c88c50379013e32b82bb095a1044145895f27365b24422884302be057449c9253113619d4c5794bf24e6609c59085eb009e1e3c463861284c301340488069010a0984b3a895321a60b744af82a1218d098604281e71de9021604882bb013a1a340578316809b024432b82bb095a02bc0268545011a00e45d98383051a24ac63d89b5010a098440085f3304e2c8442496550e7e374447c404d81220aec0f3809d095a1a3405782ed011a00e4146808504c2013444842ed89da098e2de84e501af2afc2658aac809b0134c13860b2d01024604e90bf05da026404e818b00d202bc048854500ee06f402096bf216a098c4a9963d2cd611ac12795272ea2496c61280d700b20344364924506620dc41b189970c061d242b5811884971dc42c34091813a42e404e97c105da079c0488eef2cea09b4150830121690246256809d2f82195c2de809103ce3bbcb3a963d04da0c0485a813d049644221a6c8152bb10c0632b85bd0eca25f4c6e42ed813a42fc05782ed0a8a21bc04642ed813a3dec04e83f1013a5f04af942dda1a6438c07e90a8858742eca7890b684c7079c04e8eee84c3236c47288e30ff6212cada9557013d09462588da68447137c3bc41e7813a01a44849091095a02bc15d8dbf11b202d20ccc4b103cd02760578c95013905862e1849530cd033e3b08972817351e4bde409d813a2424067809d008e12b405780b502c20a7cbae8035023e5534441887b110220fc929927f284e02e4034816128f6423a067c09d00d601a40cc947b01e2033cc5a82230a8a07da111c0af037a07de27697d7141d033e04e81f732ae02740cc947b008e02bc0de80cf215107de32b8069033202bc05a81f728f601a4849908f09ca0a74111879d2eb907dea3d8765211e059e272816683330274057808d02c2039c2de806900d605a6078810482c301a47bb4105941a132c50940ffb1ba03fc455800528750276082809d28f63aea082c6cd013a5b44a3d892e81ff637413f951b115d0276366809c819b47d4868409d819a03fc08286c700d203c42a284ed09ca10fc04e85bd02c23be42f88cff099633520b0c43f05ba3c8c9fa8b24813b01a478a809d1e1d04160348953172e5774b3a963d04da047c08290ad00760dd4997410585da04142de90a5016642ba082c069229a426c2728069088e220c43d85a9110e52fcb4a917081ff033405781bd1dea01a44a995dd04c5033636380af011a151427681f70b7a10fc2728ce319fe132c5bc40b3a7ea03fa04ec27b0d290246b62855480d302bc034854509da139404e868d057a2a1a034c0910d8202cc0578191016a026408281dd0122003433680cd013a01a485e40b3813a02cc0c880af016a64dc77740b38122064405780b50d8e02ccc9b90b88167064405780b5326e1a340488191015e02d404c81050d8e02cc0f290b70122064405780b502d21b1c15e86c10ba2125c9b08889217a21f41a6816127d905a604e8191015e02d405999372175027636380918166064425680af0122026405a84e5013a05a40cc992f28f6047c1308f511b7e478a0ccc169013a02bc0c88091013202d40cc8251184614942568f2316963cc2128c0af0322024404c80b5033205a404e854509da139424c809301661a3412884af0d9a1b3c6428c23087e3c8c7ab8f5f0be21e2c68342519df662ac86c419984a205a604e80af0322024404c80b509ca12b432b81690a4a16bcab59709044655c408f887b0ebe64bc48d954d215a1b247934169813a02bc0c880910132) (q (ReplayFast.packedGroup 6 0x9cc15b8dc2811b01348728f89194243b2032c09d011a019429b804f0936027404b804d09261954058815921b64f947c441598b86499c360849b09260e3436397352d021b14bce844d0cfe10ec19e8c6d18ea0e7a058c04d21da013425586c71f12430401c827d27ed019604e8065011b013425784b10119019604e804f009a01942e198c9219d0196027809d009a019487685370936025c2498655009a12ac36390c1056e09cc01c88fc80cb027402680af1fbe0bb40a08064813b1ad4027406da1ca655c77e404f813a0ebc208815900da02c416c804d02be13b487285bd09ca2afc0278a9c82bf02c402690f702b202c404e804d21ca22a4876410185b202bc16884111e160adc0804159816201b40af8431009a083404e80b1031a057c03684310822013403481932116083c0ac880b29f1064e0268f5d1e16056409181a712e2208a0afc18d08b21264049806d0162013429b813f02be170c37e858701e20ef40c98efd041e4d6c40488712c610ef62e184b10f8a040c2d0415f831a02c404e804d075e1044876815f1df90ebe02680b100da433a0c6c0b1009a43dc057809d05b201b422c966b031a02c4a93846b0da20ef44a98431009a422c0ac8475075e208223ac4112f962a7461b90f30bda2a8a1decb9d0f965aba0c6c09d016201b422c966b009a02bc0c3839d077a0632218c04d219d057e07385b702be5ca4a6581ac885716f487243bd8b6e43b21d7c91321b5063616c8a3d0b9e1f8c28240fd88ce50f2036c18d01620274026806d075e439410790f7211616f40ac8529024a314c0d480692cea254c15090db01fa42c21d7c0b1013a0134872820f21ee3e24845828d166901b6058809d009a116424c813d169e58f403490b100da3bf20c6c45902921254058818d096214c42e186fd0ef21dd43bd842a831b063422c81492c7a03c402680b100d202bc1c1c187073a27fa0c6c0b108620e0c22c8149013a0b64057847518860634bb98785077a004c1d74475813a013405884592d7e0524b1e8069070611dc20c80f108e911de8e4806d1ec111d616c80af05a20adc58042ed809a0bb47fd445981620274026820f1f122e3c87b44318706050429b849509620fc62e185a2873b05640af9138870712542ca437f89ca329a066c0cd15250dee2e085bd1e990dd60a88f8d14450d66140828b1d8503fe27280fe80db011c036434d89664eac26643018d7211b4a9342c38df63fba131c84505c501b6118925900d9092e5058a9f0a162a720d7d0d50956092a081c4950ef2594437e40c78b8614c49b996ae816f20940d740b1813a031c05880b721c6655c77d40b78d7202dccab870d21c102de27682631de902c605b80c7012602741618efb008e3314b1890eb0fde494c35c82b7020626b405842c38d720b0a14cc2b705310b0e063809d05861bec77c9087056e011cb188159100a02c2161c0b7018e024c04e81030df63be466290e8818f0b0c276830121c65f5c0634301816e1ae4b3a963d09320b0c276809d0602053cb36843f27ea2b0427290a91c0e4382180c4ed05b204f435d96cb0fc62a7427286fb21c10b0e05b849d01260274b1e96752cd61ae44a9814906020d3416190ea869b0b6449b86bb2d961f8c3519910860316dc0af94f1210232b486242c38df643a206bc4d509dd02de04e80b701ae0b0c35c830085873aeccab8f8081af035c180959b05860a341db81f921a50c06161828d27164384c0986bb21e90b0ea7490e283cf0a340b0d7233185035e27691671f02031e2de80d6816f027406380b70d7214c40f383012c6205843f840b7818e027435c8301007202dc1399657056e200442486bb1ba243d205bc49527ca5c8c86c84672d0202dc15b82c286033e1437d8f8685871864ad38991126d031e04e80c70d72079c66290eb0e1a43a20f3cebb1df65c8c77c40c7813a02bc0f38187018e566c1618f83210a4b4486a42c3a9e23dfc9469080818f031c7c1908521d643a409094b4818f057c16194f1018e3dfa161d28d21125c8c84341e7813a079cacd82c31f06262486a41e7813a079c1618f8321d65c8c87442c3895653c4125d0d9171e3dfa0f3c4b3013a0b64057846700ca1aec0a0857b055e1f8c21d8c0e80cb119cb9a80651242542c08b409d809a0b0c86086b9013a0b0c77790bf105e42f2081c49d126e04fc08185c30495040e09f80f1097a14c424e85c30ef21bf41ce87750e221cd43c38b190b421ab4236409d813a079c16186b92c7a59d40a490bd0206170c35d90c32d96265c15585c10e5e17646604103858602740f3963d029242d44a9966b0205079e0f382c3813a1af41618093093a0c04298835928f6575425880f109261b3432a804d069a18e487b8291219d0d66298849d012600f4cc180a904da1b3425884930caa0d3602690f727ea4f3401d90b0862f013477e430185861af404e804d015e0c04a3d869700d203c40c38459062e3d74662922e862f17d401d947b009a49ec44286cd0fee10fca5b8aed02b23c2a180c04d330638bc87b804d21b643b4bd290b085db53c47f442dd84fe1d84bfd405989f2016215dc5ef04f64d1a059c0e71d75027615d8091057642e416e809d05763dec85f84770b7a1264b1e86b9023e02ccb3690b50eca65c42ad40b3ac7a047c05990b5027a44745c8910885bb) (ReplayFast.packedGroup 6 0x125429886b930ce1fc4c248f6481cb013c057823b006a1c3414687f326361f9c1be87fd09be138427385eb01d2039428a88711eca08bc35c98c10b961254ad4974929b656046b1832f1b9a421c1578379180d014600c809d00a202b2083d0e317b642ba080d7d7083501460808035008e1ae48788051046e52b2028c05121d5040601a870d051a1fcc98d87f909be494c35c98c1009e174424a958121d2584c84340ad80320274057823b217e1ae40568885251242f2056c03530850146255991880471b6ca14401980a2006401186bd0d7202b4791984d1e6102b600c80510046041a028c019004612cc0278ecd1d7e01447629605117a129c42985cb10f6221c22984f52b9602b475e4065892a24da028c0190046013c0288ec70032008c7668ebf09ca54cc44185a90bea1af47608287285a1aec76840519d9a3afc2fa803b0ba21af424a8ec10d720a1c765843f04b24cb411989490caa2f5471a86bb1d9216d47684023820201440c286b9030e02bc11d8023215e4a1c8784023807212cc02780230b961aec0324187809e12cc9b186b90d762ac40c389891961061e02786b90d7a47a48ea919b0e1251444a4887b03f2221c9b091e2830b0144027974b08ce3292028c101030a1ae421f818727ea013c17580390966207c43d8881110a221c93f93410fe6064c2e586bb218606bc253805108a613d4ae581c71722476c92f911c838f465c92f9108835f00e49fa881f110a4d043f9804f05d646548e982d705261d7c27b4193809e00e49fa881f110a4d043f9887b110e0bac0f38039103e22149a087f310f6013c17591d11a3e0b5a0c3d3f51292013c35d81f9009e00e49fa881f110a4d043f9819327ea207c44182eb0b5229048ca41858202013cba5959b08ce10fc9fa84ed035e3352080c6b90202013c0c38fc30d7a3f4c01d8fff19c610fc1198949030a3fc499788830fd21aec80396f90c6906167ff8fe7009e1aec80381f92df23fe431a958b26c104060278187038e06142e586bb0d72338c21f894903f20402106c75f26c904066718df110f6221c21f82d90202154415682c3094e01442298c3109ca1434613971d187907e624a85310d5238020c2c1c7030a11ac16c8551308d06160278187038e07e402784b30ba24d8c35c86bb1562338c16c81010aa20ab40c297a5186216d47e341f999c637c443d888703f2347c7df8b911fed07e67de8b9130e5071e35e86b91f6e2e447e84187ae96566c2338b78803300640c38efa834f1d7c2dd8bec830f006404e8107820e0a349c581738d723be2083c04f05d63bba00cc0190139019601c804f23aa477486184a700a2139499785bb10f6136c44388f1223d008e8ea91dd193a478a00cc18700325f5c9f6888310f6221441f9253268231341964019809e1744ba586bd092a1aec00580651c0214c4ad487250d561a9435480190046041c0d380eb02e6071c4b581ca80cb019485f41878d72061c02782eb007212cc27681af27da21ec4408885110e228c93f93410c021fcc0fc85cb0d76176486190b7094e014422984f52b961ccc85c925f0a4244720fcc0390fe6013c17590b703cf4d8485d41af809e0bac0f397c0830f013c01f85d12e96125435c86bb0016061c70085312b521c9435586a50d5200640118107034e0d0c07581732cba071c0e5814713cd069ebd3822b0691061e02782eb030e064c9a881f92179064e02782eb0072220c43d88850b52221c9a093610fe633ec8f04187809e0bac0d790b6813b02747c341858df63fda04ec6bd0139040637d8fe4813b1ae47bd86fb1f090176b3e8cf2809f013c026805d213d023635d86a9018e168461d84d329b5017602e804f0d72426a02ec6b50d7a017402786fb213901b6bfb909480d3025c29b849280cb5c143fc925328d206ba02ed091009f0194026809d00da047c0468069009e4394845820f1dfa16f46ac404f80da01740a48065013a0234027804d0d8e040410782992181040679981011e75023602e806d00ca013c0469913029d023602e804f2bba127c049809d015e0244b3a82d1011a057e258853112c90236032809d009a02bc0c3839d056e28ca02ec04d013a0174036811f02be3e2202ec04f00ca01b40a6814b0efa027402680af011a536c363805d2182436c4c48f8880bb1b04b9a968100ba119c6b084fd0d8a1b5c36c861d067a1e6c0c296ae811b0274032804d037a422c94690ec80db0274026808d2c7a01b4026809d009e0234032963d00d203c405781930705023604e804f009a02340c9842b009e0274032808d032601340de90e50742422a0c9c4b1092e14c436283f0811b019404e80af030e01341ce81bd26122872032c09d009a0234036804f00ca127c04b819304a2170c4ab4193809a02740468065009e01a434b813f295e013477e8d55008e01348d2910123ca49648df41598e5e109a046c04f00ca127c04e80972bba0564b3a8953011a063633f8250811b02bc16884ed0122023427282b714f50566b358065813a01940ac818d009a2d640af418d809a3fcccab8ece82b3013404e8065009e05642e198c9037a1d1c0afc04d2b5e1ff443896311df905660268efd009a3314876408d809a0232058d1df1312480a046d21b29e2480a032c04f013a019404b8497011a094432a804d21ca3e2410786c72182))) (q (ReplayFast.packedGroup 6 0x2e2176c45b08b90b7624a857085b71b1c366921e85af195c52442cdab121f82161c29b2ff90adeb70954c853316f49c04293878604240a6423d897e656a117c031288e595a004c4a91695001611b8009000a64aa004c2b9046e0b8cc95884700122462115c4bb00c65904aca89052b921b0cca44223afaa5dfcbee420f883210443b341fb8cb656120f2d3a521a1070e7038eca831f2ba411e415d8cda0ab41898fb681fb0ddc33b40e98296088a058c145325d02be32d82dc81231ae49fa40859c823914b92404f892a0572026c0fd12a5011e51c8aae803308ac0f280470062013caa688850fee3d9443d9253076e00640268091041e0b6c9814047845e013c0f28047003201340428bdb216102161158090809f0794042822b009e011c00c804d03860242027c08503ca08ac0588019009e013404890e5041e08d48678289056e0e4a042c1fb0162021436080af0162013c70f80e8815f12bc0f2806b0162125c00c804f015e174436080e9012605145fc830f255a27c4362867f0d12003c00597bd0aea14cc27786d9112e079c231861d06860cf40c78c9283f7013400c90e5009e02c400c804d29563e220f2c019009a0a640f28efd09ca07ec01c822b003201342248885268242c4a5490c083f708ac02780b1003201347c490b121821394cb599132c7a59d401d908b219e047c1368449056e378a0f2c019009a3bf402780b12576006436386c103ca0a4c07441e583f6079214cc019009a439414c822b0032013477e80b10d820b0c00c804d2162430494390f28587013c9ab80e8853308ac00c804d21ca0064026822f1dfa013cba582938032013486d8989218108d62e8877d054664b40a3984f312a33b4499422f81624aec074422b8d8e02c20e1d47d216103ae26f8a948163006402690f7038603ac0588235010a0064026822f1dfa08ac860422f809e006402680410c9a54d41174235809e00f4a9a89cf00320134872822f841e348a0e1c019009a43dc07580b1009e0b04a3d8019009a43948589815219d03ae0588019009a03ac87b804f26ae0514c978019009a070c048822bafde42c20e1c019062d03ae058804f028a1274049801901d6171c5d0939d0e2213bc0dec6e9030b1bb4335853881d7013c0589357015e10ca058c0e901621d6c01c809d01d5045e3e085a08163006402680b121ed03ae026801921ed02c607480b101d600640268185009e0bac04840eb892a03ac298828126f103ae0758019009a43b402782eb003201340488bb30ff2221c9b090da81d712540758ba12a26536a075c04f2e9612546eb8019009a43b402782eb003201340488bb30ff2494c77e9613211503a600c81bc8163013c07485d10b96175407580af009a006411d80390162045c9178c9d2421045e2728039280a00640268881110a49fc9a087f31b7a430a058c019009a02c2075c019009a3fcc8028ffb20123fa43af830a81d3013c2e5804d0032013c2ea85d1045e03ac11580e881d70064027804d0baa1744265822f0da25cd4b4081e516ea18dc31e8c11011e03b407581b9038648f408b86db18ee0ca4276808516ae139459f8b6316ca2d7c9668b4c81230064048408580320212117c04d003202bc11d8f888457006402690f7218206165b990e481d33fcc76790051ff64024272803501d1006635a801882db28ec7e64159a8fe194200cc019009e1aec0c2822b02da172c35e81590a8a5f5c276822f219a18249b390f8845f151402781432c7a08d20acc1850032013c0b686b900161af411586bb045e0fe491391b52fae47740ac921e845f061400c804f02da1ae4b1c84990d7a172c1158093028658f4236822f0526256c8da42938a62040c3549634845f0a4c7a4416d845600640c2822f0d7a15140b682359df642fc023810682db58f408f804f01fa05b4875422f8d7a08ac0c28019009e08d48da91dd03e208ba11ac6bd0456006402786bb030a4d5c2e892ad0d722fe4017843f04da08d414995f91eca20643fa4293a6ae3bea11ac25923c6430c8cd8f3123d216d4384823517a908beb898f488457061400c804f09321aeca3d864d008254d495680930966064c11590cd217e422415b83b921f108ae27690cd015e489c8ee8d6d056e104cbeb8c5519360a6c16641e78d861364280923d066a0cfc21b418583ce061435c85451bdd079e0c286bb03ce08ac85490c724f6220c2d48cef21cd03f601e963d01fa06fcae2422b83ce061400c822b009d079e00c8499009e050c055826d139e00bc0c281e684571af4c1141e78d72071e32d89d0830f06bc2ab41858032024c2598499009e1934020953503264ab435d8609325e047c2768185030e079c0e3876503f3139456241e78b961ae40f384f10eca139468185bb0df644f20f3d0d10ebe16ec2728d02838f432486899030ebe06be6cd88ae830f013c00c8185012612cc24c864d008254d40c992ad0d7618240c386b9035e071c37d84ed31820ddc65441c78ec21bec91141af8df647ca0c3c04f00824ab4a9a86b9030d064ebf383890925061e37d912e830b010495684ed0d761934304947b1a0a5f0456241018a5204acae340e98ebe304a072ca5314b2144c2868519149e2944bad8a00815b055c2c6409d8cb60a044da405195ae5bc456a40198032027402880ad009e039408085cb006a) (q (ReplayFast.packedGroup 6 0x29653f928880ef013425e8099016a029416f807704be09840738191009a03c408285c10d92128212fc0e72d7e0644026825f08ca1b2421d899701e22c3212fc41b2d7e097c145865e84bf00d4b5f82a10a764994a0f87f104be4322150c2a10c29097e49c887d2fa6097c22442a1882200d493288bb0fe90986052804d097a1b7420d40a585be026405a86cd00ed0136b3a826d00d6195c1fb83f9009a029432f876501f25fe422340a5acea0a845cb841b2ec21762026c04d08d617b42bd404d80d60fdc1fc963d023e59d41368499007a024c02684b12c7213343e985c9014a17d42f4806b07f217b407c82610942084425640a589da168c07c80a4809b0fdc03583f92c7a047c026865701f2114428a84a92ad51146252956b0ced0fdeb3a826d2c7a013401e809301321514956813f016a01dc235952707ee17a410885f50bb10846235824f0422496c61280d106c653421fbc657297e233430a86771b9219d21aec703073a162a02cc91b28025e7c43d405589460162029d71d2de2536a003c4f9094613942d7852510f622044438899114649fca4684510b4e162428d851d0aa6001c029805507ee1cfc37b835d2e2e134443085db0da51d262928cbf2b7d000e0929415000656fa3a3c8b11bd10986130989e8e870d1498c473d812a25a2303c65b0c0e14a440b40198032233a1ccc01907311cce00c89a48e4300644c0471d80322fca38bc019117d1c3e00c8b408e1b006467c40f9803203e2381c0191ec51bee00c8ee28de3006477246ad8032418a352c01920991a7e00c90328d2b0064823468780323b6233cc019204119de00c90188ceb006480546718032403232fc0192025194600c8d8e8c7b00646c946398032415a31bc019205118d600c90248c67006476a46198032408a30ac0192029184e00c90368c07006476d4601803240e22f7c0191dad176600c900e8b47006481a4595803240b22c6c0191d71162e00c90608af7006480d45578032407a2aac019209d154600c90768a970064832453b80324142293c01920a9148600c902e8a3f006481845158032416a282c019209113f600c906889ef006476f44f1803241aa271c0192089137600c9072897b006476944af80323b82256c01920e112ae00c9040894f006481544a18032410a244c01920e911de00c8ee688eb0ae422fc4a91ad111762548c6a81b7036c674932088b71d644394459855e2dc2229c7752e8a5f440c44437953a2a9c2848a9e886710cc5618511141d10ce2858509142d0a66abd87ff104a0a62218c4e309d21fb2215c0192039106e00c901087f3007c85c8019135e3bd21f8c0191e9a3b741bd85b51e262d6c7a243c3916a236cc5d938f065d0ef62658ce48673351c7de41f180ae12d4ca89677007a243c1de4113a7ce015cb1e803d0362243c043401f9dea044c00f833900ae07c401f866d05b21a3425a967732a2543c167809500ae12d4ca89677068a0ccc3a6890f010e03cc97e88eb188a1ba437684dd0e410ce600c81f1007e0ce483083c3127261521e1c0190572211446d82e30ad208b4b4b9058867311ac15c868d05b25bea0f8c0190cda0b643468339207a0f0c16881f12cea58f415c8da320620aac1e7906114ee1b2420c906686730fc419c805705b21a3425a967732a20b3c113968129ca372a1f8c0570cae0b64346967708d6243cc1d82b501164db401786c92ec23ef48d491b9013a153c64684a50f525d621e1c0190cae40f47b594a9100216a4ba34339aec242b2089cef5003e0f0c089921f0672368c8da433987e2044cb3b82b5243e1a3401f807908ce4804c28860d14e2183422f9617219a58341508ff082270fc402b82d90d1a12d4b3b890f32a20ad4a8782cf044e5a0408983f914e21b1419c860d1b950fe6342868d05b259dc02b84b532a20b3c113968106660ad448786c50672372c3068a5715b618b420e8ae0867342b48ff9223094a198463587c7242e3fbca508d14822759dc113822100ae12d424b93e7012a00fc42d802d067225940898c00867300fc19c8345040a152c33d8717092651e460043f18032418c00c906105b21a34362906705a2368c81e83f105460a948298ccd1ed50fc615c8a5e878700641e186c120c50f0e77a86c108d6558c03c91b5007a31f47f843bd810e5eac16742df8032405a03dc4653075007e00f807b05be09bc78f42df84da4afc1de407b80f60b7c1e1826d0d1a276c13996770d823fbc1f8803f00f2119c7f098510c1a243c52b43f184da276c38e43c3803209b41e1401f803209b477a801f078759d41398f6a803f007c03dc27304da59d449e401f84e61a34487805704da276c25a99511af659dc9f38d7905b20f0c5258423007e01ec00f80868787015c34696750d8259dc6bc8d7b32a23fbc1198fbd007e021cb4b8fe130a218345528c6306d21b145b643bd84e63b1a1c9c39309250ee623584cc875f0104a8b43a1a44a3d249009671243d0e7603b80b48727249c1c185a083cb19b416c81910a8a182421d8997277a07921c4c6e90a760e0c38785a0870714ec3a8849286534adc194437d8a5254049ae43799d7e3b143eb8eca865f195c9ea432d9c0a054a194c5ed0ce10c5e09b95d1137d0c4e3a598b286234ba462540c9aa1a0c2a010c31100420324a3c8ba286171494ba640b9812e) (ReplayFast.packedGroup 6 0x3f6c76190cd1fbe63847eb41f18e0608ec20d413b8606106c1818703150612542e88dd72b0204ec1e284d50ba212546eb88512b0106be03580f08217543c05d87eb09e6042c110802c81df102423c40b5803e127c3368093016a1b5c373866701de044c0f890c9096a4aec3a584930ea606bc345829f31d21ad436090b521a20a8412c8c17073a111c3c58bdf08a20b0c14d83cd2b2a188c5f4862717c911465df8bbd0e6a2fa20d7c1af016907c6333849f054e1db434581afa5761b04bb74113897e26ea077c0b50dce1b5c37586e90dbe007c04984b5127d0316439838b0806031205ac6c7003e02d4187971f01de00f402b86b526ae376415240ef816a007c18784b50d8a434495d8113035e4b4c9898bf926c617440a2800f0d6a1b04b0f95890d12491c2798c170aea0b0c199994b01dd06be36086b5003e4aec05a830f182e096425a86c50876044c86490b521a25c7c24f809305da06bc24982a5001e018caf285630abe2f642dc81f121890a9625a8d81248d06be60b8259216a434421d81af099660ec86281f1132e2ed20d7c48d0cfa03bcb8e85708227007c18792bb096a127c049894712f25a742e185312a4e1b14360867d2c3e15c41c990d10876305c99488ef0b3e03ba05ac01f035e198c05a86c10226114415286c516b50a9636390b525761f6c15291a123ee368c8f942a5a5761b1c60b8259149a1b1426590d108760a92089c6c1016a007c0d78663090a0bb40894471913e22da228c67f2ce9111e70391a68227432495d8663022646848fb86c521a2117422841138cc61994242811283e345a48a287d722c9044e089801f257607c40319595120a5694ca2846301be140422384518d8e42d2223c6db05b2579c12c8c170d8a0ccc14d90d10f0606ec26580ee83e3044c22390c88227007caee811303e1111e86298ab1de10bb6ac487a1051710249b540b5803e06bc33184853272548caf4813d001e491c05a87eb0d8e543a05ac1af090a007caf4800f017e491cca8991332720a9c95d86650cc602d436095a509da03c423185970b3e1b1caf392930d8a19f419992ef083a0a2c2a390c285170a2c17680ef1f910bb67a395f904d63c5a145c28b1e8e2f742de8b8c8517293cb8d8a58816b06bc242801f2bd2003ca91813d248e21ccca8991332720a9c95d86650cc6123424f809324860a2c36384f3252619ec19986c50d8219f400b8a2d07be0cec17680b5088643ec20c847101dd0bb68ef844722bd0a2e00f95e9001e491c0d79523027a21cc363801f2bd2003c92386650cc6490c2429951322664e415392bb091a127c04984f325260ccc33d86c50d8219f400b8a2d07be0cec14582ed088e1bd4228447189962ed2228d0f508a257e454c44519e861f5c7934447a18642f42df8bc50996185a176c0b521210a2e7a38a9721cd06be00f849f012612d424981af0a7214fc14586c705da431a1fbc0631a610bb685a90c909b21bb436d801f257612d436286b50d821e0c86882a10f32096460b86050b620e741fb84cb05da08a439a8bc487ef2adc1e68bd8873b42b422e91fa858313cc02f818908e10a2e00f84b5327257a400787eb06861b1c25a86b509e506be24f8093003e12d424986b5051606bc863428b8d82127c049801f096a124c35a82a105161b1c00f92bb035e42d425a82c100c634d448242c1a33e381c8f842a1803e12d496d963d2bba015c9b781131a2a043c6c0428b893e024c00f84b509261ad40d792bb0d8e096460b828b0d8a4344150843b054a45a48a28f112ce24592152c9970b7e2eda150c01f27d22d6c2a1428b803e127c04984b509261ad40d786c705164fa42e585428517127c049801f096a124c36290d10b224aec60b82590bae164c05f936b099e003c16795e524960cc43e9841d152d06be00f84b5093e644ca9195e9027a003c2a180bf0b26166caed86c70d8206bc236426187f23d2a0d7c01f096a34c205ad2bb2136381c847401f803e1ad42ab401f8d8e4aec13085d9016a106c95d868d05a2007cb3a823104de06bc5c242618572106a111c093012a1c0a0c6c6c12bf102d600f96750979007e20d801f0322026405a86c1054a17643468e070e4220dcc0d401f84460984053801f0932024c0c6401f8d8a106c111806b04c2007c33c8c810ced0986360825f8a8a02641ce42238d1a0b4415282a70446129c309860108220ae453b86c50875088e20d8223046608c436084ae84470ae434682d1054a291c0d7c6c104b101360d785f5035e18ac20d804d097a088cc6f81af0bea00ec03b86570cbe1d9414897fa8447097c03b97ed0ce906be12f8077009a06bc130822305165fb430c428b844601340d7826104be01dca3d97ed0c69088e02681af04c2097c03b84990bb251ec5a790b5026216f437241af835e197c12f822300ed06be12f80770932013414581af2d4e047c25e97eb0ce906be145825f00ee01342f78619035e1284b9f86c9215906be3af81af26b90a2e12f8077093201345a785ef04ea0ae4b9f90ad0d9212846e8977f313d0986343947b0bdd097e338849904be04dc055826d2a6a010418b80770bb219dc2fa84a90a4a464a12fc07704be013433a867104c21d9408084bc84c3197c160841a84bf097c03b8de10bb1097e326865f00ee0134bea88cd11a221fc245954d0c65)))) (q (q (ReplayFast.packedGroup 6 0x1b1c93b816f1a8a00440ff86b504fa15442aa863708260ddc4d3898707fe0bdc5cf92f883ff004493b816f1a8a1b1c0bb96af03fe1ad431c85510aaa18dc209894106ee06cc4d341ff802249dc0b78d450b8e1b1c298849502ee251c2a885550c7209cc31b8377024e057c29395ef16a105be24a84b10bc631d420196ae802349dc25886c7092a05dc34682d1002226ec2bc81ff0bc60e1c0b796ae8af312c424a85310022124c93b85c70d8e499c85a90d104e60ae42bc8bef089a1b0437e8bf500a6149c3d887b518c115e6340832083ff05dc33c827d1a8a12c424a85310d8e05dc34682d10022124c0ff8377024e057c29398950d022d0a293c495096214c40d996af07fe005a0afc5310b8e12c4933815f180e300c3da844d1819057e24a815e83ff05dc33a4011a4ee171c36384950a6205dc04b86790a4e09f40ff80110c6a0ae42098591130a263c95585790dfa2684978839b1315004613e86c706ee16444c389a90b26269c34480108b271ed495589aa83ff07fc42b96ae8b230ae4209898d25be263a293d0b505721b0402985270e5e26722c7c28d237626d22c6d3791502106a19fd321018e0cfc3cd458b987633c21eec14707b905de0bb8b5a8b1300d4a2b43f58ffa21fc3fc8031094a0fd422442178e3e085a0bbc4bf0b1659040c0933b2db21b3cbbb8177207e1624167458b8d9e55b42e681770b4a1e542c496a32eed162635d8b5a8ad3039c850453f8d0a5a4229dc5af2b811216020947b012a3242202c64b165d0e0624684850f2605ac00d936b023a1004c654215892a15141e584b5042a038477480690a6e5c7c09f94e12a2e1a5c187929b32a2004c36884f32526046c19982270702510c2ef865281c312541e595db0126549c25a8c85032203ec16a8bab1dee3bfc77e8ef30f1603821e5c589009a1bc210ac6bb04c212542e795da800719b4001402b88323bfa001c6ef1dd2000c202802b0d8a1aec7668f570df63d7409095af1002238cc1d85691e8100ae001840500561bec38184770d6a106464686f08057000c2028ee9032212d40158ecd1ebe14fc0908419296628944d98a9b0bd20f2c1e783fd087a0d9c103402b896a3ba40c884970d6a576c16a8229042a10640158a9b071a10ea10acf5b1ec25c647a1402b8d6a08a425a819108322a6c1fe843d06be0dac1b3853b1d960484a598a4d156a2a2c10a802a8a77125caed86b5096a02545e2867b0d06124c2c88a88880b06443438f2f1e6212d424b86b5099a3ccc16a84051e51000e77481910932162425a95db05aa000c29d8f291e5e3cc486180b50d6a0e3420a82291e6610ec3068cb4800716b42e786c50d7617241308f510a5213940014589803e1bea29dc49901263ba40c884b50a763d7c20c853f2cda433421d8193193114fe7ab8259087e57ec79185f1178514ee0c880b5071a26ca16ac063120a58a4ca880df05a914761818261096a05ac9b5879300c2006c36286c70a3a14ecba182ce8a3b1b1c114857d096a2eac2d7853f1eb63d0c28e8f608a7f16bc3b189e9115e229429f8f331eb2104c3de453f8f161ee429f8f288a773ce479a90d10a763cea2a9cd5f1ab615362da84d88a873bcc34c8efc85bb12d404a844d05b914fe8618f2f0a7716bc1e6c78b079914e62e8932a8a3b183427c8d0d0996529228dc063122d128625085468a2b12d49b143018d46565418044d98f160b32202c2292e310d0e1a1805f09e504260848405177113563068d1c89a316d49f1445b830639b2228cafb15f2143457f442d803e16321e6c4a909f21834a4d888f111a238c45c85890b1e11cc0ab95670d390f0e24c84b502fe0424cae8d3d26d50c8624a85310b864de2169c00728090a2e3cd818305150b3656c84cb157508061bb860682bb02c4c11413b892a0c0c25a809500160e3415080c10596057409d92d301624c4c0078015040205c492386a70d46179c24985331b7207ee0a385d108425adc1e681cc82bb0c0c0058bf902ba106c2e88495096602549b186b9028e4b5492386a30926116c1ee8db924ad05760a384950ba2057438186a50c6a1554140865b05420bc427184a5059a5a7c23d8505312a14bc3ad81fa859b0bc4271846b0d0e0b4c6a885048543051c24a85d10da22a142e99553085a14d423d84a1059a07220aec1470ba2122c0ba84510a6a0e2c0ae86d1150a5ae20aec4510a6614d4291848d0ba21254aed9593096a051c178846b0d92193c31d864321860c842a682a102ba07c2190d395040e5f842798321068a1bca0aec65b09a215340ae80392832224c8ce83c3232911462e88147092a12d404a8573312a124c388876f1b090a868f191e52d4a46620f8d1d5223e3cc494a91ec827704ec0f882a108a242d2245c4b5207e4dacbfe81c888a30ab4245959305e2558c22844d1894612a48eb448b855a174424a95db2b2612d425092d5248e02fc24584cfa5aa025486186d10d4e1a8c24986c308c611b44a186d50dc2397472a8e4d1cc217fc2f684f90b6a342a256c1cd07a215d2250c1470b32073495096db2c11122e3ba85d30d7610b43f0853505d9114685f90bb216e196c7778d5120f90a860f885d1092a576c36682a0888f3d448de922b241250e491743cd828e1744c4a8999309d0e766c68d7f1aee360c16b8d3285430bbcaca9986853f) (q (ReplayFast.packedGroup 6 0x25425a8493002214cc28a846d0a020fda128c0e1096a02fca368be104c24b5428a41f9896a05ac3c9936b084a006cbc98115023e095c77c40e1802209b424b80930de23b3c7a98f611eb212d40fc8f3b264a09840348e4701c107e61518e071e4903860088f5303f2098478586f1096a024c767826d01c202b479d41f981263b3c136932517c23cec12b82a31e49000e77786b50cfe094418b84971dd607e43788f53012a12d42dc849306f6132c00185370bad07e677786b504a20c5c04981f91d921e2c24b82230e0612d46428aab2d9628c20fcc2511dde1ad418b8eeb063609b424b837504c216fcb6387ff104a07e43c597851dd2025c64282cc86eb094477786b50cfe0c5c775831b04da125c04f87ff104a01a4774978503f10c6e77584b5098a13dc2dc837a862f3d840498c8d1da1094633f86b50d82125c777809300223bac128838708ee3d6c7b0873d06360c5c1ba43878022125c33f84b10d121ad43608eef070e14c439e80530dfa124c37896cb057222721c3c0111dd6125c33f82510006132c35a82610b7e0e1a128c09704a10e1e008837b95425b2c515433fa8da3d62193c4190fc63d6c18b8f6086373bbc0c8843b062f0a8c6d18f26862700e45f095c0852f32047674283812a12d4249421581263aea0fccc8f1ea907063c9822a82cf1e2c26a41378922656a07fcc7502fa10049b540e18efa12d43628095092e00442e88147190a1b04ca0971d148502b601c80a12d1220043fc82b5107e2044056936a8127038477786c71df6038477784bd01c251ec0498137053a492c0079247056a5e6c7764093812651ec07f82611dfa1ccc32b876502cd024e25e80ff027e3bac04980630d9a0852049c4bd33060384aea81370d2e3ba4049849d096a064c0e0924683930c4c21c41c18cda1b3417793f5087e09fc604413f896a265207fc0e11dde12f407080ff026e51ec14b8732826f0eac85a40ff893212f4070966d01fe3c649f7829d2cf103fe25e84c101fe003cc0e929a81ff126407080a9053a3bba070c0e103924aec77640e19df6126407080ff0d7612cc04982830162130cb3681370326182409f8f031e9a0fc479b83770ec2104c65581c1193d04fe14180e10162126407f86bb2cda18244bd84ed03f103fe0e48eed01c20f2c9f484992cd202c426192bf04c2047c1368efb1de2080477440e181c23bd4775831701c2126414184c3029e16f425e8efb1de204fcaca82b501fd0c5e24c81c92cda3bb209fc4bd1df63bd47788ef30786196c95e8ef681c3126407086bb0506130cb36813f1dd2047c77d8ef11dfe196c175c37711a50a0e0e48eec81c3072477682d91dd60f2c25a80f10126193402083af1dd2098c10a86c901c212d436484cb0c86193c32582d117560a94597806129a20b0438c8326842b11b410a4263abce36d41fb41c983925e4477d41c98126026421680b5093e0e3425a81c904c64fa40c984ed1dea3ba427289c684c7072416c8099085a12d405a82831dd6104417586c504c50bae05a81311de9098e05a838d0876098c35a826084c73bac1bd80b5013210b427287551dd2361c27685d71975072616c8099012610b425a80b5071a127c362971f03260724775843b08224e8c77441c9896a1b1405a838d00222fe49b181450d821ad4344846d312a079c1fb417784e60ae4131416f803e1c0c0afc01129d219c2008c17702be0724008801f0e4e1c0a0afc17702be05bc20d41ff8af601f42ab416f82ee07fc18b870305d605ba18bc499062d0bae5b9801083ff05dc33a817708560bac0bb80110a5213940ff954d0af6220493f820d0d9219e2175c01102ee12f40ff857b08d61ae436496390aae19e438186570ebe04a44bf41ff9236220c2d4953e839307240afc6c702ee057c38186bd02f3155c026842a82bf05dc64a40118022057c0bb81790e0612742e2801f0d9e05720e4c177083505e60bc801102ee1b3c20d417982f205dc21582eb039207fc1398177063601f4378431b85d6057c00884950b8a09cc0bb974b0e5a0e6424042eb802205dc364857a83ff05e40b79337100216a40af8011092a09cc16c85310b9a05dc0e4858d0aad072635d801082f31b14008415f802205dc0af870303921b1c34a827302ee00440af81790e0507260bb801102be1c0c35681ff03921a520ffc1770022057c175870283930a340bcc0f92635057e00f86ad0d7601342a5401182ee0b7c0bb85310b8e00441118703003e566424e81450aee1c445fc84b10b0e0f440e48179002e1e1c2d0401183fe0bac0ff82812a4e057c00884950132171c2988191124a251415782ad071a051c6b181dd312a19041e283d707a2253c498892d126a0d5c18d83eb0f6e213a0afc4950b8e0cfc01c8387096214c424986690caa07fc005815f0502047c8dd8972870f12c424a8531067e171c35485a0867f171c24a8011096214c41c98493070e19ac36c833f0f02051c0814387892a12c436b874b067f1e1ca6d42638a9e098a168c495096214c4168839285ef1254258853107261194168c389030a0cfa0afc5310962499c0af41ff82ee0044215416f82ee10aa0afc77909a611f2008d27702de351425886c7092a05dc00881ff05a2251c4dd85510aaa18e413986370f360ddc1ff815e85a3004493b817705a21ad431c42d182ee) (ReplayFast.packedGroup 6 0x443388011000616f404ec0e702d101f62ab807d000612a42928657056d01f62ab807d095214940018661056d01f621586c100f9024e0ab829880fb01f4381855700061b1c0b784fd183a141203ec01f02f1000e00184bc800f65443a692468007000c77d8215007202cc777800710ca3be2003c07d03863bdc0038ef50a4a085401c82571dfa12a4689407d9a6e070c77b8d39000e3bd410a82d30a363bca003c19d0cb6001c15185ed02e5001e0018efb1dfa0a5c15180b31dde17cc2fa8215007201f43128545000e024c7758177191a583404e835308221064400883f24d256740e98f93106608fa049c215007201f414b8495000e09440e185d101260bc40a395870952129479e42a3842a001caac407d842a001c77e807d1df10a3e2e884b526d61094245985d0d62051c22c413982d604e2124c8ad284d033e292853a81270c0c0498495096a02540e1865704920bc43648bab190a0a3c86490ef1c8e033a147c5d10a85092603e865703863d3c783828f3062049c3fc82488127070c059800301263b347648ec11d9e3b0c75e8359095214bc8c982a30bda1d8417342a38006024c7668ecf06b260aa14bc6571df90a3e79d987d1e7109863c58b3084af09840978eeb17c2047c05984bd17c612d43c9816b00360184b5a4251842a5cac003c0b3178d00060038001265d090e36b98a28387070c10a41f98b861b2416841c3833a0a0425e80111dd6070c77a812f1005070e24a819d0e7a195401c98fd064106760018efa8167000c0598efa80030004222418f9a365bc468c4123986a5bc412140b3839e085201bc757071500ae36785c30d7a0b42004c6670505000e10a80030d6a098401b94e91dd5000e36380371dd63bbc362802b1dde00dc77586b50d8a1b0400484970126063c3818ed11d9612d40ce872f016610ec76181c30cfe000c03481231dd1070e5f38c148167024c7688ecb0e5e00dc1518be70165067601b8093031e1b0476586c51da23bbc35a800904da2f9c39780b39dd6024c07885c10166135a0c7ceef006e3bac35a86c50d82002413980392c1a323440087fd1eb21bc47b088490fd221fc25a94ef089618b431480370d821ad40e1862f14e5002601b8eeb0012024c75f8f27191e3c9201bc4bd0d8a025424b8011096a1ad46428093006e3b3c768854d1d9100de35a818f04c2145436092d5248e0ad418186c5012a125c00884b5190a00dc01c819d03f23cec2a690d083f312d435a818f04c20c0c28a86c125aa11b473380bf0ba21b1c7778e4705122a4426f82dd03831b0c1fb419d806e00446ae90c8831f1b1401b80110a8a08545f1983521923d543b184e50b76577ca0240e18b76136a01bc0111dee004424b86c5006e14e424685330a6a1ad43cc80e1325a0c1c2a9872a81c300dc24b85390d8e1ad477785230d8a0024793819d1e4900de3628009006e3c9c78f85b10a4a350c69f80931d7e17bc16983131a123c7201bc6b5092e1b1413080e106ea0b6401b867d05061b040c780630381063e362818f06ea098416c80370d8207e428e825083f309842d88525062609420c7c6c51dfd038615186c5092e024c0c786b50d16098433386c7006e3bbc1c081f91da23d8401c80e083f307e4130425181260a5a0c7c6c501261b1c35a8eef04c2063c7678c811da1063e36286b5092e1b1c13080370cf60a0c777800b0bfa17e40c781f999023bf20c7c0391abe3d84a3c80e184e634b45f088c2806f3bbc23b8c810de100263608215001200dc36380e08013002401b8ef50d8e3bbc0c7946c806f0dd401b800905b20a1435a86f104c23d640c780a10ffa21fc2f8881e831f04bc1288eea80131ad477e86c71dde024c4b084bd031e125c2e784b50ee61b1c77780091dd607e424b848d0aee047ca36418f8d8e3bbc25e84b500123bac24b818f03f219f412b845d1b4651b47a7811f0df9095e6d18f5a83f301a46cc946c83873bac77784970cfe0c9c00180691b31063e3638eef097a125c0498ed1031e19fc0e1418f81261b1c0ee818f04b23bbc0048eeb04de02cc0788aee83871cf422e8ec881c312bc6d18eee8013125c00881c30a72148c3638eef0d6a038427b80090de103860ee8497038614e424186c704b21ad477785d13282137c29a877d0022024c362851505da19040708ecb1d9e3b240c78ed1084e1e2c5f587b1156d03860ee80e08387070c0ee80930c063b0c070c6b50d8e3bbc12c80e103f1070e25e82570126070c3638ec08387095c04981c284af0a3c18d837900223d3c3638eef0d6a3d4c18b80630f26391c12b431b86ea077416c86b504b20c6c19f4379867e0dd63638eee867f1ad4775812d051e095c19f431783ba024c1bc82d904b21ad400883170637038418d81f9110a09849a0883086371b140ee82d904b21ad4070945103f23d6c5ca8260862f3d3c3eb8f3c84a312d435a811f17c205ac3c9936b084a006cbc9811483f31b1424b8095002212d4642828503ba17440fc8f531ec2110c2da8b8883f30a1401c81f9046617c4a288b8b172627e443f867b0d1e1a44b88849283f300447a78f5b0f1616d461c40e18d8a3bbc14280110d6a1b040fc867f04a203840ab831b062e098218dc03917c2028412b87f91e9e3d6c44c830b89520c2a18bceef0d821ad4362867f050a07e41288171092e))) (q (ReplayFast.packedGroup 6 0x1bc04a8019092a03ac39e8243002213bca6d877901d2052a075c05b037903a600c805b092a1cf42e184bf0e961dd433582d10bc2651417b86d0812b006402d85c3092a12fc298809502921bf408187750725025600c80111306000c24a873d0caa433485a80f904ea01ec075406f80b6006424a801120f212fc027838d06ee064c04a806f01d103e602d8019092a1cf42e184bf07120b44335818502ee031ca6d8795177503a600c80110006260c531406f802201bc04ac27f03c24572037c019092a1cf432a801101d2016c2e195270d920bda027c06f012a006402d804f06020192075d0cd25724592074d09b25724272059c0e9263502b60a58778809f006402d804f0a05025600a80952131025e00c827d0159025600c80390d7a1ae435d86b521de025492382b5012e473486480b300064ec4b44911a816700e4b4480eb2235025e02d8019012a491c15a84c1017e05c424a86bb21de0b2c23c93630ba21ad406086b90d7a02cc04b800301d7006401c827301d63a649158943038d03ae00c97951c0e3a7c4a191bc816704ec00c4097812e3a64b9f8e9e812f002c21084a0812b006426093630d724b5200ac6bd00321ad400a8ff91f9e1ae432d82751fee4ae4bca978b0005005600c801522b21ae409d815c802b0064060849521321ae4a0e80b1255a0b2c0ae843f001605c4007802f002a491c35386a30bce0a0c29981fb1d32219474f406f80de437a03ec29d029e579203bc65b09325ee48a4864d0986458c08f82ea80df004484b405b812a0062026c28d0425007e2338002803301bc00c80b300320044338804d003e1c0c36286b50d8e19e410a841a809b01dc00c801100fa1b3c35d857b0ce210ac20d855700b60134381828d26e901f603b8019002215ec338842b0cf217b43af85bf0ab6016e08f812f00b501de03b870302be006203bc01f00f9006603b8703003e006403ec42b009a1ae42ab401980ee1c0c24c801f00de006407c86770af610ac124891b023e2204b1e927f000611a432f96a7057e1764bf7841a80ef01bc01c8077000601f4aa6888526821adcb2b841a80ef01bc33b863d0ca20b4c30a80772b36155c00c80f927da21ecbfa86c1085501de03786770c7a1944169861508ce16bc292801909da03e42bd952919a619c42ea96cf038501be00c82de80b758f4381401980de1b1c03786bd00de00642a2823b00b6155a037c41b003201dc04b815b085603ac33881ff00de155c23585d108f6125426680390cae05943ad97d312e6234408f887f2e5905962e8849526f101be03780030aae19dc2e884950072195c99b87f909522174291817281d7006403b815b085600e404b806f0ce219dc2e886b90af617b43f380032e961aec30a867926a252d45b48881023e1d6c45180eb0ae9056e00c807700de1514381815b0d3e13c49ab80b1000612ac118816500b613720b2c0b126ae174435c86bb0e1e10fc12c84890b6a2f520adc01900ee025c0268671255a02c401785570d721c3cc10409784da025c0ad870317f21a7c0f082870a425afc253415b84e6025e13685950d4a2fe4140870280ef006403786710cee106c03b974b0d821ad430a857b02ca155a03bc0770d8215ea03bc01f0e06106c00180190ce208dc94385d9046a197c144929d10022124174816e803301bc33b81910b6e01dc0788019020901de03b870300de19dc04b842b02b619d4363841b191605be362867882b7025c21580770e0612540ad86cd0d8a05bc259866300d105be20d8679083232342ab415b812e10ac03b870300de19dc2bd86b50aae1b1c20d86c50a9e19e448a8486812f01dc3818097297615ea04bc15b0cea01dc381819105024f4c2ec9841007e025c108415b80ee1c0c0378677024252d42bd86cd0d92106c645867880ef01bc33b819100ee59acb1e89530cea047c0ad861480ef0644078801900de19dc2db810480df004433885c30962125403782230e06007c0b7844f00ee0ee4b1e825f0292155c046c5c30a6212c424a808c80ef14c424a84b100de088c03b816f089e1c0c00f85c30d761aa42d080c7020605242c5416f80de1c0c11f80110c2a15ec4a986cd0d7205ba11fc06f0e06007c00886150856254c00180772512039c35e888508361fdc9e1406f807201bc2ab86b9192a15ec20d88650d6a10aa037c06f0c2a129411f8c950af6106c30687d4847f00e42e18531092a1b34360841b02e610aa037c06f13f6000a037c0390b8614c424a806b00ee619c3f880e72c1e01bc03a80450c2a245c2bd82370d7a106a10ad95f0aad074e24a88b30ae5070e33c80f92c6d067621f867b1866124a0c5c7070e7505de37686d909dd01de0bb862500fa155c0c58703003e01dc12f86ac8317062c03e82de8317062c0bb80110aae000c0ce869f183a1b1c2ca419d82ee12542e185310006039c64a98670fe24f0c20d418b82ee5c8c0e780990c4a0a04386417990da5124932417780fa155c0bb82d90d9a1c741ae417782de15ea0b9c6570b1d05be258801100fa155c00186c108560134381816f0d2a16540c584950b8614c4a9386c90726619c23284f51112376c271416f8006155c360842b009a1c0c0188657051a26d43ad83210d8210ac2ab804d0e06000c99b88010ffa21c441f8031002201f428f8959220101f603e86770167) (q (ReplayFast.packedGroup 6 0x7640b44093803202043668109096a05ec363854903b2024c0b4cd092b2a0844280816884230064733800b0db61ba4376861d0cd6651405cc4c7017105a600c85d700c612d423196291cd62d24376964b01e20ea2049c019021243bc04086cd0d8e12d42a481d90c422eac87d809302d206442eb821109324eb20b4c019175605a47f593e922e905a600c90ef02d24fa40b5900720064dac15a823882d343bc27c85d722fe462c2d78b6681270064040810921de43ec25a8bab0d9a03cc3cf86c703b2000c04990dd02d245fc8c583fb231d05a600c810921de43ec25a90dd0d9a1b1c0b5936b056a43d411c90f8812743bc0c8966f0bae48142c1812f0125020600c86cd021212d40bd86c70a9207640018303092a1a5c034979d010243bc109816920124644b3792148427006403198fb08c508467f590031f6a13e430694a50996626a0b4c019021212d45d590ef092a01a432a83030d9a07640018169231645d427c860d151e2774a52857f2e0d05a600c810921de0c0c0ec800301ce16dc0b441e38f1613e41de93b882f303c458f409d8b6a170484c405580960152040c0190d9a12d42a4849500d25e7434b830301e604243cf86c703b2000c040962f006a027439781791ff240143c583cd03c63f9a0bcc0190e5e58bc36684b50a925e740ec800302f248bc8c680e72cde0414109921082f30064397962f0d9a12d42a4979d03b2000c108918301ce05e4082920904274a84b3e9944842358bc26c41e3b28a090c265873513bd027691984d92455020600c81e30b6a1a5c18186c703b2000c2a6809d010107fe0e78ff683c71a5c08484b882fb039c0f18fe702fa40120f1c0e72cde0e9c90841df8f164ee459c80e722e102060408fb282f7006402f817b017d070e02d811d0eae632a0e0d2d50031002600c84970a820022064c4a901924d3a0bec4f904c103ce00c84b5058a05f49b5402b892a170c02d80190d9e002c0798181097e116c2a48109002214c439e802b00a6499c1c982432b2a0d24081878705ea0bcc0a594db07b20dca079c05b0032060425f845b0a921264a3d86cf00f2014c29885c30e7a5754015926701e6090c005959506920cac17a83728307441c9fa89d4820f00640ec8107215a5e6c16d4107820e46d48d4832d236d041ebcd83a0814f006424c80a681e7006417982f92cf2491a06dd08b20f6421c84484552101029eaf28993015502060e7918c80f3016c00c803300ae05340088953007a06040de963d029e19340ec8dd90182036c35d80a72cea0f541ed8081003201e455884ed00ae03cc0438107124610cc55e8517159903ce27680f306e20db421b8183159e29445668acb259a2a320c1c4ed021b132c086967d0a0e2b0a086c5090a1a2afa083c01900ae021c5088923086500ce00c814d037a12fc008800301e2043405f936b001e011415a95e52496053c17782a70c9a060c0198019120a070408390be838307042de81048383355c86990a92aee5e62019c019002206f40a68003021a12fc9b582b5017e003c92595e5029e0bbc0c1864d054e0114848909d211e08c401988632f31060e07381c1212d043600c8003029a12640de8011021a039c0c195db09da618c0e1838d0c9a02d484798b52d22078a0e1c01130c613b484b814f212634ec51341c181ce193414e82a7211e34ac1bf98b48307000c08680e70022425c0de9079029a16b42e485690a52000c01a95c1170604ac3af80b50c1d04360c18019029a12fc08695e5001e4a6c0e18499098602ac00881bd2bb614fc17781df042211b40ff867f0d6a070414141ffa24613b40788ad103fe17b4592421185de1b0415541df803212fc0a68499021a130caed821301565794007929b05de14fc276801101e20604a91821116462bc4592821508ca1ae432580eb18e104360868183802203c42658a0c821b006402d84ed029a06f4008814f071a02d4326818301e2126425f857d2bb65a441088b23164a084c57881df042a119435c86c90c960e24593879b16561eac0864215a29a16f47a341df871a02d432680110d9e0a743668af7229a077c2de85c12371084e00c864f2c3e4b54697410d8c5a1be4479934307e62c1c08683bf16520bf458742118032060c00880f1042235f450942118032016c0a684992bb619340de84bf0022192c2cc96e703fe1b3c14e96f1006e0f7a0ffc0f100065f04b0f95f91401070e00894c6829b00440de814d0cde070c5fe41fb878600620e1c0190132004427681c3000657c44fb814d03f60fe487286b5144e438ca5a98c108d628920fdc4e5144d070e0e180390022618c224888526824c8cb8289f7021242420e1c01100d603c40de80e7013227dcc7b40b781ce02da0dec15b030b042411e801882df47345c3907e82cb58fc00c415f83024c820adc01902b614f40af86a30505057e00c810902b60b2426486b11771056e00c817f097e4daa084c6cf003204ec25f817f26d60b1c363815b099204220adc01900b605fc29e801b023a017c03184bf05061d5c07593210b5504ee1da8018816700442be85450166635403740b3813212542e180110a624de43be80b2822f00642e1849525aa576a074c0190b86125425f85310022052c37e8103022d025600c805b0302549c2e18495097e14c423286c90726162c990406f809e) (ReplayFast.packedGroup 6 0x5e47cf8fb32cca3fa20bcc0030f160b5c7d485b50e5e039cba984cb02f1063e00c820500a6046424a86bd0d9a1b3c00580a3096a15240288063120a5654ca887eb03860ad4bb4923b0c165e741418523031e402432b9546831f016c00c8119092a12d42a486cd0d7a014c02880630fd6241400581c332a25da491d979d050658a426596bb1cce56541e3818f040a1b3c64285b50c2e158459742058032014c36686cf0016028c25a854900a207640018d7f1f5a43bc1028063120a5654ca881c3078e5aec9d4976901ce170423f9628840b006405180530d7a3fec3668ff703b2000cc708fe28397006402881d90006072c0ff8f9505ae3e7a0ffcdc930623fa20e8cff72002153480141cb9fee3e6c6e48fe480a7016c00c8119092a1af436686cf0016028c33684b50a92076400185c32a4e1cf40c0845b0a62499c32a83930692014c1798247248e115ca6d81d10eb6338cc46405380b600643368119092a1cf435e952703b21b342368243096a014422d80372b2a0bbc0c78003006a1b3c2e18531072613d42a4800b0302499c1a4801700a6028c0a681cb1f5e3ecc2f68329015e1d6c7d38c6d07bd072e00c805b000600d42e18495096a039c2e088a10c2e137c3a587790f020f64be7414d8d9e028c7c541198146053408c419d80321af436686cf00a207640018fa12012400c7fa97ff1fd5046600c86bd0d9a1b3c051805103b2000c0ce865b038a072c08c81ff1f42402429798e683ff006425180a300a2076400182d71f3e3ecc1be8ff28397006435e800b096a15240288063120a5654ca887eb03865da4b14923b098e03f20e2c0190d7a1b3c0ec800321de3fec7f6875f065106767fb900120063e6c7f7821f0cae12a4b62990282333e547d48fe11fd2049432b84a927fe229cc818fea81b73efc7e290ad1f8e0b5c7dd40a38032016c33684b50a9201440ec849928f6036c36786cd0d7a029c08490ad0232576c16a8229039601e403e814f033a070c00780a304b6491cca88bc505ea00dc0e241cb80321b3435e8051096a1264aed82d504520424a3d854903b2170c0e1843f04b65aec5e241198032016ca3d8109096a029c35e86cf093219b402881cb053a0bec8528193029e077c0ff81188397006402d8109096a029c35e86cd0d9e002ca3d849900a2492c007924732a20bd401b81cb214a053c0ef839f03ff0c8c4f794db0385077e02d8019096a1d2c2b1878104860a0a0e5c019096a014424c924b001e6544923854903b2575403c80fd03865daa0e2c33b25ae0f7a07ec0191cd61784ae4828280fb014403e924a805703c401540db80321af436681d9000651ec33680510cb609ec07e81c50576209c945942b056a565406d41c580a203f4366908681fb00640e295d50d9a1b3c0ec80032ac243d486585f50ec203f20e2c019096a029c08f86cd0d9e01440ec800300f2053c14e924b001e491c15a9799107620f4414927f05764384874990321e9070e19a94d6837f006432b806309761e2c26841a980b61e843a889f4831f006417a959482d3241400c4139a98606a208ac9fd1426068c50541118032076400181cf1fe663847f04109803212d405f936b001e0bbc92541078032076400181cf06523e22079cfeb31c24022071d22f10da4822066cffb0fa23fda049d7d72635020658b8b1d0a122c52028c6cf00a10156251971509f231fc44640518d7a020436680f302121e7c363809302d2033436a86df0efe038c0838019096a2eac36681d90006014402a41078032175c25a85490c423a640c781111d11038e00c84b502d64dac17a87230de9033600c84b502f6152400580f3069204240b48bab01260204366879f0d8e076400180cd0b6a014402a93e902d610bc9b582ef01c6132c26481072bda182407f86f52dce5c745f3839f1f72306460d850b15e9041e00c84b501e6076400186c702121e7c3668081012605a45d580cd00a201540b58793003616d421780e30992070c291936b05de0bcc15a801d001e0d8c0df8205022a3174749875b006a2e0c08340e3803205ac09c81cb0c124a8430b40558b6a175c071878b03c601548b7872f2ea5038e8c691731bf645f202ac0e30b6a47140f181df0a1619248b54051803216d40ec80030322039c2eb81c50e5e0154ba9878b2406014490841c58032076400180e7032216d40e298d72419071600c85b5096a2eac0ec84f901e22cb2066c0190d9a12d42a481690c42024c04081090d8e076400180cd0bae063c07385c1038a044491592070ebe4ecc7fb98df01e2182459b4111803217040ec800301ce12d42a486210e5e04440ff860d21d907fe39785c1241201463af8050838b485c8fe921b0e5e1834088d8b11665033600c86cd02d2042404086c7096a4fa40b5936b056a033490c8fed242e47f4c69921a819b006425a816b26d60bbc3c9801b085e1b340848093010203cc3cf86c70422132c26481c303fe0714af681110c1243240668cb918420e4465141ff803212d4079816b0f26006c26481c30a82132c9b582ef05e6007400793e90d9a15240b486210102042436381d901c64a841b181bf040a04542238c5d1d264bd45e281fe842300640b5813903961824950826a831f175c8bb916d230646148c0875f0b761cbc306818e82d3006404086cd021212d40bd86c70a92))))) (q (q (q (ReplayFast.packedGroup 6 0x39c61f40ef80563f3485a81311f49038e2db85af1f55036e0158333067a10f2066c05b0032102c077936a819300ac69598b51a924cdc3fe8871017a4c3c0739094818f285c509850d142102f60158d2b046e029e073909a8147006496c9246812f00ac156405f9ef600ae363802a80a3006402d84bb2c526514aca89050d863692015c051039e00aa029c01900b612d42e185310725014600c80510016028c04b84b50a921af40298dff226244fc367914100be44ac053913703021772053c01900b612d43678495005601440ec80030afa16d43c584f92cde2eac6428d110ba241e202fc01900a6014425a86cf2282002c04b86bd227e37fc2a481d90006018c67a9595120a017ca9c90792dde0f1c3c580e71435014e36780190016025c0298cf500be02f48c785b7014d02f600c84b500a6018c04b995100161524482976908c6182caca82b519ea399ca9c86bd2c5e029c8c686613079029e00c802b03b2029c001405f8032025c0058cf50d9a565435e84b500c665442a489052ed2118cad286d90e76399c1e3953903b2000c8c19231017a48aa029c019096a152404b80a30016014c0c0845b06921b8c39280c71d21014e00c86bd03b2000c0298e9f1d063abc29782b10d9e3aca029c019096a1524005809701920b141a4805f017e055c06a946517561af40ec86cf0d9a5aec3cf846d00a5032600c84b51756002c04b86bd0a9201440ec924726d6055c46a9625029a1b3c36696bb25aa014e58c85ad0192014c8c140c980321af4015809903b2000c297944d22e205f490940a781ce4baa04bc6cf0d9a43e487880970022029c2da90ea814f1cbc04b86bd0d9e0cc4008879f014e028c871801900b61af4367833100221e7c21786cd096a00ac02884950ba2145496a924705de00dc09183dd143e43345f381270c2e077c42c40a780221b3c35e80a300a244c489f9141226e1744abc409780321b3436781d90006014404b9079228244ec07385c10e5e04141b8967e812f006425a802b013201440538b55012e4332053d09d00321b3436784b503b2000c01581212c56039ca5987fd0bd221c4c56975f030601142e080bf02ae04e2051c0510056157405180512111028e0158129002243ac00c81d9000600ac01880ce80a7006402881d9000648ac89b80e32222014a03ed0ef240a5fd490a4053ac5600ae35e80a3019200ac029833500fa00643638499096a152402886cd0456076c141979d328901f600c80a3096a12640ec807d099a1b34236407d803200ac05184b5014e06d40844053803200ac102800b0d8e014c25a85491baa0d1ca32402b80320324051802b096a01440ec80f100fa13b400780bf0fd6070c06f80cd0d9e175a066d6bb165d0326363805321ee006402980a3027e1b1c01595d521d607640788003316a12d4367849900a243e402d801903264334642962f0f162ce458581c92c8e2cf420a839b16262c0c1fe92828057006436381d9002201e4366802a8147014c3638f8680a70064029866d096a1b340518499027e029c08481b502e2076c26640a38032014c36686cf0d7a004402881d90006196c05190091f423ff480197312511028e05180530d7a196c15a86cd0022014406680c91f35033600c80a3056a014c35e81d90006036c06680f30ebe1d84083832f11b621f494441079fbe051c7f940f38d7a03cc7c440cd8032036c32d81d900060334a6f40f3803207641948002819b006402980cd120a05c40058cf500c6028c17782f50d7a12d42a481d900061d6c3af876101e63f647ef84a9136103ce00c805103b23a4c1f1831d10e6010c0e840db8032016c029800b019a33d410280a305de1b3435e8011096a01440ec8003031e07143b084950ba2432401b83dc819b006405180530d7a196c15a86cd0d9e00440ec8003023203cc0649289110621ec47181cb1fc6054c7fd40c9a002603c7fb40a38032014c10286cd0d9e19b435e800b002212d42a481d90006491caca936b001e017c0ab81b70426071c17c924b0422028c12083b10c8a036c67180cd05220a7c10a811f028e0674088875f0192041c8004215839a0f9c26585d109d6459c66a4213803212d49b595950d9a1b3c02982050d7a002c008854903b210bc0d99465014e08420e3c0190d9a076400182ff04da028ca3d8035038d028e00c81b72b2a014c36686cf0cda1af40ec80030426073408f821513c60a7c079801903b2000c02986bd00221b343b0818f0146195cbe981cb1199085600c81d90006014caca86bd00221b3425a936b02ae0674088875f031e24440649152842700640ec800300a61af400886cd006a17440ce81110ebe063c2728c1282231b3435e81111fdd017602e87ad197106de00c84b526d6565492380530022081435e86cf0f3e1b34005854903b2000c0dc81b1036e029c108946506e24b549b18abb033a0d6c2da87a7031d08461ce8d88840b006425a873883b7006435e8011096a01440ec92d508da491c11580fd04260a0a0e8c05b0dd21b9c06581da81e703cc801418f9ff60ca47fb4179af363ef20a6c019096a014447d92468233006402881d900063e547cf8f9b0cae5dd2051c01900a207640018f9f20023fa4297928909462712029c05b0032053436686bd031e081408c84950d9e12d40298c85014601440ec800303a2) (q (ReplayFast.packedGroup 6 0xbac17f82b106920d0c1e384610cfe19ec62742b187aa05a2145c1cb0d6a0bfc16e83c70242518a13bc033092e015436081f189960142019c05500c600cc48b807a806700cc02a82eb0d46015401981c785d605a403181cb0d4e06161948463098e1b0c1a140f185d603c435383910652131c1a140f18d460baa057c01100d603c40574165892a018c0e5994d1166118c357834281730a441d08035019e09fa019c05503960bfc0058301078e048401981650a021b6c37698f9017100ce02a8301098e00ca057c01109da0cac1ce8a0e80670154057816903960f1c3618063064e0484035834304861e1cc7c850100220aec019845301d102be0e58041076a0614131405f87060a2a02ac1f100d6094402f849904ee0a4402a819d08da02bc17785cf0659015635c825104ee0a44364832d036a015413f86c103f101561288277052207c402f878b056216d402a852f02ae0c340e3427780d61514c55803304fd02be0f8805f006a09dc0e285ed015e558419e864d043509de0f8805f016a4aec13b821a83e3094416b827f03e262ac14841f183e21ad40da81cb05ae1b141ef832d04fe09441d8966f09f247142e881b683e30b5c13f825100d6072c1d8966f036e0eec2e8830308da071c36486b90c76193c321832d07be07c216bc251009600440db82d7052212542e1853130ce4e9a16bc01129d206da15fc78b05ad07c6025803500d6128c27c85b503c607c46a894571a1a2f4468582bf0cb21c04270861087bf2d14b77821285bf12a416f43d9904a4e0a1eac6c3078d0dee0ab816885d31194174426b83220dec14b812504d50f360e58353077904de0e8813685db00d494e931b0ff21ff444388712e5d065e0c883cd032e2a841768a12879b28d44ff82ed86ba0da412e428fa3160cb4b9f918e80bb2aecc40805c8337072c17687510a820a0a0b7d5f90335023629884fe805700ac0b7406f805601ba02dc05b0119006600c802b051d0b0601582c10031042e015801900b6042a1e5c3cd00310a9601582a500310bb61768018878f00ac1fb80188787016c3ab403780b600da07fc0ff00310efe01584cf00310a2e145801883e300ac0f8407b805601ec00c43bd805613cc00c426380b60064015826285070a0c00c42a180560a821ddc51500310316062801887731cf400c415d805605721dac4850031044e02d811300310b7616e801885a3016c16841f980b607e209bc02b026e00621c4c05b07110e0e02d838287632eac00c419980560662115c22b00310b0e01582c285270a4c00c41e78056079a0c9c05b032505b6015816c80cb016c03243ab80b6161a1d4cdf900310e9e3a28018874700acbfe421980b600ac10c43a180565c021cec02b1a550e6e01594a28733016c6424393805660e400c439198b200621c5d25700310e1e1d1801887031fac00c437d8056265a1bdc02b08810de6015870883d300ac0f4437580560eea14dc02b05350dc60158c4286db00ac542401780b6005a1b1c02b174d0d761fe801881bb016c06e422580b60892068c05b01a10d6e015842286b31e4c00c4353896e00621a4c05b08990d1ec2e80188687016cbde433fa07e006210ec02b04390cf601590b4865b00ac861430386060062195c02b2f81035606a80188653651400c4327b2a2006218dc02b2f250c5e02d89468303060400c43138c620062183d4e700310c06015983b00310bfe733801885fb00acaf3801885f7519400c42f9a78a0062033c05b00cd0bdea01801885eb59dc00c42f3a7d20062177d5db00310baeaca801885d3599c00c42e780565b2a16fd6a100310b6e296801885b300acb0f42d7a7c6006216ac02b2bed0b4e02d893a859f016c3a540c181820062061c0c300310b2e43c80188593235400c42c780564cca162d29b00310afe0158e6283db016c0f642bb80561b42030c06100310ade01591dc856700ac8f442af80564572156c02b23c50aae015915a855300ac8f042a38056456214fc02b23d50a760158d70853300ac8ef429780563f32148c02b21710a260159156850b016c249427f805642ea13ec02b059d09ae0158f90817702ec00c4261805610d212fc02b08750976015843c83eb016c0fa425b80560aba12cc02b0551095e01582aa84ab00ac1594251805642da123c02b23a50906015825c847f00ac12a405780ae006211ec02b04b108ee0158fb6847300ac8cd422980564662111c02b232d086e01590a2842b00ac8a1402d80b600b2109d36b003102fe05f80188423491c00c417f82fe00620b5c16b003105c60b8801882eb05d400c420580563f3a100c02b1f95076e0158fa483b300ac7e841d1897e00620e7c4bb0031072e25a801880c7018c00c41c98056430c87d86dd2165071e015907c838b00ac85f415f8032057c5d5410d821a2b2455e85131599011e0238a0c836f00ac84841b5805643020cec02b2179063e114801882fb08dc54c4163a01220b47f54127803200ac093415382c621b20a6c285148904fe00c931d03025c3209cc371078d001e00c805b096a001a098c01900560ccc18e94d109e5049e892939509e5046600c84b5023236a4ca84121803200ac1a141198032016c1a48061207e4a7c98f874c822345a48be8201231904268b8916b04024582083c01900c2086c92340f39fde3ebc7fb8fe50b7a) (ReplayFast.packedGroup 6 0x93c09690a880e700bcc4280270cb600bc24c81cb038a01cc02084c3023e03740a1815d00ae0ca405f8327043311840d8808682bb00d495c80cf23fd050e06e864d049e008c36480350022112432d888310f616a403e942319925f7a06ec65b0d7202c495c90d68163126435d80c1257e130c02082f30396015c19480bf02e206c404381f518020552039c027025a429a017c49905e6004401381cb02ba052495680b1077603645fc800f005e00f44b380230d7209c426f8067050a148c653844910f654c403984a3176101ce8d597f3237d009e24c81cb00e60374189815d0286010495f802700ae0ca412780bf064e034c0c483b92a4e1a8c00f80f8804f01cc06e815d03960c4c866849901fe008c0d798b5048e427410c8a0906ba098412f837706661aec89d80270581091e86681cb00f61b2402d825f076208648c1964722e213e4584421980461044505414380e603740ae82572496050c01e41f7abf202245224143838a06bcc5a8a0281bb438c039814305e6037486681cb038a422416d9836828703740d798b503ed037603c80dc827b093404340dd8396015c05f8499007a02a40398257049e034caf283270652037417981b1010e11840fa86a318020a1206ec3290396015c05f814f0216043c351828280e712640e5864d00e6015c01e80bf2bca273c0a4813d00f235341c085e501b901ce011864d1b3a01cc8718073048e050c01a8023039607140a495e5001e02fc10882b5043217440b882750d720d0c03581cd081a0b84aa58844848f050c24c84df2fae052405595e50026003c12382710d72086413ac3bb01b2259a138c2110ef2072c090834300d60e042e884ac848f5d141e288d6843306bcc5a8a008287193408380890396438c0a495e5001e1ae41de40738c9a008c0e5854500f20acc2768073316a273c0a182f7001e05d410890af0462086403d83b1048e1ae42304247979243ac27c90d88433022452740738a8a13b415981eb004619340e2807300f60bac0b480892bf208640b88af100d602441a140738c9a00d401190af0462553444287f700e6012c86c4219a29e59ec8c341eb8322151415984ed035e62d450741c584da05fc24c924b257e02ac01e802304ea09c413790cd0292050c09e91b5213a0494889417f83d20a040f48273038904960e585292a4a04940ab953d00ae02fa0bbc4950772170c0e882d10cd61dd40bb94da81b30bc404882a0818b0f0c06240d3866a036406980dd010e07ac10c415585060f3435182ba8297091c154829f09964ee2081c15517362882048c09105d503a61308385073d02b60e58057017e05ac04ad7ab0996023a015c1bd015a01e4008802b020614c42e1817f06ca1efa015c0790b860254074814b00560d9624a83b90a62170c0bf875106a61dcc493414b8022040a015c5450afa00ac12d806f01ce1142056c079002202b4081c14b033102b603c80ad0ada040a056c0110159062e0c5870b29b5025603c836501d1016ea93805b12ce1b0404a40e9865212542e195270772007c35181d1092a0ee42e180110296040c074892686cb00440d7434386660cc413e424f807e093c186808a8653072c02b82c4862f118409342b181162dbc0014241803e014207ac1cb0022174435a82b1051501ae03580f4808701ac021423f80d6090211ec06b047d0226035823c80070224001408b8116000a043c0870005023e047800281db03b4001424d849a000a129c253000509161228002849f093c00140838106000a186c46b000500f601e8002807f00fc001405780ae000a091d2c10245077e2b781de821b132c086416382c6008a168c5c305a10bd6336874e80b70c5c02d42d98b6a0f2a131c1cf04c50a4e149815482b3191c0ac41e78022079a0a6c14d0045054e0788152800b001401142d7892a0eaa159c5452fad09ee687802284ef25b401140a5814a008a02fc05f073104e63918138814718ec0514053892a014a11cc0f1270903fe07f819283a307441c44237aa76008a10dd3c30045071e078926a833b073c1e3407b85d201ea0ccc4950df90616416802283035cfc011417f83a21682044c0570111022e02b808a810f015c043417d83a2499a0b2c2ff1cfd04ce17f8e36825b09ec30f411b802205fc83c41178046000c15a82f481e308dc01140ef80c6073c23140df86ce0972057d8b52e463522033c24331f213ba013c625022e01ac24a819908da0ee410886af03f606040b280270c4a10fc035823d04860bf4199873b02f9009e020806705f9008e01380df00aa008c1948465015e19ec21f40af815e0154011832908ca03bc2f8819c81df0154011832908ca067402a8023065201ac01382d901dd037e02a81690172008e011839300a902e603181cb0309024635181c68047015417582b5004e018c48b80b902d2072c23186c306a6008c856979b0565008e0e5805500c602e4231806b122e03c40b480df0a02009c36183530122008c11e80efb27a02ba048c05500c6245c04840b980aa1a9c17540af804e086a048c09106f208e2019c0ef067a04cc0968288804f0154019816903961ad41ea8055006609dc16b849703961b1419686b50d824aec0b48063064e0bac1e68343002e1184199867f0cf619f420e8027040e0e5c1b28375015e046c05c42d7892e072c35a8063064e))) (q (ReplayFast.packedGroup 6 0xa84127864b004600bc02d405d803200541dd85d10002071412d80410c96016e539987526350106000825b039600440e08211064e0ef423081d7004e259c01f80870ab20c5a013c21103960ef411380bf02420674c7d80b88033072c24a80110d7615141818191009e030404886b9002a00e41dd800b0ba207144b381c10652001c05f82b502aa0e2c1df852310ca009c0b2401586060eec24a8191002200040e28019002a030404886b90d76002c4b381c10652001c15a81550716148c01383a88033072c24a83030082064c000825b0cb60eec2e88011038a016c22783b100ba006427c84a302ea30ac0d48c2f0afe217c4ee85a9065200fc33985e9062d01761028f991ff643243dd83771fee301c602864b0a1a302a02dc49500b63f8c03d824103023fda02dc49500b60ca41278241056a08047ca8fd708be3fa202dc65b004600d495c93cd00b64f2c80084751f35016e03d86c91f2a3fac6418fe88083072c09080010cb60eec18185d1092a004406c82a1049e192c3278643076200d4098806b165e137c0338449050621ec29180411fc607fc7ca4041910e5c54bf98ffa800f00fc00340278946009a017c147077617440e581c504ea4a7432786b90c8620040988121109201ac0e6840d07920b94a688142804f196ca10941711125e8a00ec6ab0351001e076813c8003016c35c805b00e6000424c81cb000e003c0208211064e0d0c230801d004e017c12e81cb024203dc011802f0462423a017ca5d1402292c2b487ad0f5229644bb8a5a804f1b2402d401d80b61b2402d80730046000400381cb0242003c108834301ee0c9c020825d272210640e4400780b601cc011801d000e126405495e50002009c02e802f00ee19341e783db277a1b240e440778002016c03995e5000e007402e802f0046009c36481e480bb008c3648149035e097c1be8a0b1b4229da017c05b0d92001c013800100b601cc00e802f0046097c1be8a7705724392017c0230c9a00d441590a8803b0004013801d0c9a04b4847401d80b6579408f801d005e1b2403b402f805e0074000805b0396001c10980730046009c08d9093212e426425185252fd2427a017c01d0002016c03d81cb000e084caf2811f00e6008c01381c522d645ccbb091470c9a04248b0811b2faa62948b6401d8396001c10980010242545c02d807b03f2062419b83410386126405495e50292095c36483b100e606bc162801d005e0564061402f8002072c00382132a2e016c03d81f90386126436480cd2bca052412f8073035e077c1778a0d0b5a157c2b4828300ba090c0dd4007893202a4af281cb0242016c03980010686001c030831b074609f420480b105de1b242d687d301ba00bca8b81490abe03dc141824303760174868856919122c12017c0dd093202a4af280b105de1f4c2d6805b0d92001c030831b0176006c15a811f00e6008c0008027038a00bc326803501f21f248be97bb229103e6bc09150805f016c039802300f60004013807720f207ec08e8523005e45fc8b5917d061245da03bc00100b601ec0398023004e07140888109094a03e403b917e81f325ecc0c40dd8932579405882ef00b61b24003806107460d0c0e5812100e601ec00080dd01d701e42eb40dd89320bbc36481cb2a4e05242b380f707620df412540b1800e018413e8337068200741a184990152579402d807b000202c4364814903f2095c0ac807b03960ec4af28149024201cc07b80c3899618ec321864f02322cba058c1cb0242000402d8073068603dc03d807909da0ec426584048103192c08640078686579424c81cb0242000405f83bd02160d140fd80eb0196001a039c1cb00ae0ca401e830d064e1ae4230808a80b7000424c81cb00e6016c02b8329007a02fcaf280a92a2e034c0a4838101620ee40a786a301f1016e03980010932072c040992f0c9a0ebc06e814f00b6259c17785ad0b9e15ac2af82c70576033414780c30386107402e414f875e01040a740dd80e602041d7864d325e010406e814f8122098a06ec49912ce0bbc2e782c706fa2a6a040c001004e022401195f9087e06bc040914d15e6029e0c080a6810302240b7802280e7000404080b100f201cc01195f90112037407384ed087e618c8a68bcc81bb06bc500408180020374040807909320d34048896681030374326992f0082000401384990396071403c83b512ce0ec417782bb0fb2053c04080f102ba0d0c085833f047e29320aec1cb0426043c14186552571020627681af12ce029c04040ddb25e010400081cb00ae0ca405f80dd00f2042a06ec0010d760304326992f029e072c02b80bf0652126408781548163071412b924b007a07dc01140738932072c02b803d017e0c9caf280a901a65502017c97b030d0006013865b002212640e2800100f6090495c812d215a02441da4001804e00bc00881c50002435400890df016214a400881cb09ca04b4039887b11020b6cbf9927f2192083432690ef0d7646fa058c2f300224212039d54d123642ac12790e8800300440e583b1004e196c01781c500e6128c058852528122254420888b04d20c1400040b181ba13b405891f882870ad410840b1825a128c32d82f3210642a42978d51175e0c341fc85ed016243ca06ec4a30cb60bcc19584e5210614bc6e48895119a222ca9f97153182) (q (ReplayFast.packedGroup 6 0x31dc1f482d92109022e623847115290206877808120123fac623944b293502062d784e52a3e136c89640278396006424b80110d8a033401390df21ce16d4166878b0101009e0c8808b0036006401380f10c4a13b436284e526fa09ec5278129008a016c1b783590fbe2b0a045c03500321b1400882f3016a022c059810102561d8c06790ee8167139401a908d210a1d8c609408b80324aec01180110d8a437c85490e708ba020635a90e48033000400c8f87038a0064049406b8396015c05f8327065200f410c95e4803301ac33684e50102008c02b83590032022c05d9533110249fca1380010741022e008827e803319b4000817f00320204011866d0002015c1ac806b09ca0e8454840198102008c12780070cda000402b835900d60044005829d040a07641c58249003205b2040c08b032201ac272866d0102000406c8329056a093cbca8f848117072c0c8806b09ca19b4040800101b2015c05f815706b2093c01f8007002200e414684ed0166022c00f8449152221ec09483e91132311c84240b3839602fc0b88359064e19b4005810705f61b5437086e30bfe032c0fa8c270bda373a040c06b09ca064404080b3018602ec06cc01b051a021205dc06b018614942d784e50396015c05f835902ae036406e90ad123621ec44c8c4707d202ec00f82de81bb072c02b80bf02ae0ca415a83590a4a1b242c2820d115e229c4718899065e311c63b82e907d103660e58057017e01ac2d784e5001609243a490ad02660c3427680d9011e06e443440d984a6091416440c38cda0002059c66d000201ac04084e52a66220493f942710f6226414380b3004a06440e5808500ae02fc62480bb87d2024463b408186fe0202059c19105e60d6402b8085a636006a040c011215501ae336819100d60204000801a810301ac011828d00b901ee33680011fde5e5414b406b80d6072c02b80bf02e20ca400583f921ca371c1488307000e329c854406b8396015c05f817106520ad41fc866d001643946e383070002001c8b3865b1ad501760c880232c1a1ff4438880110924c6c26f809900ba03c4013806b010a00440e5807b04b60ec40408a66810b0644011960d0ffa21c4400884900ba03c40358099004e57e412d8a6712ce0244020406b83220edc04c802700d609d4870406b871a1ae4364806b0032008c3f385eb039600441ef960d0ffa21c4400884900ba08c43fc88870b524c6c27084e7076e00d40619715017602cc166820b19ce16d404240c3802246fc8d993c905e246aa05dc88700465c54059820b0f16021467340b3a36e0bc48d7406b839600441ef801121ee43e42a690ea80bb0b8c4de82b5008a0842017c6c3068d009e00d802300e61b04013802f12ce05a4393806b0ba21ad402e406b8d6a4882017c3bb0d6a0c04910922d31564832013c6c10cc20034336803504e6595c15c86dd26361f9c40087f90e0220fc13281d50bee2304874854f11b60ae4254820b29161a6c295401b80e6008c7bb801b005e009c7fb8661057201ac3629003190211749ea8fef215a236c181823510723e6c3828fda80d7198401a81c51ffe01ac9e64027804e00bc01a80b3038a61f40c28fe6816700bc34680270d8a058c059872f02a502ce7f184a90f16320422e87311fc202ec7dd88db046a20e43828fd680a33fc47f398ab1ff1009e0288063005e1a34013405182d200bc34680510ba2017614586c30339014624b801b00a21b14031835903960c9c1758169005e1a3407e822b01de0a0cb27834308c2195420e805d2a9a139443d84fb01e22f3cb8494e280bb3fb47cb8ff50a5e16d415f402f80ba024402e802f003602cc35a8fef03023fc2059c01b01650176017801b1fe60174059c967077501760178ff30ba2018c0b4819d004e1b0c145402f805e02447c4402f8a8a02ccc55954d09ca017444188810d6a16a493f802f0d7643ba059cfe92a9a139444086b524fe3f9c35d82bc803700d400d80b3018614942d78b8301b2037436082e9200a1b243af900881b3006c0598c230187030c29780d901f23dfc17881bf0d923fd207cc0dd05e20ba47f940dd8d723fa206cc0d90d823f9a06cc2f10d823fc2061c0bb00c60bc41ac8f9681773f841818f948167006c03d8fe2816300d403ec5bb1705006e35c801a805f3fe40f481a680373e24360801b060600bc7fc9761002a3efa017c1cb0d921254066844f00fa401c1338fa080371294025802f0d823fb47fc81cb2a9a60b44418f990b520d640b597d50036018410990c92e8609f203ec1cb0762078a03bc57d02b6013a039c0111eee06f40118273016601e2035c5ed0cda00047c2405b820e08fa00cc1cb0242000400a8011038a006402d8057065200fc00382d306b20c9c1de8461068a022c1128c01019663e4263828280b7008c0b0865b25723fbc38a9000805f13e48b38588803300440e5807b0762093c0008015038a1b241ef8019005e016c02ecff31ff662ac7f4405b80b63fb47f081e31fe9016e01a954d09ca22046cb927f0ebe0af4c5590ee805f008c94e8abb26362abc01783b7240613e490d402f8ffa21c43fc8887100216a401a8ce7005e4f2403e878b23f900be32b87f907ea1d7c03e401983960044127807b0762048400a84cb0c96193c321813100d65f2200ac1c50ba20eec00a801900ba) (ReplayFast.packedGroup 6 0x12542e7877505de29b41f385990173146453940ad811a01ac510809514c215141c6834f062a215440d813501f602b41f3877b017206ec539851914da186c5d240b98396001c05c8a4506de29cc288851914d629b42e181c3068d02e6116837314ce192c39a40ad8396001c013836b14e61464288851714da29ac53485c32c9e0d1a04ac0e700050236501806b80120712031c0090001010604886b912cd000e003800300ae072c1938329061a1ae41de846100d5000e02b81cb092a018c06a800305de0104bd583bc80c7018c001c5cf0b86015c0e58327017e0ca424a80090996000c15d86a300d1018e194805703960c9c05f849500120004177824100c60ec40468097007e034c043804108c102360e28a6d1406143c5354063892a072c00481c500020ee435198f9068605dc0af818b04b63f0202eca6d14060694532405380ae10fc0f6803f010d011e13988f4808700fc09e40098012010c36089670d8a072c00386b50936017c0c79527156a2aec1d88121008e0d0c53c8693035e367c5064047883a03dc02340438d82036417f800900c61ad4021819c8013017424d80090d820902004c0570d6a00240e586c506520c9c1de805308c20254c64406baf56023a004c06b0d8a097c09b853700ae1ad424d81cb0652032c004819b05060f3419383430cfe19f408397ab015a0e5c04390d1007e0c8c074406b80ae1b14029c6b50396014a031c6b50936072c36286c1061e50c4031805700d60904029c0bf054a02340294063861e50c424d81cb01fe1b0436292bb016a008c04495f901ba097c0318967091e2eb45da84131911018e187943103964aec05a86b50936018c17f82eb02d206741c98327054a0d0c36180b902260c8c1a4867f01d1037618786c10d8a1ad45fc814507761a24c4a81e7033a259a001d8cf0386000c047803f300102360e587292f8602340af84d305b9010e0e78063064e05a417586b509361b0c142834918da19ec33f82fd08c215dc2b8820704424c7c021802c81b3126c0f840cb8d82032c19440cf86d6009a065c343083901de03080572b424e541b0823e80df12542a280990196033c1dc853100e605f402b82ef027601dc00f806f03a21b1416e813f124d033e00390988197001c2e19098810b12540039705100216a413997d30eb6195c98d84df0ff260c404290790b9e5d1485082f5212502ce8be917705d25cea051d7152129021601c8173095253d2041c00d1c3902060e58211017e00f4af2924b0216034c1a9810f0701019600d82730109013e3e696f08083024424a81cb12ce070419486a300ca01a41c04037819a1a841dc402786ba097200ec00b03960c9cbb480be802b0d7406f40078032009c040805d0396015c193849500220ca400e83bb061a174418185450322002c02080c10d76013c0e28083002a43d46e785b5071603b40038087012e0e6c09140158032009c040804100ae030402e81cb017e05c41938037000e00546ea4037804e015c00c8303039602fc0b8808100821aec24a832907760c3406081551802020c0168327006e01740e28011003e0ec42e8800b012e1d0c05983dd0715020e02e8027065200640408041038a0c0c0c88545009e1aec1dd8057003e028c0e5801107620c9c24a801d061a174401f80832d22025c06583ef019e16d40c140cf985a160462040cb8032009c04083290082017401f809707765a4404186bb092a015c18681c5060606442a2804f03960c9c008801d0ba2002c87a8dcf215a16d41c5812306be2fea040c03d2559010600c83bb004e017418682a10082071404090ad007643c4c2f90f280830c34020408180320eec013830d00ba0a840e58057003e028c00883b1064e0ca42e8808081675a4412a80b3186230b496285070a1e30f461396db15f902061a1846104b60104b4883ef010202ce2f698c681032fdc616870b0a0e309a02ec1cb004e015c19383290d6a118400c85d10d6a072c0138057017e05c41948303077a088402e803f010e00b40d8943f03a5017600c83bb004e015c00f80a30ba21ad40e583bd068a0ca411080b30d8a0c341a1841d092a0c9c18180370022007402e8081072e58448688323073d017602e80190776009c00f85d10d6a072c362830d00d60964ca084df0196033c87a82332165033e00880cf21d208cc85540cf819e42b422e90f2819f08cc0678fc505b23eea067d3ed110642c485388e32ec5032e00c84950ba2009c35a805703960eec00f80a306521b14186801107620c9c00e832d029609fc12885b502ce06d2059c00b03961ddc33e868313460d22040c4950396015c1938303006e0ca435a83430d8a02fc0d982c3312a0f94967977c80bb009c362801907760c3419485d10d6a0d0c20e801f01c9009e00c80270d820eec07a8966804f0644000801b038a017200cc0110396006424b86c5004e015c36080bf06b209040ab86b500d6020405980cb1f0a139406790ef01c244d2067c4e50b5e547c894920f2ae6543418540cba45a4834a8f900081670fe491040818032009c35a808107f24392040c019004e004402b83590d82072c24b86c504821ad403580bf02ae0ca415a80810b7602cc05d8c7707d20b647c140bb89ca3e0c3a48f7e816716ec272803927da136c44188e30166033cae09127227211bc239973c8167)))) (q (q (ReplayFast.packedGroup 6 0x1e2027c00300f2000c0e5802706d20dac1b885d718d227ca015c1cb0f461aac1ef4025800619ba008c02514ea00ac53287af002229b2015c02514ea001c0e587a3004e0dac5338a730f56132c536402583961e8c0128017802e0332012c4c714cd005e0e5805f0f2e005c355859d042500462658a668013000c0088292800b0f4c12f4003800e000c0d7802501ce00142e08104800b0014027814900563e2c0018005009e0504033802500c600ac01a811f092a001c00495af0ffa1ffc87c908d10e220949c1802f21de0ba429885c302e643ea033c067009f0094001802b01ce013a033c00300c6001408f80070012052403380f1015e01d405280690fe1019e0028149004a000c031802b023e3e14ad787ff016e43d2031c023000500ae00180230006019c0318025000a047c364806b014a00ac0a0877505aa3e1484384df2b5e536c3ff83d921d100ae012800300d6019c05286c900561044865402b804a001408f806d2b5e1ffc4128801109201ac146802b00ce0e9a036c00300d6019c05286c900c63e12035c6c90006019c0318005023e002403487f1043643c2015c0250006018c01a8005023e002401580690fe2499486c40698ff656bc7c3402b804a000c0318005023e0024034802b19b601acad787ff104a01b486a90c508224d52036c003000a047c99184df006a12541dc94db0caa1d6c4b9406b80d200ac0318f7e805700940018005023e018c01a9265283e1fc43fd95af00563e0a034c0250006001408f8063006a1dd40349265283e1fc43fd887d2b5e1124bf88f8280d31dd40028141004a000c08f806321023dfcb15828d0ffe0c84412938321a9019e04a8024809f00940038003035e01aa020c28d26e100960038009213a001c0048025006f00047bb4025806e001c00180232e46009201bc007006e018c7bb4037800e000c01a8005023e026c037806d0ff10096012909f05d2426a017c5692c1e4372014c0c507c900160038003035e001400180e7000a000c011800700c63ddc017868d005100be004800700060014c5a8d9f0d72029a014c00700060024c5a8d9f004b02140374005806e09b424a81cb000e000c0048005005e1d6c1678025140e0f5c192871314021e0407885cf0d921aec3e691871426462450b80350a26365a012c02f13fa00dc0038025074a00a45054025805e001401b8009009e009416b90d1219216d4082402580ce189402783d114162834012864b142d009650680030046001c004810500821edc2899191231e00949764067809e001cb788a1700ce000c506804106d9019e868872f22c9013e003800300121b243ba90cd014a4592017c9fd006e12540e58007000628640cc804f140e0ecc03385cf0d920bbc2bb85750382259c29b802f017e03bc0e1863f018d019e24a81cb000e000c0668a1b00ce282c051825e80cf1cfc2a2834b0f522fc2027c199143200144fe8037092a072c003854500ce013c1c683ad04be282a033c199092a072c00385cf0d921aec177857703825b9c29a8327017e56241b187e0809f0334a3f8a1b142e1e9439f86f721a21da41e4890b141621dc1ab9590800b00dc1368003004612540e580070a8a013c035838d011a284c2e180cd1436028c5058419081e105c0338a190e7e01a4a3f8a170dee1e343b4890711ee001438d4069809e12540e5808d1426170c0668a1b00ce286439f80030046001c01b806b0146282c20b8419071a15145f88a0680cf019c0018023000e072c01b804f00d612540468a130b86033450d80a3141610641c6800907ae25dc5038a1721f202941a8406793fa000c00381cb006e013c0358495011a284c2e180cd1436028c505819513fe008c20b838d038603ec03383c507ae15945048a07141e565c426831880cf072c24a808d1426170c4fe8003000e00dc027806b019a286c0518a0b032a27fc0e180692e8a019c1e0831f01ad019e02784950396023450985c3019a286c50c80030046001c01b806b0146282c2078419071a00242a28a070dfe1e34346806681470e340118015004e0dac1e483d11402285c5038a1901e208c4365408d800e013c03589fd006e12540e585ad034604540cb8029004e2e84c3081c2809f00dc24a80070b9e1b2435d82ef022a07040148577174214dc15240378006008c24a8007001202ac01b804f140609cc00d802b00d6173c50985b7043a4322035c25f06fa282a027c0370006001c0118495015635241398a21012a01ac530804f0d92097c53283a52125013e00180070046125405580091a9209cc0358a6114420254027825f14ca0e94866938b22c9013e00384950396173c1778a6d038202fc28c8a73009e15dc2ba8ba10a6e070c385406b8006001c011849501563524139806b0b9e1b2453696e7017101ae0018007004612540558d4904e60254a3f8a730a2e019201bc003000e125405581cb011a01ac6a48095015a034c06a80a3148a016c364947f002a15a45398a650f5a29d401b805e8147000c0038d49004602540048a67316a4cdc3fc88870006001c05e8465014601ba06ac007063a423a069c02303ba08c40a6810706c208f2056c003000e1254055808d1a92008c035838d0396298406980ad03ba08c40a68107002a08f40448a6507ce0cc41b7862514e60d4428c87ad14da29d42e187c281a7) (q (ReplayFast.packedGroup 6 0x8c00780032e46438a010c00d0d8a00840138023007a003cb9181ea801f009c00686c5001e00840c88f871a92029201ec00f1f0a53a4010400f8042009c0118411001d009e010819100ae017c01e8027000100f600686c5038a072c02b800d0042064401e97ab0d760ef201ec003009213b401e809717ad012601e81cb00ae02fc194800d001600840c8804900060cec2768021032210340e2809714d20cac2088a0300ba067c3e78a2117fe2dfa024d7ab027100f60e58021032200fc194800d0d7600de02b8327077a1184bd58086805300147c5400d800a0034010832d0822003c7c5400d800600140148003000a008400690e7000a0cb4af090f910021fe414697f50b5243ec01b92852e2e43d417490dc806f001432d90f8801b001401c832d004219b4006803d2bc216cc29287471bbe1fe464384e90d6a00dc87d87410cba10c4480820e807b001400190e6806f0014b8490fa805301e4877402180060064010838d0052003c7bb403380065cec8bb4029800600a40db82732c1a1fe4443809900e600840198037045e02ca01bc2732c1a1ff443f88010b521fe404c8073071a00dc32b804d19ce17cc2f5954d000600147098e1522ee12a4105972710b900de0028003045e45fc35f917a8067000c01481b704e658343fe887f006e00cc00281b704e658343fe887110021fa40188021071a61dc07882770436020c98d807107da0d54024841f10ea085cbf14037800a000c0db802904e658343fe887f21364a24aa6917f22f61acc8be4033aa9a45e2014c0050052000c01981b7007200dc186803d22f621948bc403d8e4e06da01bd09d000a000c0db81cb00ae02fc194800b006e423c01f824f0562386c71587171c2e016435d8e26806f00cc19482b50cb61f1a019c0211eee126401e8067015100b600286c5065900860028021065a1b14001833d00460abc00081db00660a540168215049e1204155402d80060abc19e82890eca045ca20402bb0c60192010c003004200ac01b809903c2096c081402b800a00a636290a0804f1b040404021800a434401098e90cb6003c7d3803904e64cb40969145049e4592010c00f000601ba00bc003173500561178054801f02d4000400986d60972002c7a30012071435a80050196001c00280270651001602f80230f4600240e28497002e001400780070396008400a80cf031a2a5a010c0030f4600240e28497002e0014003806a801f000c00c80290042003c1088027800a00240e587a3038a125c35a80170686009c37a40218042002413681cb038a1ad43608127020e018a014c021001209b43d196fd2f2d0086004826d000a072c3d181c5092e1ad42fe85fb002e00b4010800f0406084405f83bd068600ac06d829b03660d64014402b8f461cdc015402d8f4600240e28497002e001435a81cb020e4ce41de805700b60d9c37a40218006072c004826d038a1ad42fd84970f4600841de939311d200b41af8019004d00b63d180170057001437a4021839600240e286b50242125c2fc85fd00c20d140eb802d0042300433d8284800b002413681cb000a071403480c1020e00ac34181268057013c3d1806906664b5c00380db0012071424b8017005609b400292bf007e008c2a384cb277e3dda034c003009e072c00481c5092e0b3c3d1826d000a4bd4031c6b500ee0ef2027c0090d820712015c009005609cc011403b8006175a015c0090076013c01586b50389013e1398008807700e40e58057017e0024003875b007609cc27285bb09b6304c08d82a280771d6c03440058006001c00481cb000a0d6c0278057017e055c031803b00da04bc18895ae80db000c004800506b6001c03181cb009e015c05f8157038a1b0424b806d215a09042728fbb2a4a022c7c781bd1f7d01b601d826f001100ee00180070012001403181c50d820d6c3ad80690476076401d85f1000616fc2ad807d04d614940de820480d316fc01c812f09ca577c997406380c6076c13c821480c709cc1378fa2809f000c002800906b6071424b875b039619f414285230161001600181cb0012071424b82cf000e09b43d1924b2eba02d40078005071e0e341089477072900ae00183f90531005e0e580168023009c00a8369011d002600180190022013c004800300f2000c24c806703961e8c2eb80cd00fe01a2004c003009e00443d1800900da175c04e807f0056008c03a8aa0805700ac031407f80064bda03ac0030f460df4209806fa2c61394032406d800606f40a8806e8013013c008806d00ea002403f81af005700ac194407f80da1e8c0e580750012033424b83df0d561ae4263809100fe0ca203ac07500da072c3d1806f019a0f7c48e849707c2025c0fe81ef03e60c7406883870d72131c043807f81922832037c00300dd01d6001806d03961e8c1ed807500df0b2c337806e80eb4bcc62b821280df000c2768a23144e0cac20c986280db000c3d1806307b603ac00187a300da0cacc3184190a8e288c55093110342282a036c00309da2b1c54e87af157d018e00187a300c601ae2eb806980d22aac55487a7154101a60348ae70f6a2b62034c7a90f5e2b5a031c00300120b2c3378a3114461ea4517404f8022072c3d182e704be009c1e8836b009e017c0314067854e0002031c00309da1e8c2eb807f0412170484b405f8006) (ReplayFast.packedGroup 5 0x1f742038cd9011e2c5408383670a22007466840038032006c002806f0156093c0014027a5d201f200cc6c500130024003804e8023025c0e2807480130064002800700fe017c051803b0b6e01dc00883710012624c00f97c6804716f403e402182ae005200dc2b5001d00660068082802b0034016400f800a0ca2006c057000b003c02a801500324cdc3fe800710e200340024019801a005433680010051003602f86c9001a553444287f709ca006401a8007001e0054336801b038e08e40008fa880370064003800f002a19b400080a68033003c02a822f0019003e01180150cda00040078007001a00545b98f76801f003c411887d2a9a0032007c00d0b7a039c1bd8048801b008400c80150cda0034015801b01ce003a006c02300320054006828d01324c6a00cc6c900420064042803d00da0ba4049806a803300543368027089e015400c80010096017c02d98ef266d0066003801900ca1b240304027802a19b4000844f00aa128cc80801b04e60bb2010c0c3002900660258237002b009c00a80210032039c2de954d1102221441287f700925d7c0ab80450059008600d80230d8a0082017c1cb006d00460e58010801b00340204005800a00ba001c00300f502b600180e28157000c0bc40a9839605ea053c00301e50296001986281470014877409d80060ce204dc00307f1026600198c0812b000c8b34093801a3232048c00316b1023600197d68117000c10f4089800628a2042c0050659020e0e583268017002c183408180160be203fc00309d901f600681aa80f3003454e4077801a2a8203ac00d14c901ce0068cbc80e3000c15b406f80063fc2036c003000a3fd2035c005000648a2034c00322f5019e001828880cb0014001917e80c7000c6e34061800645e202ec0032441016e0018fec80b3000c8d94051801a32ba027c0052141013600190e2809300340d6403d800a000c90240338006088a018c003229100b60e580be8057000c7f74021800a001c95d91511c0e1b048c540198d82000c002800700461b147fa80b525760e3412f8020802b009c00a801900060264003802d0056008a016c003005a008c58887f104724382016c003000a00c401686bf240a0ba41399657245220043fe8661057220fc4388e0d04c900661178022802b000c00c8033089e0052019c44f00aa026401e80732e0a4444019403d889e0154018965924c9009e0138003038a024a013c001004e000c0068ff100363fe42d980e700a255340b4888102ae20940d640278006000400d8ff1037a04947ce4021801a0224afc8a4a801f000c0528ff0801b003436480030042438400686c5004e))) (q (ReplayFast.packedGroup 3 0x640e280030032006c01c80a1100220fc00e80712f3200ca00ec0030032017c01c80a10ffe49fc272942725ca08a42fa82ac802702a400486c90025005600180210b7a009c04f40138002000c0028013002a001c00e808b1006026c006805c803b4e2c001401580320712009c019038a00640018007147e0234548400380be000a006c6bb0011000e00080031f05000600c80008007001c0568005002a0254006801f00060c3403f8d650026101c03c4013800a006400e8087002600fc0298ce31581007600a80050032041c040804306ce10fc67180728007001c0018025017500360048015000a003403f805119a6) (q (ReplayFast.packedGroup 2 0x1a2004c007001e004c00180010032002400b8091001610a400840158032000cad787fd0ffe21fc4128015003649ec026401b80be001c0108059006216dc03e40158036000c00c805f000e56bc3ff927f002a1394a1392e5230617d48a5401b800e006400080030042006cad787ff104a011c01180888037) (ReplayFast.packedGroup 1 0x3c0028007000200fc006802e8003000c00c8007002a000409780a5036e423c653909c800300040028019000e005404d809d00c6002403380a5194e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40217 : (runProg 6 (evenMask 217) (s40217,get4 s40217 0) p40217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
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
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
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
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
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
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h72 h74 h85 h98 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s40217 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,Z7032,(R u1 Z3 1)⟩,⟨Z928,(R (R Z4735 u8 8) u72 72),Z7784,Z928⟩,⟨(R u91 Z1590 91),Z5442,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2589,Z6285,Z2589,Z2589⟩⟩,⟨⟨Z182,Z3637,(R (R Z7179 u10 10) u74 74),Z182⟩,⟨(R u21 Z1105 21),(R (R Z4821 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1894 101),Z5578,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2788,Z6590,Z2788,Z2788⟩⟩,⟨⟨(R Z639 u5 5),Z3873,Z7301,(R Z639 u5 5)⟩,⟨Z1254,Z4968,Z1254,Z1254⟩,⟨(R Z2219 u108 108),Z5799,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2954 57),Z6767,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z768,Z4288,Z7479,Z768⟩,⟨Z1483,Z5282,Z1483,Z1483⟩,⟨Z2388,Z6086,Z2388,Z2388⟩,⟨Z3206,(R (R Z6911 u10 10) u74 74),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3469,(R (R Z7052 u10 10) u74 74),(R u65 Z28 65)⟩,⟨(R u91 Z973 91),(R (R Z4753 u8 8) u72 72),Z7838,(R u91 Z973 91)⟩,⟨Z1635,(R Z5471 u36 36),Z1635,Z1635⟩,⟨Z2645,Z6340,Z2645,Z2645⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3726,(R (R Z7201 u10 10) u74 74),(R (R Z272 u5 5) u38 38)⟩,⟨Z1138,(R (R Z4852 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1958,Z5662,Z1958,Z1958⟩,⟨(R u120 Z2834 120),Z6682,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z673,(R (R Z3982 u8 8) u72 72),Z7347,Z673⟩,⟨Z1351,Z5021,Z1351,Z1351⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5851,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6801,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z790,Z4414,Z7516,Z790⟩,⟨Z1510,Z5338,Z1510,Z1510⟩,⟨Z2429,Z6146,Z2429,Z2429⟩,⟨Z3263,Z6931,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3525,Z7092,(R u65 Z67 65)⟩,⟨Z1016,(R (R Z4782 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5498,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2684 120),Z6397,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R Z349 u72 72),Z3775,(R (R Z7236 u10 10) u74 74),(R Z349 u72 72)⟩,⟨Z1168,(R (R Z4870 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u101 Z2000 101),Z5735,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6719,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z707,(R (R Z4018 u8 8) u72 72),Z7396,Z707⟩,⟨(R u91 Z1389 91),Z5089,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2322 101),Z5974,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3110 57),Z6853,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z819,(R Z4556 u36 36),Z7560,Z819⟩,⟨Z1531,(R Z5373 u36 36),Z1531,Z1531⟩,⟨(R u44 Z2454 44),(R (R Z6197 u10 10) u74 74),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R u120 Z3292 120),Z6955,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3579,Z7159,(R u65 Z126 65)⟩,⟨(R u21 Z1044 21),(R (R Z4800 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1815,Z5539,Z1815,Z1815⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6484,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u91 Z558 91),Z3823,(R (R Z7279 u10 10) u74 74),(R u91 Z558 91)⟩,⟨(R Z1223 u56 56),(R (R Z4895 u8 8) u72 72),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u44 (R u34 Z2119 34) 44),(R Z5763 u36 36),(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R u121 Z2936 121),Z6744,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z739,Z4092,Z7435,Z739⟩,⟨(R u91 Z1422 91),Z5160,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2361,Z6030,Z2361,Z2361⟩,⟨Z3173,Z6883,Z3173,Z3173⟩⟩,⟨⟨Z898,Z4664,Z7678,Z898⟩,⟨Z1549,Z5409,Z1549,Z1549⟩,⟨(R u121 Z2525 121),(R (R Z6232 u10 10) u74 74),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3313,Z7003,Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3385,Z7036,(R u1 Z10 1)⟩,⟨Z932,(R (R Z4739 u8 8) u72 72),Z7788,Z932⟩,⟨(R u91 Z1597 91),Z5448,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2593 u98 98),Z6294,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R Z189 u72 72),Z3644,(R (R Z7185 u10 10) u74 74),(R Z189 u72 72)⟩,⟨Z1109,(R (R Z4827 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u101 Z1898 101),Z5587,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2794 120),Z6656,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R Z644 u5 5),Z3877,Z7308,(R Z644 u5 5)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4994,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2226 44),Z5810,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2974 121),Z6776,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z773,Z4328,Z7484,Z773⟩,⟨(R Z1498 u85 85),Z5320,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2403,Z6096,Z2403,Z2403⟩,⟨Z3211,(R (R Z6915 u10 10) u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,Z7066,(R u65 Z32 65)⟩,⟨(R u91 Z982 91),(R (R Z4760 u8 8) u72 72),Z7842,(R u91 Z982 91)⟩,⟨Z1645,Z5478,Z1645,Z1645⟩,⟨Z2651,Z6345,Z2651,Z2651⟩⟩,⟨⟨(R Z296 u72 72),Z3743,(R (R Z7209 u10 10) u74 74),(R Z296 u72 72)⟩,⟨(R Z1142 u85 85),(R (R Z4857 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1972 37),Z5678,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2840 120),Z6698,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z680,(R (R Z3994 u8 8) u72 72),Z7366,Z680⟩,⟨(R Z1357 u74 74),Z5027,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2285 37),Z5861,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6820,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4486,Z7533,(R Z799 u8 8)⟩,⟨Z1514,Z5350,Z1514,Z1514⟩,⟨Z2433,Z6166,Z2433,Z2433⟩,⟨Z3268,Z6937,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3550,Z7113,(R u1 Z90 1)⟩,⟨Z1027,(R (R Z4786 u8 8) u72 72),Z1027,Z1027⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z5509,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨Z2688,Z6450,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z450 65),Z3789,(R (R Z7243 u10 10) u74 74),(R u65 Z450 65)⟩,⟨Z1193,(R (R Z4876 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u120 (R u104 Z2051 104) 120),Z5744,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z6726,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨Z717,(R (R Z4026 u8 8) u72 72),Z7405,Z717⟩,⟨(R u91 Z1393 91),Z5115,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2339,Z5994,Z2339,Z2339⟩,⟨(R u121 Z3132 121),Z6871,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z827 u72 72),(R Z4584 u36 36),Z7566,(R Z827 u72 72)⟩,⟨Z1537,Z5382,Z1537,Z1537⟩,⟨(R u104 Z2469 104),(R (R Z6217 u10 10) u74 74),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R u120 Z3298 120),Z6971,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨Z139,Z3598,Z7163,Z139⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4804 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1854,(R Z5545 u36 36),Z1854,Z1854⟩,⟨(R u101 Z2738 101),Z6498,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u44 Z585 44),Z3833,(R (R Z7283 u10 10) u74 74),(R u44 Z585 44)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4910,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u34 Z2134 34),(R Z5771 u36 36),(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2940 121),(R (R Z6748 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z751,Z4112,Z7442,Z751⟩,⟨(R u91 Z1426 91),Z5177,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2369,Z6040,Z2369,Z2369⟩,⟨Z3181,Z6892,Z3181,Z3181⟩⟩,⟨⟨Z908,Z4672,Z7682,Z908⟩,⟨Z1553,Z5416,Z1553,Z1553⟩,⟨Z2541,Z6245,Z2541,Z2541⟩,⟨Z3326,Z7007,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3441,(R (R Z7041 u10 10) u74 74),(R u65 Z20 65)⟩,⟨Z936,(R (R Z4743 u8 8) u72 72),Z7794,Z936⟩,⟨Z1620,Z5457,Z1620,Z1620⟩,⟨Z2616,Z6316,Z2616,Z2616⟩⟩,⟨⟨(R Z193 u72 72),Z3651,(R (R Z7190 u10 10) u74 74),(R Z193 u72 72)⟩,⟨Z1113,(R (R Z4838 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u101 Z1903 101),Z5607,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2823,Z6664,Z2823,Z2823⟩⟩,⟨⟨Z654,Z3882,Z7316,Z654⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5005,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2233 44),Z5822,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2978 121),Z6782,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z777,(R Z4382 u36 36),Z7488,Z777⟩,⟨Z1502,Z5325,Z1502,Z1502⟩,⟨Z2411,(R (R Z6102 u10 10) u74 74),Z2411,Z2411⟩,⟨Z3240,Z6920,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3510,Z7076,(R u1 Z36 1)⟩,⟨Z1001,(R (R Z4767 u8 8) u72 72),Z7847,Z1001⟩,⟨Z1651,Z5488,Z1651,Z1651⟩,⟨(R (R Z2670 u36 36) u56 56),Z6355,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3749,(R (R Z7213 u10 10) u74 74),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1146 u85 85),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5709 u36 36),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2847,Z6706,Z2847,Z2847⟩⟩,⟨⟨Z687,(R (R Z4002 u8 8) u72 72),Z7385,Z687⟩,⟨(R u91 Z1379 91),Z5035,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2304 101),Z5954,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u44 Z3072 44),Z6826,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z804,Z4526,Z7538,Z804⟩,⟨Z1518,Z5361,Z1518,Z1518⟩,⟨Z2438,(R (R Z6179 u10 10) u74 74),Z2438,Z2438⟩,⟨Z3276,Z6943,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3566,Z7119,(R u1 Z101 1)⟩,⟨Z1034,(R (R Z4791 u8 8) u72 72),Z1034,Z1034⟩,⟨(R (R Z1786 u33 33) u36 36),Z5519,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2693,Z6470,Z2693,Z2693⟩⟩,⟨⟨(R u91 Z541 91),Z3813,(R (R Z7247 u10 10) u74 74),(R u91 Z541 91)⟩,⟨(R Z1197 u85 85),(R (R Z4882 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2086 u33 33),(R Z5753 u36 36),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u120 Z2907 120),Z6730,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z721,(R (R Z4040 u8 8) u72 72),Z7410,Z721⟩,⟨(R u27 Z1398 27),Z5131,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2348,Z6010,Z2348,Z2348⟩,⟨(R u121 Z3142 121),Z6875,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4612,Z7655,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1541,Z5390,Z1541,Z1541⟩,⟨(R u104 Z2476 104),(R (R Z6221 u10 10) u74 74),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3303,Z6978,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3614,Z7169,(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 Z1097 21),(R (R Z4808 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1880 37),(R Z5550 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6525,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3854,(R (R Z7287 u10 10) u74 74),(R (R Z613 u74 74) u108 108)⟩,⟨Z1232,Z4943,Z1232,Z1232⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z5780 u36 36),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2944 121),(R (R Z6753 u10 10) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z755,Z4156,Z7458,Z755⟩,⟨(R u91 Z1430 91),Z5214,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2376,Z6056,Z2376,Z2376⟩,⟨Z3196,Z6898,Z3196,Z3196⟩⟩,⟨⟨Z918,Z4704,Z7701,Z918⟩,⟨(R u27 Z1565 27),Z5425,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u34 Z2557 34),Z6270,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3352,Z7024,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,(R (R Z7048 u10 10) u74 74),(R u65 Z24 65)⟩,⟨(R u91 Z964 91),(R (R Z4749 u8 8) u72 72),Z7834,(R u91 Z964 91)⟩,⟨Z1626,(R Z5464 u36 36),Z1626,Z1626⟩,⟨Z2632,Z6334,Z2632,Z2632⟩⟩,⟨⟨Z247,Z3666,(R (R Z7197 u10 10) u74 74),Z247⟩,⟨Z1133,(R (R Z4847 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u104 (R u101 Z1935 101) 104),(R Z5653 u36 36),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R Z2830 u56 56),Z6676,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z668,(R (R Z3974 u8 8) u72 72),Z7337,Z668⟩,⟨(R Z1330 u10 10),(R Z5014 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2242 44),Z5844,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2982 121),Z6794,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z783,Z4402,Z7507,Z783⟩,⟨Z1506,Z5333,Z1506,Z1506⟩,⟨Z2418,Z6114,Z2418,Z2418⟩,⟨Z3258,Z6927,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3519,Z7084,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1010,(R (R Z4775 u8 8) u72 72),Z7852,Z1010⟩,⟨Z1655,Z5493,Z1655,Z1655⟩,⟨(R u120 Z2678 120),Z6378,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R Z326 u5 5),Z3754,(R (R Z7232 u10 10) u74 74),(R Z326 u5 5)⟩,⟨(R u21 Z1152 21),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1996 101),(R Z5715 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6713,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z700,(R (R (R Z4010 u8 8) u36 36) u72 72),Z7390,Z700⟩,⟨(R u91 Z1384 91),Z5041,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2313 101),(R (R Z5963 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3101 u108 108),Z6835,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z810,Z4546,Z7556,Z810⟩,⟨Z1524,Z5367,Z1524,Z1524⟩,⟨Z2445,(R (R Z6188 u10 10) u74 74),Z2445,Z2445⟩,⟨(R Z3288 u56 56),Z6948,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,Z7139,(R u65 Z116 65)⟩,⟨Z1038,(R (R Z4796 u8 8) u72 72),Z1038,Z1038⟩,⟨Z1811,Z5530,Z1811,Z1811⟩,⟨(R u37 Z2708 37),Z6478,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u91 Z550 91),Z3818,(R (R Z7262 u10 10) u74 74),(R u91 Z550 91)⟩,⟨Z1201,(R (R Z4888 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u121 Z2102 121),(R Z5758 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2932 121),Z6736,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z726,(R (R Z4048 u8 8) u72 72),Z7429,Z726⟩,⟨(R u27 Z1402 27),Z5141,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2354 u38 38),Z6022,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3150 121),Z6879,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4640,Z7673,(R u65 Z866 65)⟩,⟨Z1545,Z5401,Z1545,Z1545⟩,⟨(R u57 Z2490 57),(R (R Z6226 u10 10) u74 74),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u120 Z3307 120),Z6986,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨Z175,Z3620,(R (R Z7173 u10 10) u74 74),Z175⟩,⟨(R u21 Z1101 21),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1890 101),Z5571,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6585,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3861,(R (R Z7291 u10 10) u74 74),(R (R Z617 u74 74) u108 108)⟩,⟨(R u120 Z1240 120),Z4958,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u44 Z2175 44),Z5793,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2948 57),(R (R Z6760 u10 10) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z760,Z4226,Z7475,Z760⟩,⟨(R u21 Z1461 21),(R Z5268 u36 36),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2380,Z6078,Z2380,Z2380⟩,⟨Z3202,(R (R Z6903 u10 10) u74 74),Z3202,Z3202⟩⟩,⟨⟨Z924,Z4730,Z7727,Z924⟩,⟨(R u91 Z1580 91),Z5432,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2574,Z6278,Z2574,Z2574⟩,⟨Z3372,Z7028,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,Z7033,(R u1 Z5 1)⟩,⟨Z929,(R (R Z4736 u8 8) u72 72),Z7785,Z929⟩,⟨(R u91 Z1591 91),Z5443,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2590 u98 98),Z6286,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨Z183,Z3639,(R (R Z7182 u10 10) u74 74),Z183⟩,⟨Z1106,(R (R Z4823 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u101 Z1895 101),Z5579,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2790 120),Z6592,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R Z640 u5 5),Z3874,Z7303,(R Z640 u5 5)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4990,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2220 u108 108),Z5800,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2955 57),Z6773,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z770,Z4308,Z7480,Z770⟩,⟨(R Z1494 u85 85),Z5292,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2389,Z6088,Z2389,Z2389⟩,⟨Z3207,(R (R Z6912 u10 10) u74 74),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3470,Z7054,(R u65 Z29 65)⟩,⟨(R u91 Z977 91),(R (R Z4757 u8 8) u72 72),Z7839,(R u91 Z977 91)⟩,⟨Z1640,(R Z5472 u36 36),Z1640,Z1640⟩,⟨Z2646,Z6341,Z2646,Z2646⟩⟩,⟨⟨Z290,Z3727,(R (R Z7203 u10 10) u74 74),Z290⟩,⟨Z1139,(R (R Z4853 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u37 Z1969 37),(R Z5670 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2836 120),Z6688,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z674,(R (R Z3986 u8 8) u72 72),Z7349,Z674⟩,⟨(R Z1354 u74 74),Z5022,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2276,Z5852,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6803,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z793,Z4444,Z7518,Z793⟩,⟨Z1511,Z5339,Z1511,Z1511⟩,⟨Z2430,Z6154,Z2430,Z2430⟩,⟨Z3264,Z6932,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3545,Z7094,(R (R Z87 u74 74) u98 98)⟩,⟨Z1018,(R (R Z4783 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5500,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2685 120),Z6398,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R Z350 u72 72),Z3780,(R (R Z7237 u10 10) u74 74),(R Z350 u72 72)⟩,⟨Z1180,(R (R Z4873 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u120 (R u104 Z2043 104) 120),Z5736,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u120 Z2898 120),Z6720,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z711,(R (R Z4020 u8 8) u72 72),Z7399,Z711⟩,⟨(R u91 Z1390 91),Z5090,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2325,Z5975,Z2325,Z2325⟩,⟨(R u57 Z3112 57),Z6855,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z822,(R Z4560 u36 36),Z7562,Z822⟩,⟨Z1534,(R Z5376 u36 36),Z1534,Z1534⟩,⟨(R u104 Z2463 104),(R (R Z6198 u10 10) u74 74),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3293,Z6956,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,Z7160,(R u65 Z127 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4801 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1817,Z5540,Z1817,Z1817⟩,⟨(R u101 Z2729 101),Z6485,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z565,Z3824,(R (R Z7280 u10 10) u74 74),Z565⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4901 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u34 Z2122 34),(R Z5765 u36 36),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2937 121),Z6745,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z742,Z4096,Z7438,Z742⟩,⟨(R u91 Z1423 91),Z5162,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2365,(R (R Z6034 u10 10) u74 74),Z2365,Z2365⟩,⟨Z3174,(R (R Z6884 u10 10) u74 74),Z3174,Z3174⟩⟩,⟨⟨Z901,Z4666,Z7679,Z901⟩,⟨Z1550,Z5410,Z1550,Z1550⟩,⟨(R u121 Z2529 121),Z6234,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3317,Z7004,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3386,(R (R Z7037 u10 10) u74 74),(R u1 Z15 1)⟩,⟨Z933,(R (R Z4740 u8 8) u72 72),Z7791,Z933⟩,⟨(R u91 Z1598 91),Z5451,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,Z6301,Z2594,Z2594⟩⟩,⟨⟨(R Z190 u72 72),Z3645,(R (R Z7186 u10 10) u74 74),(R Z190 u72 72)⟩,⟨Z1110,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1110,Z1110⟩,⟨(R u101 Z1899 101),Z5596,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2804,Z6657,Z2804,Z2804⟩⟩,⟨⟨Z645,Z3879,Z7309,Z645⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5001,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2227 44),Z5817,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2975 121),Z6777,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z774,Z4370,Z7485,Z774⟩,⟨(R Z1499 u85 85),Z5321,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2404,Z6098,Z2404,Z2404⟩,⟨Z3219,(R (R Z6916 u10 10) u74 74),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3495,Z7068,(R u65 Z33 65)⟩,⟨Z985,(R (R Z4761 u8 8) u72 72),Z7843,Z985⟩,⟨Z1646,Z5481,Z1646,Z1646⟩,⟨Z2656,Z6348,Z2656,Z2656⟩⟩,⟨⟨(R Z297 u72 72),Z3745,(R (R Z7210 u10 10) u74 74),(R Z297 u72 72)⟩,⟨(R Z1143 u85 85),(R (R Z4858 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1973 37),Z5691,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2841 120),Z6700,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z681,(R (R Z3996 u8 8) u72 72),Z7367,Z681⟩,⟨(R Z1358 u74 74),Z5028,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u37 Z2287 37),Z5862,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3052,Z6823,Z3052,Z3052⟩⟩,⟨⟨(R Z801 u8 8),Z4506,Z7534,(R Z801 u8 8)⟩,⟨Z1515,Z5352,Z1515,Z1515⟩,⟨Z2434,(R (R Z6173 u10 10) u74 74),Z2434,Z2434⟩,⟨Z3270,Z6940,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3551,Z7114,(R u1 Z92 1)⟩,⟨Z1028,(R (R Z4788 u8 8) u72 72),Z1028,Z1028⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z5510,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u120 Z2690 120),Z6458,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R Z455 u74 74),Z3799,(R (R Z7244 u10 10) u74 74),(R Z455 u74 74)⟩,⟨Z1194,(R (R Z4877 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5746,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u120 Z2903 120),Z6727,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4028 u8 8) u72 72),Z7406,(R Z718 u74 74)⟩,⟨(R u27 Z1395 27),Z5116,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2341,Z6005,Z2341,Z2341⟩,⟨(R u121 Z3136 121),Z6872,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4592,Z7637,(R Z828 u72 72)⟩,⟨Z1538,Z5383,Z1538,Z1538⟩,⟨(R u104 Z2470 104),(R (R Z6218 u10 10) u74 74),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨(R u120 Z3299 120),Z6973,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨Z141,Z3602,Z7164,Z141⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4805 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u104 Z1863 104),(R Z5546 u36 36),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2748 u85 85),Z6509,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z596,Z3835,(R (R Z7284 u10 10) u74 74),Z596⟩,⟨Z1228,Z4914,Z1228,Z1228⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5773 u36 36),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2941 121),(R (R Z6749 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z752,Z4114,Z7455,Z752⟩,⟨(R u91 Z1427 91),Z5191,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2371,Z6042,Z2371,Z2371⟩,⟨Z3192,Z6895,Z3192,Z3192⟩⟩,⟨⟨Z910,Z4684,Z7683,Z910⟩,⟨(R u27 Z1554 27),Z5417,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u34 Z2547 34),Z6246,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3339,Z7008,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3443,(R (R Z7042 u10 10) u74 74),(R u65 Z21 65)⟩,⟨(R u27 Z941 27),(R (R Z4744 u8 8) u72 72),Z7795,(R u27 Z941 27)⟩,⟨Z1621,Z5458,Z1621,Z1621⟩,⟨Z2618,Z6325,Z2618,Z2618⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3661,(R (R Z7191 u10 10) u74 74),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1114,(R (R Z4840 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u101 Z1904 101),(R Z5608 u36 36),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2824,Z6665,Z2824,Z2824⟩⟩,⟨⟨Z657,Z3883,Z7317,Z657⟩,⟨Z1307,Z5011,Z1307,Z1307⟩,⟨(R u44 Z2235 44),Z5829,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2979 121),Z6787,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z778,(R Z4384 u36 36),Z7501,Z778⟩,⟨Z1503,Z5326,Z1503,Z1503⟩,⟨Z2412,(R (R Z6103 u10 10) u74 74),Z2412,Z2412⟩,⟨Z3245,Z6921,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3512,Z7079,(R u1 Z38 1)⟩,⟨Z1002,(R (R Z4770 u8 8) u72 72),Z7849,Z1002⟩,⟨Z1652,Z5489,Z1652,Z1652⟩,⟨(R (R Z2672 u36 36) u56 56),Z6358,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3750,(R (R Z7214 u10 10) u74 74),(R (R Z322 u5 5) u8 8)⟩,⟨Z1147,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1147,Z1147⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5710 u36 36),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u120 Z2887 120),Z6708,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z691,(R (R Z4004 u8 8) u72 72),Z7387,Z691⟩,⟨(R u91 Z1380 91),Z5037,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2307 101),Z5956,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3074,Z6827,Z3074,Z3074⟩⟩,⟨⟨Z806,Z4528,Z7552,Z806⟩,⟨Z1519,Z5362,Z1519,Z1519⟩,⟨Z2439,(R (R Z6185 u10 10) u74 74),Z2439,Z2439⟩,⟨Z3277,Z6944,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3568,Z7122,(R u1 Z103 1)⟩,⟨Z1035,(R (R Z4792 u8 8) u72 72),Z1035,Z1035⟩,⟨(R (R Z1787 u33 33) u36 36),Z5521,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2697,Z6474,Z2697,Z2697⟩⟩,⟨⟨(R u91 Z544 91),Z3814,(R (R Z7259 u10 10) u74 74),(R u91 Z544 91)⟩,⟨(R Z1198 u85 85),(R (R Z4883 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2093 121),(R Z5754 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2929 57),(R (R Z6731 u10 10) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4042 u8 8) u72 72),Z7423,(R Z722 u74 74)⟩,⟨(R u27 Z1399 27),Z5135,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2350 u38 38),Z6014,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3143 121),Z6876,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4624,Z7656,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1542,Z5394,Z1542,Z1542⟩,⟨Z2477,(R (R Z6222 u10 10) u74 74),Z2477,Z2477⟩,⟨(R u120 Z3304 120),Z6979,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3615,Z7170,(R Z165 u36 36)⟩,⟨(R u21 Z1098 21),(R (R Z4810 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1885 37),Z5552,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6526,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3858,(R (R Z7288 u10 10) u74 74),(R (R Z614 u74 74) u108 108)⟩,⟨(R u120 Z1234 120),Z4946,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z5786 u36 36),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2945 121),(R (R Z6755 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z757,Z4182,Z7459,Z757⟩,⟨Z1446,Z5215,Z1446,Z1446⟩,⟨Z2377,Z6058,Z2377,Z2377⟩,⟨Z3198,Z6900,Z3198,Z3198⟩⟩,⟨⟨Z920,Z4722,Z7719,Z920⟩,⟨(R u27 Z1566 27),Z5426,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u34 Z2558 34),Z6273,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3353,Z7025,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R (R Z7049 u10 10) u74 74),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),(R (R Z4750 u8 8) u72 72),Z7835,(R u91 Z967 91)⟩,⟨Z1627,(R Z5465 u36 36),Z1627,Z1627⟩,⟨Z2641,Z6336,Z2641,Z2641⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3668,(R (R Z7198 u10 10) u74 74),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1134,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1134,Z1134⟩,⟨(R u101 Z1939 101),Z5654,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2831 u56 56),Z6677,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z669,(R (R Z3976 u8 8) u72 72),Z7338,Z669⟩,⟨(R Z1331 u10 10),(R Z5015 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5845,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6795,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z784,Z4404,Z7509,Z784⟩,⟨Z1507,Z5334,Z1507,Z1507⟩,⟨Z2421,Z6122,Z2421,Z2421⟩,⟨Z3259,Z6928,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3521,Z7086,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1011,(R (R Z4776 u8 8) u72 72),Z1011,Z1011⟩,⟨Z1656,Z5494,Z1656,Z1656⟩,⟨(R u120 Z2679 120),Z6386,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z343,Z3756,(R (R Z7233 u10 10) u74 74),Z343⟩,⟨Z1158,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1158,Z1158⟩,⟨(R u101 Z1997 101),Z5718,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 (R u104 Z2893 104) 120),(R (R Z6714 u10 10) u74 74),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z701,(R (R (R Z4012 u8 8) u36 36) u72 72),Z7392,Z701⟩,⟨(R u91 Z1385 91),Z5044,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2316 101),Z5966,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3102 u108 108),Z6837,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z813,Z4548,Z7557,Z813⟩,⟨Z1527,Z5370,Z1527,Z1527⟩,⟨(R u44 Z2447 44),(R (R Z6189 u10 10) u74 74),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R Z3289 u56 56),Z6950,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3574,Z7140,(R u65 Z117 65)⟩,⟨Z1039,(R (R Z4797 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1812,(R Z5532 u36 36),Z1812,Z1812⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6479,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u91 Z554 91),Z3820,(R (R Z7263 u10 10) u74 74),(R u91 Z554 91)⟩,⟨Z1202,(R (R Z4889 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u121 Z2106 121),(R Z5759 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2933 121),Z6737,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z728,Z4080,Z7430,Z728⟩,⟨(R u27 Z1403 27),(R Z5148 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2355 u38 38),Z6024,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3158,Z6880,Z3158,Z3158⟩⟩,⟨⟨(R Z878 u85 85),Z4652,Z7674,(R Z878 u85 85)⟩,⟨Z1546,Z5402,Z1546,Z1546⟩,⟨(R u57 Z2499 57),(R (R Z6229 u10 10) u74 74),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u120 Z3308 120),Z6988,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨Z176,Z3632,(R (R Z7174 u10 10) u74 74),Z176⟩,⟨(R u21 Z1102 21),(R (R Z4817 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1891 101),Z5572,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2780 120),Z6586,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z618,Z3864,(R (R Z7292 u10 10) u74 74),Z618⟩,⟨(R u120 Z1242 120),Z4959,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2207,Z5794,Z2207,Z2207⟩,⟨(R u57 Z2950 57),(R (R Z6761 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z761,Z4242,Z7476,Z761⟩,⟨(R u21 Z1467 21),(R Z5269 u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2381,Z6080,Z2381,Z2381⟩,⟨Z3203,(R (R Z6905 u10 10) u74 74),Z3203,Z3203⟩⟩,⟨⟨Z925,Z4732,Z7728,Z925⟩,⟨(R u91 Z1584 91),Z5436,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2580,Z6280,Z2580,Z2580⟩,⟨Z3373,Z7029,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,Z7034,(R u1 Z6 1)⟩,⟨Z930,(R (R Z4737 u8 8) u72 72),Z7786,Z930⟩,⟨(R u91 Z1592 91),Z5446,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2591 u98 98),Z6288,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z187,Z3641,(R (R Z7183 u10 10) u74 74),Z187⟩,⟨Z1107,(R (R Z4825 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u101 Z1896 101),Z5580,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2792 120),Z6594,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R Z642 u5 5),Z3875,Z7304,(R Z642 u5 5)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4992 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2221 u108 108),Z5805,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2956 57),Z6774,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z771,Z4314,Z7481,Z771⟩,⟨(R Z1495 u85 85),Z5313,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2392,Z6090,Z2392,Z2392⟩,⟨Z3208,(R (R Z6913 u10 10) u74 74),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3472,Z7056,(R u65 Z30 65)⟩,⟨(R u91 Z979 91),(R (R (R Z4758 u8 8) u36 36) u72 72),Z7840,(R u91 Z979 91)⟩,⟨Z1642,Z5474,Z1642,Z1642⟩,⟨Z2647,Z6342,Z2647,Z2647⟩⟩,⟨⟨(R Z294 u72 72),Z3729,(R (R Z7204 u10 10) u74 74),(R Z294 u72 72)⟩,⟨Z1140,(R (R Z4854 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u37 Z1970 37),Z5674,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2837 120),Z6690,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z675,(R (R Z3990 u8 8) u72 72),Z7350,Z675⟩,⟨Z1355,Z5023,Z1355,Z1355⟩,⟨(R u37 Z2278 37),Z5854,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6804,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z796,Z4464,Z7519,Z796⟩,⟨Z1512,Z5340,Z1512,Z1512⟩,⟨Z2431,Z6158,Z2431,Z2431⟩,⟨Z3265,Z6934,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z88,Z3546,Z7109,Z88⟩,⟨Z1025,(R (R Z4784 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5502,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2686 120),Z6399,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z352,Z3786,(R (R Z7239 u10 10) u74 74),Z352⟩,⟨Z1182,(R (R Z4874 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u120 (R u104 Z2045 104) 120),Z5737,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6722,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z712,(R (R Z4022 u8 8) u72 72),Z7400,Z712⟩,⟨(R u91 Z1391 91),Z5091,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2329,Z5982,Z2329,Z2329⟩,⟨(R u57 Z3117 57),Z6869,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z824 u72 72),(R Z4564 u36 36),Z7563,(R Z824 u72 72)⟩,⟨Z1535,(R Z5377 u36 36),Z1535,Z1535⟩,⟨Z2464,(R (R Z6199 u10 10) u74 74),Z2464,Z2464⟩,⟨Z3294,Z6957,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,Z7161,(R u65 Z129 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4802 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u104 Z1850 104),(R Z5542 u36 36),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u101 Z2732 101),Z6486,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u44 Z574 44),Z3825,(R (R Z7281 u10 10) u74 74),(R u44 Z574 44)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4902 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 (R u34 Z2128 34) 44),(R Z5767 u36 36),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u121 Z2938 121),Z6746,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z744,Z4100,Z7440,Z744⟩,⟨(R u91 Z1424 91),Z5163,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2367,(R (R Z6036 u10 10) u74 74),Z2367,Z2367⟩,⟨Z3178,Z6889,Z3178,Z3178⟩⟩,⟨⟨Z906,Z4668,Z7680,Z906⟩,⟨Z1551,Z5411,Z1551,Z1551⟩,⟨(R u121 Z2532 121),Z6237,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3321,Z7005,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3388,(R (R Z7038 u10 10) u74 74),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z934,(R (R (R Z4741 u8 8) u36 36) u72 72),Z7792,Z934⟩,⟨Z1606,Z5452,Z1606,Z1606⟩,⟨Z2600,Z6305,Z2600,Z2600⟩⟩,⟨⟨Z191,Z3647,(R (R Z7187 u10 10) u74 74),Z191⟩,⟨Z1111,(R (R Z4830 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u101 Z1901 101),Z5605,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2806,Z6658,Z2806,Z2806⟩⟩,⟨⟨Z647,Z3880,Z7311,Z647⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5002 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2229 44),Z5818,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2976 121),Z6778,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z775,Z4374,Z7486,Z775⟩,⟨Z1500,Z5322,Z1500,Z1500⟩,⟨Z2406,Z6100,Z2406,Z2406⟩,⟨Z3233,Z6917,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,Z7070,(R u65 Z34 65)⟩,⟨Z989,(R (R Z4765 u8 8) u72 72),Z7844,Z989⟩,⟨Z1648,Z5482,Z1648,Z1648⟩,⟨Z2662,Z6353,Z2662,Z2662⟩⟩,⟨⟨Z298,Z3746,(R (R Z7211 u10 10) u74 74),Z298⟩,⟨(R Z1144 u85 85),(R (R (R Z4859 u8 8) u36 36) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1974 37),Z5696,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2843,Z6702,Z2843,Z2843⟩⟩,⟨⟨Z685,(R (R Z3998 u8 8) u72 72),Z7369,Z685⟩,⟨(R u27 Z1377 27),Z5029,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2290 37),Z5890,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u44 Z3066 44),Z6824,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4516 u36 36),Z7536,(R Z802 u8 8)⟩,⟨Z1516,(R Z5353 u36 36),Z1516,Z1516⟩,⟨Z2435,(R (R Z6175 u10 10) u74 74),Z2435,Z2435⟩,⟨Z3271,Z6941,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3563,Z7115,(R u1 Z99 1)⟩,⟨Z1029,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1029,Z1029⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z5511 u36 36),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u120 Z2691 120),Z6460,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3810,(R (R Z7245 u10 10) u74 74),(R u27 Z518 27)⟩,⟨(R Z1195 u85 85),(R (R Z4880 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5751,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z6728,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4032 u8 8) u72 72),Z7407,(R Z719 u74 74)⟩,⟨(R u27 Z1396 27),Z5118,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2342,Z6006,Z2342,Z2342⟩,⟨(R u121 Z3137 121),Z6873,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4596,Z7640,(R Z829 u72 72)⟩,⟨Z1539,Z5384,Z1539,Z1539⟩,⟨Z2471,(R (R Z6219 u10 10) u74 74),Z2471,Z2471⟩,⟨(R u120 Z3301 120),Z6976,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3603,Z7167,(R Z162 u8 8)⟩,⟨Z1095,(R (R Z4806 u8 8) u72 72),Z1095,Z1095⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5548 u36 36),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2753,Z6513,Z2753,Z2753⟩⟩,⟨⟨Z608,Z3839,(R (R Z7285 u10 10) u74 74),Z608⟩,⟨Z1229,Z4931,Z1229,Z1229⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z5774 u36 36),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2942 121),(R (R Z6750 u10 10) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z753,Z4142,Z7456,Z753⟩,⟨(R u91 Z1428 91),Z5199,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2374,Z6046,Z2374,Z2374⟩,⟨Z3193,Z6896,Z3193,Z3193⟩⟩,⟨⟨Z913,Z4688,Z7685,Z913⟩,⟨(R u27 Z1558 27),(R Z5421 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u34 Z2553 34),Z6249,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3341,Z7022,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3446,(R (R Z7044 u10 10) u74 74),(R u65 Z22 65)⟩,⟨(R u27 Z945 27),(R (R Z4745 u8 8) u72 72),Z7796,(R u27 Z945 27)⟩,⟨Z1622,Z5461,Z1622,Z1622⟩,⟨Z2623,Z6327,Z2623,Z2623⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3663,(R (R Z7193 u10 10) u74 74),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1115,(R (R Z4842 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5617,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R Z2827 u56 56),Z6666,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z665,Z3888,Z7332,Z665⟩,⟨(R Z1328 u10 10),(R Z5012 u36 36),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u44 Z2236 44),Z5840,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2980 121),Z6790,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z780,Z4392,Z7503,Z780⟩,⟨Z1504,Z5327,Z1504,Z1504⟩,⟨Z2414,Z6110,Z2414,Z2414⟩,⟨Z3247,Z6923,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3515,Z7081,(R u34 (R u1 Z39 1) 34)⟩,⟨Z1005,(R (R Z4773 u8 8) u72 72),Z7850,Z1005⟩,⟨Z1653,Z5491,Z1653,Z1653⟩,⟨(R (R Z2673 u36 36) u56 56),Z6366,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3752,(R (R Z7227 u10 10) u74 74),(R (R Z323 u5 5) u8 8)⟩,⟨Z1148,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1148,Z1148⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z5712 u36 36),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6710,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4006 u8 8) u72 72),Z7388,(R Z694 u10 10)⟩,⟨(R u91 Z1381 91),Z5039,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2310 101),Z5958,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3099 u108 108),Z6830,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z807,Z4542,Z7554,Z807⟩,⟨Z1521,(R Z5363 u36 36),Z1521,Z1521⟩,⟨(R u44 Z2441 44),(R (R Z6186 u10 10) u74 74),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3280,Z6945,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3569,Z7124,(R u1 Z104 1)⟩,⟨Z1036,(R (R Z4793 u8 8) u72 72),Z1036,Z1036⟩,⟨(R (R Z1788 u33 33) u36 36),Z5523,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2700,Z6476,Z2700,Z2700⟩⟩,⟨⟨(R u91 Z546 91),Z3816,(R (R Z7260 u10 10) u74 74),(R u91 Z546 91)⟩,⟨Z1199,(R (R Z4886 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u121 Z2096 121),(R Z5755 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2930 121),Z6732,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4044 u8 8) u72 72),Z7425,(R Z723 u74 74)⟩,⟨(R u27 Z1400 27),Z5137,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2351 u38 38),Z6016,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3144 121),Z6877,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4628,Z7657,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1543,Z5397,Z1543,Z1543⟩,⟨(R u104 Z2481 104),(R (R Z6224 u10 10) u74 74),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨(R u120 Z3305 120),Z6981,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3616,Z7171,(R (R Z166 u8 8) u36 36)⟩,⟨(R u21 Z1099 21),(R (R Z4812 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z5569,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6577,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3859,(R (R Z7289 u10 10) u74 74),(R (R Z615 u74 74) u108 108)⟩,⟨(R u120 Z1236 120),(R Z4956 u36 36),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2170,Z5789,Z2170,Z2170⟩,⟨Z2946,(R (R Z6758 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z758,Z4198,Z7460,Z758⟩,⟨Z1447,Z5221,Z1447,Z1447⟩,⟨Z2378,Z6066,Z2378,Z2378⟩,⟨Z3200,(R (R Z6901 u10 10) u74 74),Z3200,Z3200⟩⟩,⟨⟨Z921,Z4724,Z7720,Z921⟩,⟨(R u27 Z1570 27),Z5429,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u34 Z2560 34),Z6274,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3357,Z7026,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,(R (R Z7050 u10 10) u74 74),(R u65 Z26 65)⟩,⟨(R u91 Z970 91),(R (R Z4751 u8 8) u72 72),Z7836,(R u91 Z970 91)⟩,⟨Z1628,(R Z5468 u36 36),Z1628,Z1628⟩,⟨Z2642,Z6337,Z2642,Z2642⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3670,(R (R Z7199 u10 10) u74 74),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1135,(R (R Z4850 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u101 Z1940 101),Z5660,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2832,Z6678,Z2832,Z2832⟩⟩,⟨⟨Z670,(R (R Z3978 u8 8) u72 72),Z7339,Z670⟩,⟨Z1344,(R Z5018 u36 36),Z1344,Z1344⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5846,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6797,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z787,Z4410,Z7510,Z787⟩,⟨Z1508,Z5335,Z1508,Z1508⟩,⟨Z2424,Z6126,Z2424,Z2424⟩,⟨Z3260,Z6929,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3522,Z7089,(R u65 Z62 65)⟩,⟨Z1012,(R (R Z4777 u8 8) u72 72),Z1012,Z1012⟩,⟨Z1657,Z5496,Z1657,Z1657⟩,⟨(R u120 Z2680 120),Z6390,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R Z347 u72 72),Z3757,(R (R Z7234 u10 10) u74 74),(R Z347 u72 72)⟩,⟨(R u21 Z1164 21),(R (R Z4868 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1998 101),Z5719,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6715,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨Z705,(R (R Z4014 u8 8) u72 72),Z7394,Z705⟩,⟨(R u91 Z1387 91),Z5056,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2317 101),Z5970,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3103 u108 108),Z6851,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z815,Z4550,Z7558,Z815⟩,⟨Z1528,Z5371,Z1528,Z1528⟩,⟨(R u44 Z2448 44),(R (R Z6190 u10 10) u74 74),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R Z3290 u56 56),Z6953,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,Z7142,(R u65 Z118 65)⟩,⟨Z1040,(R (R Z4798 u8 8) u72 72),Z1040,Z1040⟩,⟨Z1813,Z5536,Z1813,Z1813⟩,⟨(R u37 Z2712 37),Z6480,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u91 Z555 91),Z3821,(R (R Z7264 u10 10) u74 74),(R u91 Z555 91)⟩,⟨Z1206,(R (R Z4891 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u121 Z2109 121),(R Z5760 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2934 121),Z6742,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z732,(R Z4084 u36 36),Z7431,Z732⟩,⟨(R u27 Z1404 27),Z5158,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2358,Z6026,Z2358,Z2358⟩,⟨Z3167,Z6881,Z3167,Z3167⟩⟩,⟨⟨Z883,Z4656,Z7675,Z883⟩,⟨Z1547,Z5405,Z1547,Z1547⟩,⟨(R u121 Z2516 121),(R (R Z6230 u10 10) u74 74),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3309,Z6989,Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z177,Z3633,(R (R Z7176 u10 10) u74 74),Z177⟩,⟨(R u21 Z1103 21),(R (R Z4819 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1892 101),Z5574,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2781 120),Z6587,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z621,Z3866,Z7295,Z621⟩,⟨(R u120 Z1245 120),Z4960,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2214,Z5795,Z2214,Z2214⟩,⟨(R u57 Z2952 57),(R (R Z6762 u10 10) u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z764,Z4246,Z7477,Z764⟩,⟨Z1470,(R Z5270 u36 36),Z1470,Z1470⟩,⟨Z2382,Z6082,Z2382,Z2382⟩,⟨Z3204,(R (R Z6906 u10 10) u74 74),Z3204,Z3204⟩⟩,⟨⟨Z926,(R (R Z4733 u8 8) u72 72),Z7782,Z926⟩,⟨(R u91 Z1585 91),Z5440,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2585,Z6282,Z2585,Z2585⟩,⟨Z3375,Z7030,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3384,Z7035,(R u1 Z9 1)⟩,⟨Z931,(R (R Z4738 u8 8) u72 72),Z7787,Z931⟩,⟨(R u91 Z1596 91),Z5447,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2592 u98 98),Z6289,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R Z188 u72 72),Z3642,(R (R Z7184 u10 10) u74 74),(R Z188 u72 72)⟩,⟨Z1108,(R (R Z4826 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u101 Z1897 101),Z5584,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 Z2793 120),Z6598,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R Z643 u5 5),Z3876,Z7306,(R Z643 u5 5)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4993,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2224 44),Z5806,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2973 121),Z6775,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z772,Z4322,Z7483,Z772⟩,⟨Z1496,(R Z5317 u36 36),Z1496,Z1496⟩,⟨Z2401,Z6094,Z2401,Z2401⟩,⟨Z3210,(R (R Z6914 u10 10) u74 74),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,Z7065,(R u65 Z31 65)⟩,⟨(R u91 Z980 91),(R (R Z4759 u8 8) u72 72),Z7841,(R u91 Z980 91)⟩,⟨Z1644,Z5475,Z1644,Z1644⟩,⟨Z2649,Z6344,Z2649,Z2649⟩⟩,⟨⟨(R Z295 u72 72),Z3742,(R (R Z7206 u10 10) u74 74),(R Z295 u72 72)⟩,⟨Z1141,(R (R Z4856 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u37 Z1971 37),Z5677,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2839 120),Z6694,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z679,(R (R Z3992 u8 8) u72 72),Z7365,Z679⟩,⟨(R Z1356 u74 74),Z5026,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2284 37),Z5860,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6805,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4470,Z7520,(R Z798 u8 8)⟩,⟨Z1513,Z5341,Z1513,Z1513⟩,⟨Z2432,Z6162,Z2432,Z2432⟩,⟨Z3267,Z6935,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3547,Z7112,(R u1 Z89 1)⟩,⟨Z1026,(R (R Z4785 u8 8) u72 72),Z1026,Z1026⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z5507,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2687,Z6449,Z2687,Z2687⟩⟩,⟨⟨(R u65 Z443 65),Z3787,(R (R Z7242 u10 10) u74 74),(R u65 Z443 65)⟩,⟨Z1184,(R (R Z4875 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u120 (R u104 Z2049 104) 120),Z5741,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z6725,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨Z713,(R (R Z4024 u8 8) u72 72),Z7402,Z713⟩,⟨(R u91 Z1392 91),Z5100,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2335,Z5986,Z2335,Z2335⟩,⟨(R u57 Z3118 57),Z6870,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z825 u72 72),(R Z4580 u36 36),Z7565,(R Z825 u72 72)⟩,⟨Z1536,(R Z5379 u36 36),Z1536,Z1536⟩,⟨Z2465,(R (R Z6212 u10 10) u74 74),Z2465,Z2465⟩,⟨(R u120 Z3295 120),Z6958,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,Z7162,(R u65 Z130 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u104 Z1851 104),(R Z5544 u36 36),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u101 Z2734 101),Z6489,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u44 Z583 44),Z3830,(R (R Z7282 u10 10) u74 74),(R u44 Z583 44)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4903 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u44 (R u34 Z2131 34) 44),(R Z5769 u36 36),(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨(R u121 Z2939 121),Z6747,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z747,Z4104,Z7441,Z747⟩,⟨(R u91 Z1425 91),Z5175,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2368,Z6038,Z2368,Z2368⟩,⟨Z3180,Z6890,Z3180,Z3180⟩⟩,⟨⟨Z907,Z4670,Z7681,Z907⟩,⟨Z1552,Z5415,Z1552,Z1552⟩,⟨Z2537,Z6238,Z2537,Z2537⟩,⟨Z3322,Z7006,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3390,(R (R Z7039 u10 10) u74 74),(R u65 Z19 65)⟩,⟨Z935,(R (R Z4742 u8 8) u72 72),Z7793,Z935⟩,⟨Z1614,(R Z5454 u36 36),Z1614,Z1614⟩,⟨Z2601,Z6314,Z2601,Z2601⟩⟩,⟨⟨(R Z192 u72 72),Z3649,(R (R Z7188 u10 10) u74 74),(R Z192 u72 72)⟩,⟨Z1112,(R (R Z4836 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u101 Z1902 101),Z5606,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2817,Z6659,Z2817,Z2817⟩⟩,⟨⟨Z648,Z3881,Z7315,Z648⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5003,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2230 44),Z5820,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2977 121),Z6779,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z776,Z4378,Z7487,Z776⟩,⟨Z1501,Z5324,Z1501,Z1501⟩,⟨Z2407,(R (R Z6101 u10 10) u74 74),Z2407,Z2407⟩,⟨Z3234,Z6918,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z35,Z3508,Z7071,Z35⟩,⟨Z995,(R (R Z4766 u8 8) u72 72),Z7846,Z995⟩,⟨Z1649,Z5487,Z1649,Z1649⟩,⟨(R (R Z2668 u36 36) u56 56),Z6354,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨Z300,Z3747,(R (R Z7212 u10 10) u74 74),Z300⟩,⟨(R Z1145 u85 85),(R (R (R Z4860 u8 8) u36 36) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z5708 u36 36),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2845,Z6704,Z2845,Z2845⟩⟩,⟨⟨Z686,(R (R Z4000 u8 8) u72 72),Z7384,Z686⟩,⟨(R u91 Z1378 91),Z5033,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2291 37),Z5910,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u44 Z3069 44),Z6825,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z803 u8 8),Z4520,Z7537,(R Z803 u8 8)⟩,⟨Z1517,Z5354,Z1517,Z1517⟩,⟨(R u44 Z2436 44),(R (R Z6177 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3274,Z6942,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,Z7116,(R u1 Z100 1)⟩,⟨Z1031,(R (R Z4790 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1765,Z5518,Z1765,Z1765⟩,⟨(R u120 Z2692 120),Z6469,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u27 Z524 27),Z3811,(R (R Z7246 u10 10) u74 74),(R u27 Z524 27)⟩,⟨(R Z1196 u85 85),(R (R Z4881 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u57 Z2067 57),Z5752,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 (R u104 Z2905 104) 120),Z6729,(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4038 u8 8) u72 72),Z7408,(R Z720 u74 74)⟩,⟨(R u27 Z1397 27),Z5127,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2345,Z6007,Z2345,Z2345⟩,⟨(R u121 Z3138 121),Z6874,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z830,Z4600,Z7654,Z830⟩,⟨Z1540,Z5387,Z1540,Z1540⟩,⟨(R u104 Z2475 104),(R (R Z6220 u10 10) u74 74),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3302,Z6977,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3613,Z7168,(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 Z1096 21),(R (R Z4807 u8 8) u72 72),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1879 37),(R Z5549 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2771,Z6518,Z2771,Z2771⟩⟩,⟨⟨(R Z612 u74 74),Z3841,(R (R Z7286 u10 10) u74 74),(R Z612 u74 74)⟩,⟨(R u120 Z1231 120),Z4937,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z5776 u36 36),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2943 121),(R (R Z6752 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z754,Z4146,Z7457,Z754⟩,⟨(R u91 Z1429 91),Z5201,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2375,Z6054,Z2375,Z2375⟩,⟨Z3194,Z6897,Z3194,Z3194⟩⟩,⟨⟨Z914,Z4700,Z7699,Z914⟩,⟨(R u27 Z1560 27),Z5424,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2554,Z6258,Z2554,Z2554⟩,⟨Z3351,Z7023,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3449,(R (R Z7047 u10 10) u74 74),(R u65 Z23 65)⟩,⟨(R u27 Z954 27),(R (R Z4748 u8 8) u72 72),Z7833,(R u27 Z954 27)⟩,⟨Z1623,Z5462,Z1623,Z1623⟩,⟨Z2626,Z6328,Z2626,Z2626⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3665,(R (R Z7196 u10 10) u74 74),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1132,(R (R Z4846 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5641,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R Z2829 u56 56),Z6674,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z666,Z3891,Z7334,Z666⟩,⟨Z1329,(R Z5013 u36 36),Z1329,Z1329⟩,⟨(R u44 Z2239 44),Z5841,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2981 121),Z6792,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z781,Z4396,Z7506,Z781⟩,⟨Z1505,Z5329,Z1505,Z1505⟩,⟨Z2415,Z6112,Z2415,Z2415⟩,⟨Z3257,Z6926,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,Z7083,(R u1 Z41 1)⟩,⟨Z1008,(R (R (R Z4774 u8 8) u36 36) u72 72),Z7851,Z1008⟩,⟨Z1654,Z5492,Z1654,Z1654⟩,⟨(R u120 Z2674 120),Z6368,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3753,(R (R Z7229 u10 10) u74 74),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1151 21),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1995 101),(R Z5714 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2889 120),Z6712,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z699,(R (R Z4008 u8 8) u72 72),Z7389,Z699⟩,⟨(R u91 Z1383 91),Z5040,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2311 101),(R (R Z5961 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3100,Z6833,Z3100,Z3100⟩⟩,⟨⟨Z809,Z4544,Z7555,Z809⟩,⟨Z1523,Z5366,Z1523,Z1523⟩,⟨(R u44 Z2442 44),(R (R Z6187 u10 10) u74 74),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3283,Z6947,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3570,Z7126,(R u65 Z115 65)⟩,⟨Z1037,(R (R Z4794 u8 8) u72 72),Z1037,Z1037⟩,⟨Z1800,Z5529,Z1800,Z1800⟩,⟨(R u37 Z2703 37),Z6477,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z548 91),Z3817,(R (R Z7261 u10 10) u74 74),(R u91 Z548 91)⟩,⟨(R Z1200 u85 85),(R (R Z4887 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2100 121),(R Z5756 u36 36),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2931 121),Z6734,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z724,(R (R Z4046 u8 8) u72 72),Z7428,Z724⟩,⟨(R u27 Z1401 27),(R Z5138 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2353 u38 38),Z6018,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3149 121),Z6878,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4632,Z7658,(R u65 Z859 65)⟩,⟨Z1544,Z5400,Z1544,Z1544⟩,⟨(R Z2484 u108 108),(R (R Z6225 u10 10) u74 74),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3306,Z6983,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3619,Z7172,(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 Z1100 21),(R (R Z4815 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1889 101),Z5570,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2778 u38 38),Z6579,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z616 u108 108),Z3860,(R (R Z7290 u10 10) u74 74),(R Z616 u108 108)⟩,⟨Z1238,Z4957,Z1238,Z1238⟩,⟨(R u44 Z2171 44),Z5790,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u57 Z2947 57),(R (R Z6759 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z759,Z4210,Z7474,Z759⟩,⟨(R u21 Z1455 21),Z5234,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2379,Z6068,Z2379,Z2379⟩,⟨Z3201,(R (R Z6902 u10 10) u74 74),Z3201,Z3201⟩⟩,⟨⟨Z922,Z4726,Z7721,Z922⟩,⟨(R u27 Z1572 27),Z5431,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2563,Z6276,Z2563,Z2563⟩,⟨Z3359,Z7027,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3465,(R (R Z7051 u10 10) u74 74),(R u65 Z27 65)⟩,⟨(R u91 Z971 91),(R (R Z4752 u8 8) u72 72),Z7837,(R u91 Z971 91)⟩,⟨Z1629,(R Z5470 u36 36),Z1629,Z1629⟩,⟨Z2644,Z6338,Z2644,Z2644⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3697,(R (R Z7200 u10 10) u74 74),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1137,(R (R Z4851 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u101 Z1941 101),Z5661,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2833 120),Z6680,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z671,(R (R Z3980 u8 8) u72 72),Z7340,Z671⟩,⟨Z1346,(R Z5020 u36 36),Z1346,Z1346⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5850,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6800,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z789,Z4412,Z7513,Z789⟩,⟨Z1509,Z5337,Z1509,Z1509⟩,⟨Z2427,Z6134,Z2427,Z2427⟩,⟨Z3262,Z6930,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3524,Z7091,(R u65 Z64 65)⟩,⟨Z1013,(R (R Z4781 u8 8) u72 72),Z1013,Z1013⟩,⟨Z1658,Z5497,Z1658,Z1658⟩,⟨Z2681,Z6394,Z2681,Z2681⟩⟩,⟨⟨(R Z348 u72 72),Z3763,(R (R Z7235 u10 10) u74 74),(R Z348 u72 72)⟩,⟨Z1167,(R (R Z4869 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u101 Z1999 101),Z5732,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2896 120),Z6717,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z706,(R (R Z4016 u8 8) u72 72),Z7395,Z706⟩,⟨(R u91 Z1388 91),Z5079,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2320 101),Z5973,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3106 57),Z6852,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z816,Z4552,Z7559,Z816⟩,⟨Z1529,Z5372,Z1529,Z1529⟩,⟨Z2451,(R (R Z6192 u10 10) u74 74),Z2451,Z2451⟩,⟨Z3291,Z6954,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3577,Z7158,(R u65 Z125 65)⟩,⟨Z1041,(R (R Z4799 u8 8) u72 72),Z1041,Z1041⟩,⟨Z1814,Z5537,Z1814,Z1814⟩,⟨(R u37 Z2714 37),Z6482,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z557 91),Z3822,(R (R Z7278 u10 10) u74 74),(R u91 Z557 91)⟩,⟨Z1212,(R (R Z4893 u8 8) u72 72),Z1212,Z1212⟩,⟨Z2117,(R Z5761 u36 36),Z2117,Z2117⟩,⟨(R u121 Z2935 121),Z6743,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z733,Z4088,Z7432,Z733⟩,⟨(R u91 Z1421 91),Z5159,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2359,Z6028,Z2359,Z2359⟩,⟨Z3172,Z6882,Z3172,Z3172⟩⟩,⟨⟨Z896,Z4662,Z7676,Z896⟩,⟨Z1548,Z5407,Z1548,Z1548⟩,⟨(R u121 Z2519 121),(R (R Z6231 u10 10) u74 74),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u120 Z3310 120),Z6990,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨Z181,Z3635,(R (R Z7177 u10 10) u74 74),Z181⟩,⟨(R u21 Z1104 21),(R (R Z4820 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1893 101),Z5576,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2783 120),Z6588,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z637,Z3868,Z7296,Z637⟩,⟨(R Z1248 u72 72),Z4963,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2217 u108 108),Z5796,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2953 57),(R (R Z6763 u10 10) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z765,Z4250,Z7478,Z765⟩,⟨Z1476,(R Z5274 u36 36),Z1476,Z1476⟩,⟨Z2385,Z6084,Z2385,Z2385⟩,⟨Z3205,(R (R Z6908 u10 10) u74 74),Z3205,Z3205⟩⟩,⟨⟨Z927,(R (R Z4734 u8 8) u72 72),Z7783,Z927⟩,⟨(R u91 Z1586 91),Z5441,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2588 u98 98),Z6284,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3376,Z7031,Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40217 ok40217)
