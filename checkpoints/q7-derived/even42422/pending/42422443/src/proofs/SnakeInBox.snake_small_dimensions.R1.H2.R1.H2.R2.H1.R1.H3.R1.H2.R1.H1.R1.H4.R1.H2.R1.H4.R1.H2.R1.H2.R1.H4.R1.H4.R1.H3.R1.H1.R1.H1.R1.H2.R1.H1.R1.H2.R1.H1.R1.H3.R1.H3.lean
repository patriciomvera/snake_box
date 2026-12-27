import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s41111 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224686273) (lf 1802332) (lf 57349)) (node (lf 15369347205) (lf 954848892238331932) (lf 15369347205) (lf 15369347205)) (node (lf 141300197744829) (lf 138551887888456) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876069) (lf 8781713103371979554824) (lf 1876069) (lf 1876069))) (node (node (lf 9740205152082650513412) (lf 3424565) (lf 8191246178216592326704) (lf 9740205152082650513412)) (node (lf 15906218125) (lf 954858787842981934) (lf 15906218125) (lf 15906218125)) (node (lf 14027399365) (lf 8855392004271011168284) (lf 14027399365) (lf 14027399365)) (node (lf 139104127590605) (lf 9445615748240659480588) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 3342687) (lf 120959567364166) (lf 1237015)) (node (lf 103916265447573) (lf 1117002671837872200) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327672045637) (lf 9298023803242437673012) (lf 64327672045637) (lf 64327672045637)) (node (lf 958547) (lf 8117459183229922230286) (lf 958547) (lf 958547))) (node (node (lf 846764701413179532) (lf 11678081070) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 68723839311901) (lf 105563585773596) (lf 68723839311901) (lf 68723839311901)) (node (lf 14967087323) (lf 81372987424776) (lf 14967087323) (lf 14967087323)) (node (lf 70926889361469) (lf 8707754996888236507156) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1204359) (lf 3383707) (lf 8707655924293503942688) (lf 1204359)) (node (lf 15503532199) (lf 900806796221415454) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595545760) (lf 8855139800492854706200) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1612349146651181094) (lf 6493920523659648335884) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 147337511018500) (lf 3350935) (lf 130853695766576) (lf 147337511018500)) (node (lf 97318524477583) (lf 954862086377865268) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794187) (lf 9372062967922403770396) (lf 1794187) (lf 1794187)) (node (lf 69826572574767) (lf 9445723834631716569100) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 18143619768329) (lf 3260781) (lf 122059750096976) (lf 18143619768329)) (node (lf 104465954029718) (lf 1144030866671910996) (lf 104465954029718) (lf 104465954029718)) (node (lf 16443416773) (lf 9150666030031676768320) (lf 16443416773) (lf 16443416773)) (node (lf 8389566565) (lf 129751902421006) (lf 8389566565) (lf 8389566565))) (node (node (lf 122608365609119) (lf 15302418532) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021021) (lf 131951999451166) (lf 139100906021021) (lf 139100906021021)) (node (lf 16980353243) (lf 7231844327605877866504) (lf 16980353243) (lf 16980353243)) (node (lf 139104664527037) (lf 9445732846229017837588) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630683653) (lf 3326223) (lf 8191246169420499304480) (lf 4630683653)) (node (lf 11342766217) (lf 810740301231980584) (lf 11342766217) (lf 11342766217)) (node (lf 11953940559313576148996) (lf 6641602571436743295004) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8255299691) (lf 122055186694156) (lf 8255299691) (lf 8255299691))) (node (node (lf 95668115988618) (lf 3162443) (lf 8117459212916736180292) (lf 95668115988618)) (node (lf 62125695688749) (lf 954865384912748602) (lf 62125695688749) (lf 62125695688749)) (node (lf 5436465167) (lf 8855274917277769089064) (lf 5436465167) (lf 5436465167)) (node (lf 1144046262788374702) (lf 81373390077966) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 101715631349909) (lf 3375481) (lf 129757271130206) (lf 101715631349909)) (node (lf 12953526425) (lf 1144039659006836836) (lf 12953526425) (lf 12953526425)) (node (lf 14967038103) (lf 9298276032309361573990) (lf 14967038103) (lf 14967038103)) (node (lf 9298276040562678857908) (lf 140747421515796) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1297071879269629980) (lf 878296495538143256) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1564735) (lf 117659287601196) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 7231970428395444469768) (lf 14967038111) (lf 14967038111)) (node (lf 140204578824415) (lf 114361021104176) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1543626759) (lf 3326241) (lf 129753110380576) (lf 1543626759)) (node (lf 4094009357) (lf 1144021519011135528) (lf 4094009357) (lf 4094009357)) (node (lf 963880284776317062) (lf 6862999529118679597084) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13429788193594314408036) (lf 7674638245168773726220) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 83418980732527781374738436) (lf 3359063) (lf 9445723865418042146884) (lf 83418980732527781374738436)) (node (lf 106114751766697) (lf 1035933476740448320) (lf 106114751766697) (lf 106114751766697)) (node (lf 16174948553) (lf 9297996777246626889772) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363565) (lf 7305703364793423233038) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 51131384602653) (lf 3383707) (lf 51131384602653) (lf 51131384602653)) (node (lf 1548349) (lf 1144052856904466556) (lf 1548349) (lf 1548349)) (node (lf 2040021) (lf 8190984947447971807240) (lf 2040021) (lf 2040021)) (node (lf 16980599019) (lf 9445525680646158417940) (lf 16980599019) (lf 16980599019))) (node (node (lf 1368227) (lf 1116976279800709144) (lf 1368227) (lf 1368227)) (node (lf 12819325087) (lf 109963645616186) (lf 12819325087) (lf 12819325087)) (node (lf 1810641) (lf 8117504215927661133832) (lf 1810641) (lf 1810641)) (node (lf 70926889590849) (lf 129755526299716) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 286727) (lf 17249018049) (lf 1818718) (lf 286727)) (node (lf 1026915284316078212) (lf 1026906486276390940) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 106115557171377) (lf 136353669906516) (lf 106115557171377) (lf 106115557171377)) (node (lf 1603340847750594628) (lf 5903597691702104670220) (lf 1603340847750594628) (lf 1603340847750594628))) (node (node (lf 110511187370119) (lf 3359031) (lf 8191291214212866113584) (lf 110511187370119)) (node (lf 3288719399) (lf 1035923581135798318) (lf 3288719399) (lf 3288719399)) (node (lf 936859236700815496) (lf 9298122869240100470812) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9298240007368016167116) (lf 108861046964236) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5838725143) (lf 3424613) (lf 122059079008326) (lf 5838725143)) (node (lf 16443220149) (lf 963886877818667092) (lf 16443220149) (lf 16443220149)) (node (lf 12544308438262509879364) (lf 8855392020763685584954) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056437) (lf 8781541969884674048014) (lf 2056437) (lf 2056437))) (node (node (lf 990895282651824268) (lf 13087703092) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 68723570745373) (lf 125354795368476) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846151899) (lf 103363220307976) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658288700) (lf 8191291198819703324692) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335435) (lf 3326217) (lf 8117414157129253093408) (lf 1335435)) (node (lf 15503581351) (lf 963857191004717086) (lf 15503581351) (lf 15503581351)) (node (lf 565315) (lf 9297870667660967264284) (lf 565315) (lf 565315)) (node (lf 131407143297191) (lf 8117234002149041668108) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918820095354028164) (lf 3522881) (lf 8707746011679214305340) (lf 918820095354028164)) (node (lf 131403519221903) (lf 1026927929504596020) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832771277) (lf 8855392005370522796062) (lf 14832771277) (lf 14832771277)) (node (lf 110620845065368920025317422) (lf 9445732841830971326476) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10330320810210796666888) (lf 3285391) (lf 130855843250256) (lf 10330320810210796666888)) (node (lf 8120639541) (lf 1080981571400237142) (lf 8120639541) (lf 8120639541)) (node (lf 121510330671253) (lf 9372062987713613070400) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852564533) (lf 9445804900524521013262) (lf 7852564533) (lf 7852564533))) (node (node (lf 999887088878010510) (lf 16107044931) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 106115557073053) (lf 105564391079976) (lf 106115557073053) (lf 106115557073053)) (node (lf 139103053717661) (lf 8191075019440519381000) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131196) (lf 8781713109969049321492) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221568645) (lf 3326229) (lf 8191291205416773091360) (lf 13221568645)) (node (lf 12416524425) (lf 900827139132686376) (lf 12416524425) (lf 12416524425)) (node (lf 7822338331541218279556) (lf 8412490002516081475612) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906726115) (lf 140746884644876) (lf 15906726115) (lf 15906726115))) (node (node (lf 14161191059) (lf 3342667) (lf 8781541999571487998020) (lf 14161191059)) (node (lf 35737416605737) (lf 1080971125435793466) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449862223) (lf 8855392010868080934952) (lf 7449862223) (lf 7449862223)) (node (lf 70926084202605) (lf 108861181181966) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 12416393365) (lf 3473785) (lf 9445804944504986124382) (lf 12416393365)) (node (lf 16711622809) (lf 1117019160754192486) (lf 16711622809) (lf 16711622809)) (node (lf 122609976533143) (lf 9372081028500401651824) (lf 122609976533143) (lf 122609976533143)) (node (lf 206716307144760) (lf 7674566191972782178324) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 10805829789) (lf 878300893584719896) (lf 10805829789) (lf 10805829789)) (node (lf 8523358271) (lf 138550008840236) (lf 8523358271) (lf 8523358271)) (node (lf 140202699579551) (lf 7674728314962298044424) (lf 140202699579551) (lf 140202699579551)) (node (lf 1153061709118554302) (lf 129754184122416) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 11208302727) (lf 3522857) (lf 9445804910420125663264) (lf 11208302727)) (node (lf 59927477755949) (lf 954857688331354156) (lf 59927477755949) (lf 59927477755949)) (node (lf 1646665) (lf 7084387479601361141788) (lf 1646665) (lf 1646665)) (node (lf 13429788193594314358828) (lf 8781442889593360089100) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 117110136283283) (lf 3490135) (lf 9445732872617296904260) (lf 117110136283283)) (node (lf 864788446912544936) (lf 1135014321366990912) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6107603027) (lf 9150539918246993887276) (lf 6107603027) (lf 6107603027)) (node (lf 141303419363505) (lf 8707655914397899292686) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 51131384569869) (lf 3539327) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311931) (lf 105563317338136) (lf 68723839311931) (lf 68723839311931)) (node (lf 16711852185) (lf 78074452492296) (lf 16711852185) (lf 16711852185)) (node (lf 17114816731) (lf 7305793440084505690132) (lf 17114816731) (lf 17114816731))) (node (node (lf 15369314467) (lf 1143997877564981272) (lf 15369314467) (lf 15369314467)) (node (lf 17114325151) (lf 109964048269376) (lf 17114325151) (lf 17114325151)) (node (lf 14832771233) (lf 8191345235418162102280) (lf 14832771233) (lf 14832771233)) (node (lf 141304359002361) (lf 122059079008326) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 548899) (lf 3195139) (lf 1933420) (lf 548899)) (node (lf 1368103) (lf 1116999920441557020) (lf 1368103) (lf 1368103)) (node (lf 141300197728433) (lf 138553766936676) (lf 141300197728433) (lf 141300197728433)) (node (lf 15906676963) (lf 7305550241306580729868) (lf 15906676963) (lf 15906676963))) (node (node (lf 900812293645844612) (lf 3506487) (lf 8191345257408394657840) (lf 900812293645844612)) (node (lf 26941189316623) (lf 1080971124630487086) (lf 26941189316623) (lf 26941189316623)) (node (lf 1486246157188972610) (lf 9371972895929856196636) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9298226494919463764140) (lf 8117504218126684389388) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429659287) (lf 3408231) (lf 129755660517446) (lf 14429659287)) (node (lf 466967) (lf 1035944471856726100) (lf 466967) (lf 466967)) (node (lf 14295916741) (lf 9150620990736868098106) (lf 14295916741) (lf 14295916741)) (node (lf 2056403) (lf 8191345238716696985614) (lf 2056403) (lf 2056403))) (node (node (lf 52229017165839) (lf 13087801408) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187765) (lf 138548935098396) (lf 106115557187765) (lf 106115557187765)) (node (lf 51133398294557) (lf 120955406614536) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224768221) (lf 9445669795834234535956) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1597603) (lf 3260685) (lf 7674728328156437577760) (lf 1597603)) (node (lf 26940786663433) (lf 1080950781316562974) (lf 26940786663433) (lf 26940786663433)) (node (lf 1614019) (lf 7379454319987958022172) (lf 1614019) (lf 1614019)) (node (lf 130857387475110) (lf 9445399575458545303564) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 1171471) (lf 3227973) (lf 114361826410556) (lf 1171471)) (node (lf 1071961176731410598) (lf 1116991672963498036) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15906480325) (lf 9150666011339979096094) (lf 15906480325) (lf 15906480325)) (node (lf 140203907735783) (lf 8781713105571002810380) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10330428900450345582600) (lf 3482023) (lf 122060555403356) (lf 10330428900450345582600)) (node (lf 3825541145) (lf 1144031962425442390) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 9150621005030519259220) (lf 1761367) (lf 1761367)) (node (lf 16712114389) (lf 107762072190996) (lf 16712114389) (lf 16712114389))) (node (node (lf 999903581552427150) (lf 16912572540) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139100905971869) (lf 138549740404776) (lf 139100905971869) (lf 139100905971869)) (node (lf 69825364418591) (lf 9445453616455050592264) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872510601273245884) (lf 108862389141536) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1220741) (lf 3522841) (lf 8191345248612301635616) (lf 1220741)) (node (lf 3959808045) (lf 1026913083346157608) (lf 3959808045) (lf 3959808045)) (node (lf 1630279) (lf 9297933718055750565916) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 7674566187574735667212) (lf 1941613) (lf 1941613))) (node (node (lf 46730922074131) (lf 3260753) (lf 114362363281476) (lf 46730922074131)) (node (lf 11216124826914795126824) (lf 1144021520219095098) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1513271052884099144) (lf 9298275998224501112872) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 70926084202545) (lf 129751902421006) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 12416393353) (lf 3219847) (lf 12416393353) (lf 12416393353)) (node (lf 8254890043) (lf 1135039060579942512) (lf 8254890043) (lf 8254890043)) (node (lf 14430150809) (lf 76974940848136) (lf 14430150809) (lf 14430150809)) (node (lf 2056315) (lf 7231916391796985692180) (lf 2056315) (lf 2056315))) (node (node (lf 106113677893785) (lf 954846693215076376) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228243487) (lf 131953073193006) (lf 4228243487) (lf 4228243487)) (node (lf 17248805085) (lf 8707745983091911983112) (lf 17248805085) (lf 17248805085)) (node (lf 2105473) (lf 120958896275516) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355835527) (lf 3309867) (lf 7674728336952530599984) (lf 13355835527)) (node (lf 12685025453) (lf 1080958477897957420) (lf 12685025453) (lf 12685025453)) (node (lf 44535120437257) (lf 9150422815860589019164) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639781) (lf 103363488743436) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 117110136316053) (lf 3195229) (lf 8781713136357328388164) (lf 117110136316053)) (node (lf 1080969475564880040) (lf 963880280748900424) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14698602707) (lf 8855274920576303972398) (lf 14698602707) (lf 14698602707)) (node (lf 141303419117745) (lf 103363622961166) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 121506840682645) (lf 10470121500) (lf 121506840682645) (lf 121506840682645)) (node (lf 33539064438813) (lf 138548666662936) (lf 33539064438813) (lf 33539064438813)) (node (lf 16711753881) (lf 81372987424776) (lf 16711753881) (lf 16711753881)) (node (lf 9372081034554964132026) (lf 107762072190996) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12148121769) (lf 756690508633669660) (lf 12148121769) (lf 12148121769)) (node (lf 70922862567473) (lf 126456722931776) (lf 70922862567473) (lf 70922862567473)) (node (lf 17248690337) (lf 9445723832432693313544) (lf 17248690337) (lf 17248690337)) (node (lf 141304358969537) (lf 140750776959046) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 7231916398394055458848) (lf 1204357)) (node (lf 6912598055) (lf 783713205909569566) (lf 6912598055) (lf 6912598055)) (node (lf 141300197695649) (lf 139654083887216) (lf 141300197695649) (lf 141300197695649)) (node (lf 16443547845) (lf 8707502790911056789516) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155211) (lf 3440955) (lf 122057602613296) (lf 1155211)) (node (lf 4228243471) (lf 1144021519413788718) (lf 4228243471) (lf 4228243471)) (node (lf 1679499) (lf 9150666010240467468316) (lf 1679499) (lf 1679499)) (node (lf 69826572574827) (lf 9445669791436188024844) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14429708439) (lf 3539303) (lf 9445795924111591833670) (lf 14429708439)) (node (lf 1515671) (lf 1117009265149542484) (lf 1515671) (lf 1515671)) (node (lf 117112149942421) (lf 9372026955618059157562) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389599349) (lf 9445723835731228196878) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521357582479) (lf 14228676692) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399665309) (lf 98966650126366) (lf 103916399665309) (lf 103916399665309)) (node (lf 1567303803656110108) (lf 130851011411976) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 141304224719085) (lf 9445723839029763080212) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409359877) (lf 3211535) (lf 8707745996286051516448) (lf 1409359877)) (node (lf 1333091880732508168) (lf 1144001176099864606) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1613893) (lf 9150341751067296202780) (lf 1613893) (lf 1613893)) (node (lf 7315742819) (lf 107761535320076) (lf 7315742819) (lf 7315742819))) (node (node (lf 1216014783430770703) (lf 3162439) (lf 129754989428796) (lf 1216014783430770703)) (node (lf 1071961176664227982) (lf 1144013270727770164) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15906480269) (lf 7822194198753371848744) (lf 15906480269) (lf 15906480269)) (node (lf 140203773485231) (lf 6936642382528994508814) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88520954929289) (lf 3473779) (lf 129757136912476) (lf 88520954929289)) (node (lf 12416622761) (lf 1080989267981631588) (lf 12416622761) (lf 12416622761)) (node (lf 1540282755446259734) (lf 9298276022413756923988) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 16980549813) (lf 122055723565076) (lf 16980549813) (lf 16980549813))) (node (node (lf 35736342749209) (lf 702645114081869848) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401697948) (lf 102266124582956) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 12913288357382309134366) (lf 8117360100739585015816) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 14093889002893577273406) (lf 129753110380576) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 9445723845626832846880) (lf 1006706695)) (node (lf 1417261) (lf 1080971124227833896) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 8412499009715336232988) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930661) (lf 8707583855704349605900) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 46730922074117) (lf 3391829) (lf 8191345268403510935620) (lf 46730922074117)) (node (lf 132503030849709) (lf 954870336271843392) (lf 132503030849709) (lf 132503030849709)) (node (lf 184725470322760) (lf 7084360466799689891884) (lf 184725470322760) (lf 184725470322760)) (node (lf 62129722499121) (lf 8117288046444081840142) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 33537319477269) (lf 3441021) (lf 33537319477269) (lf 33537319477269)) (node (lf 137451705696443) (lf 1135043458626453624) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711868617) (lf 7231754255613330292744) (lf 16711868617) (lf 16711868617)) (node (lf 8523833435) (lf 8191147083631627206676) (lf 8523833435) (lf 8523833435))) (node (node (lf 864779649745649816) (lf 1026927927625547800) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575599) (lf 109963242962996) (lf 12953575599) (lf 12953575599)) (node (lf 1826977) (lf 8191246156226359771144) (lf 1826977) (lf 1826977)) (node (lf 70927023808625) (lf 114362363281476) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1122313) (lf 3309873) (lf 8707746005082144538672) (lf 1122313)) (node (lf 130304812916909) (lf 878300895061114926) (lf 130304812916909) (lf 130304812916909)) (node (lf 110514274869385) (lf 8855337961075482624028) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823917) (lf 8191237151226128269324) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7822230220957885309074) (lf 3342685) (lf 114362497499206) (lf 7822230220957885309074)) (node (lf 11363716799950966136852) (lf 1035937878545055816) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1744981) (lf 9372080992216517935150) (lf 1744981) (lf 1744981)) (node (lf 1153054011731607728) (lf 107761669537806) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 103914386137229) (lf 11275427880) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738221977629) (lf 94568469331996) (lf 35738221977629) (lf 35738221977629)) (node (lf 6241869907) (lf 7305577260705321746440) (lf 6241869907) (lf 6241869907)) (node (lf 68727732019261) (lf 7674737328758622568468) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 15369412777) (lf 878300893853155356) (lf 15369412777) (lf 15369412777)) (node (lf 96718788228421268288241712) (lf 139650862661696) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15772459235) (lf 9445732839631948070920) (lf 15772459235) (lf 15772459235)) (node (lf 141304224751857) (lf 129756331606096) (lf 141304224751857) (lf 141304224751857)))))) (node (node (node (node (node (lf 286725) (lf 17249050817) (lf 129757136912476) (lf 286725)) (node (lf 15369412741) (lf 954870333855924252) (lf 15369412741) (lf 15369412741)) (node (lf 106115691323553) (lf 139651399532616) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930162520133) (lf 9445804897225986129928) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 9740205152083657170950) (lf 3473717) (lf 108863462883376) (lf 9740205152083657170950)) (node (lf 130304812884109) (lf 954870335063883822) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912455598217) (lf 9150539909450900865052) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127590573) (lf 7674737324360576057356) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1677910035) (lf 3514795) (lf 8707854103567829532742) (lf 1677910035)) (node (lf 12416622741) (lf 1135017070347386952) (lf 12416622741) (lf 12416622741)) (node (lf 51132995510293) (lf 8855301948771138011194) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007715) (lf 8191246159524894654478) (lf 1007715) (lf 1007715))) (node (node (lf 990879889489035404) (lf 11677491246) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 33538661785629) (lf 109961632350236) (lf 33538661785629) (lf 33538661785629)) (node (lf 14832853203) (lf 9445399573259522048008) (lf 14832853203) (lf 14832853203)) (node (lf 68727329366109) (lf 8781541973183208931348) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1335431) (lf 3178761) (lf 8781442900588476366880) (lf 1335431)) (node (lf 11745419427) (lf 900827138461597726) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595480224) (lf 9372026936926361485336) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1612345298024710182) (lf 6936642381429482881036) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 147337511141389) (lf 3375425) (lf 140749300564016) (lf 147337511141389)) (node (lf 131403519221927) (lf 954870335466537012) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925259) (lf 9372080982320913285148) (lf 1925259) (lf 1925259)) (node (lf 69826438324271) (lf 122055186694156) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 18143619751945) (lf 3309933) (lf 8707863116264642429008) (lf 18143619751945)) (node (lf 4362543157) (lf 1026938372113596502) (lf 4362543157) (lf 4362543157)) (node (lf 14295802005) (lf 9298239982621621616704) (lf 14295802005) (lf 14295802005)) (node (lf 8389566549) (lf 130851414065166) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606218043535) (lf 15436177510) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557138605) (lf 94569274638376) (lf 106115557138605) (lf 106115557138605)) (node (lf 16980353237) (lf 7305631303900850290696) (lf 16980353237) (lf 16980353237)) (node (lf 139104664395965) (lf 129752305074196) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9463472261) (lf 3195157) (lf 108862389141536) (lf 9463472261)) (node (lf 97318121824393) (lf 837761898996252712) (lf 97318121824393) (lf 97318121824393)) (node (lf 11953940565910645915652) (lf 6862963500321660567580) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 909419) (lf 1146892) (lf 909419) (lf 909419))) (node (node (lf 783713206178758790) (lf 3195211) (lf 8191246189211708604484) (lf 783713206178758790)) (node (lf 35737416622121) (lf 963872584167505978) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989319) (lf 9150422822457658785832) (lf 6375989319) (lf 6375989319)) (node (lf 1144046262788341934) (lf 96766553096206) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10805780629) (lf 3408249) (lf 130856782774366) (lf 10805780629)) (node (lf 16711688377) (lf 1144039662764933220) (lf 16711688377) (lf 16711688377)) (node (lf 14430036119) (lf 9372081023002843512934) (lf 14430036119) (lf 14430036119)) (node (lf 2039929) (lf 6493974571253223391252) (lf 2039929) (lf 2039929))) (node (node (lf 1297071879269629976) (lf 783709907374686232) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 4362592315) (lf 125355869110316) (lf 4362592315) (lf 4362592315)) (node (lf 17114587295) (lf 103363220307976) (lf 17114587295) (lf 17114587295)) (node (lf 140204578824383) (lf 120958090969136) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4764852231) (lf 3375401) (lf 130852622024736) (lf 4764852231)) (node (lf 7315365933) (lf 783720902490964012) (lf 7315365933) (lf 7315365933)) (node (lf 1035937878814244998) (lf 7084360458003596869660) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13429734148749317144620) (lf 8117360102938608271372) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 83418980840616371454885892) (lf 3408215) (lf 122058944790596) (lf 83418980840616371454885892)) (node (lf 132503030833321) (lf 1080971125838446656) (lf 132503030833321) (lf 132503030833321)) (node (lf 131955422757064) (lf 9298023798844391161900) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192107217) (lf 7674638246268285353998) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 33537050976269) (lf 3408255) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026805) (lf 85772107743256) (lf 35738222026805) (lf 35738222026805)) (node (lf 1745049) (lf 76974940848136) (lf 1745049) (lf 1745049)) (node (lf 16980599003) (lf 8117414150532183326740) (lf 16980599003) (lf 16980599003))) (node (node (lf 1859747) (lf 1116999920173121560) (lf 1859747) (lf 1859747)) (node (lf 17114325179) (lf 131953878499386) (lf 17114325179) (lf 17114325179)) (node (lf 2105565) (lf 8191291192222633558024) (lf 2105565) (lf 2105565)) (node (lf 70926889525313) (lf 130855037943876) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 548871) (lf 17248952513) (lf 129757271130206) (lf 548871)) (node (lf 1026919682362589316) (lf 1035913685531148316) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 106115557171361) (lf 138552693194836) (lf 106115557171361) (lf 106115557171361)) (node (lf 1603345245797105732) (lf 6493893502061884063756) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 110512261243017) (lf 3408183) (lf 114361021104176) (lf 110512261243017)) (node (lf 4228259887) (lf 1035935128356700206) (lf 4228259887) (lf 4228259887)) (node (lf 745551) (lf 8855464061865049227292) (lf 745551) (lf 745551)) (node (lf 9298240007368016167084) (lf 8707754992490189996044) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10268893331) (lf 3457381) (lf 8707863110767084290118) (lf 10268893331)) (node (lf 134702859460757) (lf 963886881576763476) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308438262509879316) (lf 9150539925943575281722) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007267) (lf 8117504219226196017166) (lf 2007267) (lf 2007267))) (node (node (lf 8117414157133615890572) (lf 12483387450) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 95509714830349899919622172) (lf 126454307012636) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1126021967399051474) (lf 107761266884616) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 114852675792889672121417788) (lf 114359142055956) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597579) (lf 3178765) (lf 103364830920736) (lf 1597579)) (node (lf 15503515783) (lf 1026907585788018718) (lf 15503515783) (lf 15503515783)) (node (lf 581699) (lf 6346436651858344083484) (lf 581699) (lf 581699)) (node (lf 130857387704518) (lf 8191020978444014092300) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 918828891447050372) (lf 3547567) (lf 8781532987974186729532) (lf 918828891447050372)) (node (lf 131403384938639) (lf 1035926879670681652) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906513101) (lf 9150539910550412492830) (lf 15906513101) (lf 15906513101)) (node (lf 110621361578709332567638062) (lf 129751768203276) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10330428900450345598996) (lf 3309935) (lf 140751448047696) (lf 10330428900450345598996)) (node (lf 4362543145) (lf 1117010364661170262) (lf 4362543145) (lf 4362543145)) (node (lf 134705007206549) (lf 9372081002112122585152) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852433461) (lf 87970862596116) (lf 7852433461) (lf 7852433461))) (node (node (lf 999903581619609750) (lf 16107724912) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 139101174472877) (lf 109962437656616) (lf 139101174472877) (lf 139101174472877)) (node (lf 9298154428528259072156) (lf 87970057289736) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445872513900345000124) (lf 9445804903823055896596) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000375941) (lf 3375385) (lf 114359947362336) (lf 10000375941)) (node (lf 101716705222793) (lf 954855489308098600) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412634141899923931268) (lf 8486276978811053899804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16846266603) (lf 6493974566855176880140) (lf 16846266603) (lf 16846266603))) (node (node (lf 14161207443) (lf 3178833) (lf 9445624786226239815748) (lf 14161207443)) (node (lf 62125695672361) (lf 1116994971498381370) (lf 62125695672361) (lf 62125695672361)) (node (lf 6375989263) (lf 9150539916047970631720) (lf 6375989263) (lf 6375989263)) (node (lf 62129856946257) (lf 114358739402766) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101715631349897) (lf 3506553) (lf 130857722298476) (lf 101715631349897)) (node (lf 9150449853405299277976) (lf 1135033559263707238) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 999917328870719638) (lf 9372081032898448162936) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 206716776947768) (lf 8117288049742616723476) (lf 206716776947768) (lf 206716776947768))) (node (node (lf 106113677910169) (lf 837753102903230488) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341807) (lf 139649520484396) (lf 4228341807) (lf 4228341807)) (node (lf 1144036915530088606) (lf 8117450172732132589576) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 1153061709118423230) (lf 130853695766576) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 13355786375) (lf 3162411) (lf 103365904662576) (lf 13355786375)) (node (lf 59926672416781) (lf 963877534184423468) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120453701) (lf 7822257242551085383708) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057873125) (lf 7231970430594467725324) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 99516339658901) (lf 3539287) (lf 129755526299716) (lf 99516339658901)) (node (lf 8855301943827497320616) (lf 1144019867797536832) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6107619411) (lf 9371900847131911159852) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 8781442890692871716878) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10478164998020239958036) (lf 3309953) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 33539064504365) (lf 109961363914776) (lf 33539064504365) (lf 33539064504365)) (node (lf 2040009) (lf 6493893499862860808200) (lf 2040009) (lf 2040009)) (node (lf 17114816699) (lf 7674728321559367811092) (lf 17114816699) (lf 17114816699))) (node (node (lf 12148121763) (lf 1144021517937393688) (lf 12148121763) (lf 12148121763)) (node (lf 9371810785588751483038) (lf 116561118134336) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 2105553) (lf 120955406614536) (lf 2105553) (lf 2105553)) (node (lf 17249067261) (lf 1622086) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 1949806) (lf 9518817198302440767492)) (node (lf 2751782947) (lf 1134992877333479452) (lf 2751782947) (lf 2751782947)) (node (lf 141300197728417) (lf 138553901154406) (lf 141300197728417) (lf 141300197728417)) (node (lf 134706081079493) (lf 7674485122781442850828) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 7379454317793297612932) (lf 3522871) (lf 120958090969136) (lf 7379454317793297612932)) (node (lf 34637904994319) (lf 1116988374428614702) (lf 34637904994319) (lf 34637904994319)) (node (lf 1679555) (lf 8855473069064303984668) (lf 1679555) (lf 1679555)) (node (lf 9298240007367613317292) (lf 8191291194421656813580) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671546515) (lf 3424615) (lf 130855172161606) (lf 10671546515)) (node (lf 1396149973103722518) (lf 1035944475614822484) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 14295916693) (lf 9298194943326812946490) (lf 14295916693) (lf 14295916693)) (node (lf 1859795) (lf 120955809267726) (lf 1859795) (lf 1859795))) (node (node (lf 52228882882575) (lf 13422911560) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557187757) (lf 139648446742556) (lf 106115557187757) (lf 106115557187757)) (node (lf 68725718605853) (lf 122054918258696) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180253) (lf 120956211920916) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 7158066364012550996100) (lf 3293453) (lf 8117450185926272122912) (lf 7158066364012550996100)) (node (lf 31339370061833) (lf 1080971123556745246) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630403) (lf 7822176177757792567324) (lf 1630403) (lf 1630403)) (node (lf 1071983720075411622) (lf 87970325725196) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1215997190170861574) (lf 3260741) (lf 120958896275516) (lf 1215997190170861574)) (node (lf 1071953480082833550) (lf 1116999922052169780) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 13758931085) (lf 9298239963929923944478) (lf 13758931085) (lf 13758931085)) (node (lf 132507192058031) (lf 9445804899425009385484) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 88520954929301) (lf 3359091) (lf 8707863122861712195676) (lf 88520954929301)) (node (lf 8120639529) (lf 1144031966183538774) (lf 8120639529) (lf 8120639529)) (node (lf 1540282755446358086) (lf 9150666041026793046100) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 16712114357) (lf 108861583835156) (lf 16712114357) (lf 16712114357))) (node (node (lf 1318945) (lf 16913031292) (lf 1318945) (lf 1318945)) (node (lf 139100905906333) (lf 139649252048936) (lf 139100905906333) (lf 139100905906333)) (node (lf 12913288357382577635406) (lf 7231916385199915925512) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 2089087) (lf 114359947362336) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221666949) (lf 3490077) (lf 120957017227296) (lf 13221666949)) (node (lf 1342130966160048162) (lf 1026927928699289640) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 56630687899719) (lf 9371720694350722990108) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129722712165) (lf 8117288045344570212364) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 46731190509587) (lf 3293521) (lf 8707800059272789360708) (lf 46731190509587)) (node (lf 11216124835161333678124) (lf 900825487919087680) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 184723389923400) (lf 9372062974519473537064) (lf 184723389923400) (lf 184723389923400)) (node (lf 62129856716849) (lf 130851414065166) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6789122479188201341064) (lf 3375485) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1414197357364871227) (lf 1144046256076603504) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1761481) (lf 5903588682303826657288) (lf 1761481) (lf 1761481)) (node (lf 8523849851) (lf 7305703368091958116372) (lf 8523849851) (lf 8523849851))) (node (node (lf 10805813401) (lf 954870333587488792) (lf 10805813401) (lf 10805813401)) (node (lf 8523341871) (lf 138550143057966) (lf 8523341871) (lf 8523341871)) (node (lf 14967087265) (lf 8781532959386884407304) (lf 14967087265) (lf 14967087265)) (node (lf 70927023841401) (lf 1540156) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13355901063) (lf 3457325) (lf 8117450194722365145136) (lf 13355901063)) (node (lf 11879686285) (lf 1080958476085649452) (lf 11879686285) (lf 11879686285)) (node (lf 1477224663142154308) (lf 9297996768450533867548) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 139104127639725) (lf 7305793435686459179020) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136348821) (lf 3244381) (lf 9445804930211334963268) (lf 117110136348821)) (node (lf 1080969475564863656) (lf 963880284506996808) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14430134419) (lf 9297996778346138517550) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837136) (lf 7305793436785970806798) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 103914654638221) (lf 13087506460) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860077) (lf 139648178307096) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117010369560772760) (lf 5903624711100845686792) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2072701) (lf 8707745989688981749780) (lf 2072701) (lf 2072701))) (node (node (lf 11611218053) (lf 774704907143184412) (lf 11611218053) (lf 11611218053)) (node (lf 70922862567457) (lf 131954281152576) (lf 70922862567457) (lf 70922862567457)) (node (lf 1153043565163184288) (lf 122054918258696) (lf 1153043565163184288) (lf 1153043565163184288)) (node (lf 17249067249) (lf 120960238452816) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 7305703374689027883040) (lf 1335429)) (node (lf 11342766243) (lf 810734803673841694) (lf 11342766243) (lf 11342766243)) (node (lf 141300197630113) (lf 138555109113976) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099008066820260036) (lf 9445372553860781031436) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1171595) (lf 3506491) (lf 8707863098672456384560) (lf 1171595)) (node (lf 7449468943) (lf 864790093830291508) (lf 7449468943) (lf 7449468943)) (node (lf 1794243) (lf 9298239962830412316700) (lf 1794243) (lf 1794243)) (node (lf 62129856929839) (lf 8191345237617185357836) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14429642887) (lf 3178861) (lf 120960238452816) (lf 14429642887)) (node (lf 1564839) (lf 1117009268907638868) (lf 1564839) (lf 1564839)) (node (lf 14832804037) (lf 9298276008120105762874) (lf 14832804037) (lf 14832804037)) (node (lf 8121131109) (lf 122055320911886) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606352326807) (lf 14362435670) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021045) (lf 105563719991326) (lf 139100906021045) (lf 139100906021045)) (node (lf 1567320846287716380) (lf 140746616209416) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 141304224653533) (lf 122055723565076) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630585349) (lf 3244303) (lf 8781532972581023940640) (lf 4630585349)) (node (lf 1333096278779019272) (lf 1144021518340046878) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 55531042054213) (lf 9297915703657241051164) (lf 55531042054213) (lf 55531042054213)) (node (lf 8255283307) (lf 108861046964236) (lf 8255283307) (lf 8255283307))) (node (node (lf 9961593105864873598982) (lf 3211591) (lf 130854501072956) (lf 9961593105864873598982)) (node (lf 1450033) (lf 1144021519816441908) (lf 1450033) (lf 1450033)) (node (lf 5436465223) (lf 7822203205952626606120) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452463) (lf 7231790287708884205582) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10805780631) (lf 3506547) (lf 130856648556636) (lf 10805780631)) (node (lf 12416622745) (lf 1117018061242564708) (lf 12416622745) (lf 12416622745)) (node (lf 14967038163) (lf 9372062998708729348180) (lf 14967038163) (lf 14967038163)) (node (lf 16443547861) (lf 1212436) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342732825) (lf 878287699444989976) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808194401632412) (lf 105564659515436) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 17114587355) (lf 8191147077034557440008) (lf 17114587355) (lf 17114587355)) (node (lf 141304358985967) (lf 140748226822176) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1543577607) (lf 3178785) (lf 122056528871456) (lf 1543577607)) (node (lf 4094042157) (lf 1134999474403246120) (lf 4094042157) (lf 4094042157)) (node (lf 127007083520135) (lf 9150368772665060474908) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129722662957) (lf 9445453618654073847820) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 46732801155093) (lf 3473749) (lf 120959433146436) (lf 46732801155093)) (node (lf 106114751783081) (lf 963875882702389312) (lf 106114751783081) (lf 106114751783081)) (node (lf 14027432137) (lf 9297969755648862617644) (lf 14027432137) (lf 14027432137)) (node (lf 70926083956785) (lf 8191075022739054264334) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 51129505521685) (lf 3473789) (lf 51129505521685) (lf 51129505521685)) (node (lf 137451705696443) (lf 1144050654123114616) (lf 137451705696443) (lf 137451705696443)) (node (lf 14430052505) (lf 7305541231908302716936) (lf 14430052505) (lf 14430052505)) (node (lf 8523833403) (lf 96766955749396) (lf 8523833403) (lf 8523833403))) (node (node (lf 1335331) (lf 1035911486507892760) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 131953475846196) (lf 12953575583) (lf 12953575583)) (node (lf 17248805073) (lf 108860778528776) (lf 17248805073) (lf 17248805073)) (node (lf 70927023808577) (lf 120959433146436) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 40134926082057) (lf 3326257) (lf 8781532981377116962864) (lf 40134926082057)) (node (lf 130304007577741) (lf 837765197531136046) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399367) (lf 9150485866255372320796) (lf 14027399367) (lf 14027399367)) (node (lf 139104396091597) (lf 107761535320076) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7822230218758660702340) (lf 3162463) (lf 8707800060372300988486) (lf 7822230218758660702340)) (node (lf 1387172460663054356) (lf 1080973871060746312) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 51132995625029) (lf 7084387492795500675124) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011597390000) (lf 8707745986390446866446) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 121506572181645) (lf 13087604776) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311925) (lf 95667980976156) (lf 68723839311925) (lf 68723839311925)) (node (lf 8255152219) (lf 7674512142180183867400) (lf 8255152219) (lf 8255152219)) (node (lf 70926889558077) (lf 8117459186528457113620) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 15369314437) (lf 837755301926486044) (lf 15369314437) (lf 15369314437)) (node (lf 96718788228421268288241696) (lf 126457259802696) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15772475619) (lf 129751499767816) (lf 15772475619) (lf 15772475619)) (node (lf 17249050873) (lf 130855843250256) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 548869) (lf 17249018097) (lf 130856648556636) (lf 548869)) (node (lf 810742502202294404) (lf 963856091493089308) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 141300197744817) (lf 125358553464916) (lf 141300197744817) (lf 141300197744817)) (node (lf 64328745918533) (lf 5460875833932270125068) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 9740205152083657170948) (lf 3506485) (lf 8781541988576371720240) (lf 9740205152083657170948)) (node (lf 1062952877965025420) (lf 963865987097739310) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 13490495625) (lf 9298113862040845713436) (lf 13490495625) (lf 13490495625)) (node (lf 130307497500845) (lf 8117459182130410602508) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080579607) (lf 3375461) (lf 8781641079862801956934) (lf 2080579607)) (node (lf 16443187381) (lf 1144024265844047944) (lf 16443187381) (lf 16443187381)) (node (lf 64327672045589) (lf 9298023806540972556346) (lf 64327672045589) (lf 64327672045589)) (node (lf 811091) (lf 108861181181966) (lf 811091) (lf 811091))) (node (node (lf 990895282853224596) (lf 13087653934) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 68723570810925) (lf 116558702215196) (lf 68723570810925) (lf 68723570810925)) (node (lf 16846135515) (lf 87970057289736) (lf 16846135515) (lf 16846135515)) (node (lf 68726792364093) (lf 9445624759837960749076) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1597575) (lf 3211529) (lf 7231970441589584003104) (lf 1597575)) (node (lf 15503515811) (lf 954849991749959710) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933327044768) (lf 7084261378811794538524) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1612349146650951718) (lf 7231790286609372577804) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 1206988891270258692) (lf 3408193) (lf 7305793462074738245692) (lf 1206988891270258692)) (node (lf 105015240155279) (lf 963869285632622644) (lf 105015240155279) (lf 105015240155279)) (node (lf 1053962173263921290) (lf 7822194193255813709854) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 69826438291503) (lf 8707863078881247084556) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 31337759285257) (lf 3342701) (lf 8781650092559614853200) (lf 31337759285257)) (node (lf 3825639465) (lf 1026938375871692886) (lf 3825639465) (lf 3825639465)) (node (lf 16443416725) (lf 9372026958916594040896) (lf 16443416725) (lf 16443416725)) (node (lf 8389566517) (lf 140747018862606) (lf 8389566517) (lf 8389566517))) (node (node (lf 122608365592719) (lf 15436636262) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557138589) (lf 95668786282536) (lf 106115557138589) (lf 106115557138589)) (node (lf 16980353229) (lf 7674566185375712411656) (lf 16980353229) (lf 16980353229)) (node (lf 139104127525053) (lf 130851816718356) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 10000343173) (lf 3227925) (lf 8781541979780278698016) (lf 10000343173)) (node (lf 12416589993) (lf 864783496760524840) (lf 12416589993) (lf 12416589993)) (node (lf 125908377215173) (lf 7084324429206577840156) (lf 125908377215173) (lf 125908377215173)) (node (lf 1007723) (lf 129751768203276) (lf 1007723) (lf 1007723))) (node (node (lf 1204243) (lf 3260747) (lf 108864805060676) (lf 1204243)) (node (lf 62125695688745) (lf 1035930178205564986) (lf 62125695688745) (lf 62125695688745)) (node (lf 7449731143) (lf 9297996775047603634216) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712696983726) (lf 103363622961166) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 101715094446217) (lf 3424633) (lf 140752387571806) (lf 101715094446217)) (node (lf 12416524441) (lf 1080990363735162982) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631495) (lf 9298276037806919712880) (lf 122609976631495) (lf 122609976631495)) (node (lf 206716776947828) (lf 6936696429023057936404) (lf 206716776947828) (lf 206716776947828))) (node (node (lf 1297071879269613592) (lf 878297595049787416) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 4362592303) (lf 131952938975276) (lf 4362592303) (lf 4362592303)) (node (lf 140202699612375) (lf 8781496930589865377800) (lf 140202699612375) (lf 140202699612375)) (node (lf 140203773386943) (lf 122057602613296) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 9597689991) (lf 3408169) (lf 140748226822176) (lf 9597689991)) (node (lf 7315234829) (lf 864785695783780396) (lf 7315234829) (lf 7315234829)) (node (lf 8486466154191170060422) (lf 9150395794262824747036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788193594314407980) (lf 96766418878476) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 99516071190675) (lf 3424599) (lf 8707863109667572662340) (lf 99516071190675)) (node (lf 132504104607917) (lf 1116998270033264704) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 9150485875051465343020) (lf 1728595) (lf 1728595)) (node (lf 132507192107185) (lf 8117360104038119899150) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 51129237020685) (lf 3441023) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026797) (lf 94568200896536) (lf 35738222026797) (lf 35738222026797)) (node (lf 16711852233) (lf 8781280757807751200776) (lf 16711852233) (lf 16711852233)) (node (lf 16980598971) (lf 103364025614356) (lf 16980598971) (lf 16980598971))) (node (node (lf 11611218083) (lf 1134990678310223896) (lf 11611218083) (lf 11611218083)) (node (lf 12819226783) (lf 136351925076026) (lf 12819226783) (lf 12819226783)) (node (lf 1810593) (lf 114358336749576) (lf 1810593) (lf 1810593)) (node (lf 70926621089857) (lf 140750642741316) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 286739) (lf 9482770506747171700928) (lf 130856782774366) (lf 286739)) (node (lf 1026919682631024772) (lf 1080949681804935196) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 141300197728441) (lf 131955757547606) (lf 141300197728441) (lf 141300197728441)) (node (lf 1603345246266892356) (lf 6936615359831718608908) (lf 1603345246266892356) (lf 1603345246266892356))) (node (node (lf 756688309476966532) (lf 3424567) (lf 8707800048277673082928) (lf 756688309476966532)) (node (lf 3288719375) (lf 1080959577409585198) (lf 3288719375) (lf 3288719375)) (node (lf 876623) (lf 9150611967044938924060) (lf 876623) (lf 876623)) (node (lf 8855504637150434525356) (lf 8781541968785162420236) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671562903) (lf 3539301) (lf 8781650087062056714310) (lf 10671562903)) (node (lf 16443154581) (lf 1026937272601968724) (lf 16443154581) (lf 16443154581)) (node (lf 12544308434414017740820) (lf 9298113878533520130106) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007251) (lf 114358739402766) (lf 2007251) (lf 2007251))) (node (node (lf 1302559) (lf 13087752250) (lf 1302559) (lf 1302559)) (node (lf 95509714816837451367415836) (lf 131951865233436) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1810525) (lf 108860778528776) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 8707800032884510294036) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1335443) (lf 3195149) (lf 8781496943784004911136) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1026927928028200990) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 680003) (lf 6420223628153316507676) (lf 680003) (lf 680003)) (node (lf 130857387704486) (lf 81373255860236) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 918828892453707914) (lf 3178821) (lf 8117459208518689669180) (lf 918828892453707914)) (node (lf 131404458745999) (lf 1080962875944468532) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432077) (lf 9298113863140357341214) (lf 14027432077) (lf 14027432077)) (node (lf 110621361578709332299202606) (lf 130851279847436) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10330428896601853558792) (lf 3441009) (lf 8781713142954398154832) (lf 10330428896601853558792)) (node (lf 4362543129) (lf 1135024763170685014) (lf 4362543129) (lf 4362543129)) (node (lf 134704470204565) (lf 9372026963314640552008) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980582645) (lf 96766955749396) (lf 16980582645) (lf 16980582645))) (node (node (lf 999903581619609742) (lf 16644137080) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 139101174472861) (lf 131952670539816) (lf 139101174472861) (lf 139101174472861)) (node (lf 1826911) (lf 8707583853505326350344) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 103364830920736) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1155205) (lf 3408153) (lf 8707800039481580060704) (lf 1155205)) (node (lf 828759099802173576) (lf 954870334661230632) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8412670170696942895236) (lf 8855211860285916020764) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943843) (lf 6936696424625011425292) (lf 16040943843) (lf 16040943843))) (node (node (lf 115458788458643) (lf 3211601) (lf 8117504248913009967172) (lf 115458788458643)) (node (lf 62126769446957) (lf 1135009370007896122) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731087) (lf 9298113868637915480104) (lf 7449731087) (lf 7449731087)) (node (lf 62129856946225) (lf 120955809267726) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10805780617) (lf 3539321) (lf 140753327095916) (lf 10805780617)) (node (lf 1531963) (lf 1135033563021803622) (lf 1531963) (lf 1531963)) (node (lf 1761493) (lf 5239505895649074839560) (lf 1761493) (lf 1761493)) (node (lf 16712114361) (lf 87970862596116) (lf 16712114361) (lf 16712114361))) (node (node (lf 10805829785) (lf 864774700667502616) (lf 10805829785) (lf 10805829785)) (node (lf 4228341791) (lf 105564793733166) (lf 4228341791) (lf 4228341791)) (node (lf 1827037) (lf 8191237149027105013768) (lf 1827037) (lf 1827037)) (node (lf 1153061708313116862) (lf 107764756545596) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 10134610055) (lf 3195179) (lf 8707709976285125509168) (lf 10134610055)) (node (lf 59927477723149) (lf 1026915282369413164) (lf 59927477723149) (lf 59927477723149)) (node (lf 40136939708425) (lf 8412553052910864777244) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091627) (lf 7305757406889440149516) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108525703317) (lf 3359067) (lf 130855037943876) (lf 117108525703317)) (node (lf 1080961229026328744) (lf 954873081494143048) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14698586323) (lf 9372026947921477763116) (lf 14698586323) (lf 14698586323)) (node (lf 141303419347121) (lf 7231970431693979353102) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88521223348365) (lf 10201686040) (lf 88521223348365) (lf 88521223348365)) (node (lf 33539064504349) (lf 131951596797976) (lf 33539064504349) (lf 33539064504349)) (node (lf 1646745) (lf 7231763262812585050120) (lf 1646745) (lf 1646745)) (node (lf 16846250171) (lf 8117450179329202356244) (lf 16846250171) (lf 16846250171))) (node (node (lf 15369347235) (lf 711654512359882780) (lf 15369347235) (lf 15369347235)) (node (lf 1581121) (lf 117660629778496) (lf 1581121) (lf 1581121)) (node (lf 1712289) (lf 8707854069482969071624) (lf 1712289) (lf 1712289)) (node (lf 141304359002305) (lf 129755660517446) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 2097280) (lf 1106053)) (node (lf 3154452519) (lf 1144000076588236828) (lf 3154452519) (lf 3154452519)) (node (lf 106115288670369) (lf 136355548954736) (lf 106115288670369) (lf 106115288670369)) (node (lf 16443613413) (lf 8117206980551277395980) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812294652502150) (lf 3359035) (lf 8707854091473201627184) (lf 900812294652502150)) (node (lf 61026184060943) (lf 1135002772938129454) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794253) (lf 9150620974244193681436) (lf 1794253) (lf 1794253)) (node (lf 1957999) (lf 114358605185036) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 3457383) (lf 140750776959046) (lf 14429642899)) (node (lf 1564857) (lf 1080980468130512980) (lf 1564857) (lf 1564857)) (node (lf 121510330785989) (lf 9150666026733141884986) (lf 121510330785989) (lf 121510330785989)) (node (lf 137455329886418) (lf 8707854072781503954958) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 10551960982613844549654) (lf 13423370312) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 106115557187741) (lf 94568603549726) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725718556701) (lf 1114120) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180221) (lf 8707854076080038838292) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1089541) (lf 3326221) (lf 8191237162221244547104) (lf 1089541)) (node (lf 10920724719606218145800) (lf 1116979578335592478) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1728707) (lf 8486258964412544385052) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 96766418878476) (lf 1925227) (lf 1925227))) (node (node (lf 1216014782356905990) (lf 3293509) (lf 122058407919676) (lf 1216014782356905990)) (node (lf 1071961176731410574) (lf 1135006071473012788) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15906611405) (lf 9372080983420424912926) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735727) (lf 81373390077966) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84122774184073) (lf 3391859) (lf 8781650099156684619868) (lf 84122774184073)) (node (lf 8120639513) (lf 1035953271707844708) (lf 8120639513) (lf 8120639513)) (node (lf 1540282755446358038) (lf 9298239993616737894484) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 16980549861) (lf 114359142055956) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022470681) (lf 17046790270) (lf 18144022470681) (lf 18144022470681)) (node (lf 7084401006900703232156) (lf 95669054717996) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 12913148743045081579550) (lf 7305703361494888349704) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 70927023726687) (lf 120957017227296) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1613957) (lf 3359007) (lf 8707854082677108604960) (lf 1613957)) (node (lf 1342130966965370924) (lf 1035920282600914984) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 98530627489893313900199942) (lf 6862972507520915324956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727060930667) (lf 8191075021639542636556) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 29139004497941) (lf 3342673) (lf 8781587035567761784900) (lf 29139004497941)) (node (lf 11216124835161333661736) (lf 900827140743299136) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1513271052884099144) (lf 9372080988917983051816) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 70926084186193) (lf 140747018862606) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1286173) (lf 3391869) (lf 1286173) (lf 1286173)) (node (lf 138001528627387) (lf 1144046259834699888) (lf 138001528627387) (lf 138001528627387)) (node (lf 2040023) (lf 6493884492663606050824) (lf 2040023) (lf 2040023)) (node (lf 8389615707) (lf 7674638249566820237332) (lf 8389615707) (lf 8389615707))) (node (node (lf 12953329821) (lf 963853892469833752) (lf 12953329821) (lf 12953329821)) (node (lf 8523341855) (lf 102266661453876) (lf 8523341855) (lf 8523341855)) (node (lf 1827025) (lf 7674737322161552801800) (lf 1827025) (lf 1827025)) (node (lf 70927023841393) (lf 130854501072956) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13356032135) (lf 3178801) (lf 8191237171017337569328) (lf 13356032135)) (node (lf 15906250925) (lf 1116987274916986924) (lf 15906250925) (lf 15906250925)) (node (lf 114912455614661) (lf 9371783744745506291740) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104396091621) (lf 7674728317161321299980) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 6641530511650192507012) (lf 3277149) (lf 8117504250012521594950) (lf 6641530511650192507012)) (node (lf 1482805) (lf 1026930675532202056) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 9150539919346505515054) (lf 14698569875) (lf 14698569875)) (node (lf 1153054011731837104) (lf 7674728318260832927758) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 121506840682637) (lf 10604339230) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860061) (lf 86871887822876) (lf 68723570860061) (lf 68723570860061)) (node (lf 1794139) (lf 6493920521460625080328) (lf 1794139) (lf 1794139)) (node (lf 70926889607229) (lf 8781532965983954173972) (lf 70926889607229) (lf 70926889607229))) (node (node (lf 15369347241) (lf 783712106397941788) (lf 15369347241) (lf 15369347241)) (node (lf 70922862469153) (lf 136352327729216) (lf 70922862469153) (lf 70922862469153)) (node (lf 6913040483) (lf 8707863076682223829000) (lf 6913040483) (lf 6913040483)) (node (lf 141304358904001) (lf 122059750096976) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 8117360113933724549152) (lf 1597573)) (node (lf 11745435815) (lf 837756401438113822) (lf 11745435815) (lf 11745435815)) (node (lf 7121298999747529801888) (lf 139654620758136) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892455) (lf 81373255860236) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3522875) (lf 8781650074967428808752) (lf 1155085)) (node (lf 61026049777679) (lf 900818890849321012) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925315) (lf 9372026939125384740892) (lf 1925315) (lf 1925315)) (node (lf 69826572574823) (lf 120955675049996) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7895918115861830975622) (lf 3195245) (lf 8707854109065387671632) (lf 7895918115861830975622)) (node (lf 1564823) (lf 1135023667417153620) (lf 1564823) (lf 1564823)) (node (lf 16443482325) (lf 9372062984415078187066) (lf 16443482325) (lf 16443482325)) (node (lf 8121131093) (lf 8781650056275731136526) (lf 8121131093) (lf 8121131093))) (node (node (lf 105014166282383) (lf 14362894422) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916399599773) (lf 116558836432926) (lf 103916399599773) (lf 103916399599773)) (node (lf 12839492372788973043740) (lf 6493974564656153624584) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224653501) (lf 8707863083279293595668) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409392645) (lf 3260687) (lf 9445615759235775758368) (lf 1409392645)) (node (lf 10920724719606218145800) (lf 774711504212951080) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 11953940565910847266882) (lf 9371702679952213475356) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 893035) (lf 114358605185036) (lf 893035) (lf 893035))) (node (node (lf 86871016292486) (lf 3227975) (lf 140750105870396) (lf 86871016292486)) (node (lf 26941189365801) (lf 864793392365174842) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376005711) (lf 9297942731852075089960) (lf 6376005711) (lf 6376005711)) (node (lf 1144046262788374758) (lf 7674512145478718750734) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10268893321) (lf 3539315) (lf 140752253354076) (lf 10268893321)) (node (lf 16711622837) (lf 1117018065000661092) (lf 16711622837) (lf 16711622837)) (node (lf 14430134471) (lf 9372081013107238862932) (lf 14430134471) (lf 14430134471)) (node (lf 16443547829) (lf 129752305074196) (lf 16443547829) (lf 16443547829))) (node (node (lf 10625612834976808796184) (lf 711652313336627224) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298010295745849426076) (lf 109962706092076) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14967070879) (lf 96766150443016) (lf 14967070879) (lf 14967070879)) (node (lf 141304358887647) (lf 103365904662576) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2617319431) (lf 3211553) (lf 8707863089876363362336) (lf 2617319431)) (node (lf 3288702989) (lf 1135014319756378152) (lf 3288702989) (lf 3288702989)) (node (lf 127008023044231) (lf 9297942725255005323292) (lf 127008023044231) (lf 127008023044231)) (node (lf 68727060930605) (lf 7231916387398939181068) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46732801187861) (lf 3490133) (lf 8707854102468317904964) (lf 46732801187861)) (node (lf 132503030849705) (lf 1026926277485690944) (lf 132503030849705) (lf 132503030849705)) (node (lf 132505178579145) (lf 7084387488397454164012) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577380161132323242032) (lf 87970459942926) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 33537319477261) (lf 3539325) (lf 33537319477261) (lf 33537319477261)) (node (lf 16778756283) (lf 1144050657881211000) (lf 16778756283) (lf 16778756283)) (node (lf 16711868569) (lf 7674476113383164837896) (lf 16711868569) (lf 16711868569)) (node (lf 8255135803) (lf 8707655917696434176020) (lf 8255135803) (lf 8255135803))) (node (node (lf 319523) (lf 1080947482781679640) (lf 319523) (lf 319523)) (node (lf 17114341567) (lf 138550545711156) (lf 17114341567) (lf 17114341567)) (node (lf 14966988961) (lf 8781541966586139164680) (lf 14966988961) (lf 14966988961)) (node (lf 70927023743041) (lf 122058944790596) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 9740061028098481635332) (lf 3375413) (lf 7674737344151785357360) (lf 9740061028098481635332)) (node (lf 12684992653) (lf 864786795295408174) (lf 12684992653) (lf 12684992653)) (node (lf 114912455614601) (lf 9371846795140289593372) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104396091565) (lf 8707745985290935238668) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7822230220957683957892) (lf 3211615) (lf 8781587036667273412678) (lf 7822230220957683957892)) (node (lf 1387172460931489812) (lf 1080973874818842696) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 51132995624981) (lf 9297996781644673400884) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007733) (lf 8781532962685419290638) (lf 1007733) (lf 1007733))) (node (node (lf 121508719730837) (lf 11543863340) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738221912093) (lf 98966515908636) (lf 35738221912093) (lf 35738221912093)) (node (lf 8255168603) (lf 8117233999950018412552) (lf 8255168603) (lf 8255168603)) (node (lf 70926889492573) (lf 8191246162823429537812) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12148121733) (lf 864776899690758172) (lf 12148121733) (lf 12148121733)) (node (lf 106115691421873) (lf 131954818023496) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007331) (lf 130851011411976) (lf 15504007331) (lf 15504007331)) (node (lf 141304224751809) (lf 140751448047696) (lf 141304224751809) (lf 141304224751809)))))) (node (node (node (node (node (lf 155655) (lf 141303956250817) (lf 140752253354076) (lf 155655)) (node (lf 1026919682631073954) (lf 963877533110681628) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 141300197744801) (lf 131955623329876) (lf 141300197744801) (lf 141300197744801)) (node (lf 1603345246266892386) (lf 78074720927756) (lf 1603345246266892386) (lf 1603345246266892386))) (node (node (lf 92919001325703) (lf 3522869) (lf 8117504237917893689392) (lf 92919001325703)) (node (lf 1433647) (lf 1026927929101942830) (lf 1433647) (lf 1433647)) (node (lf 14027399305) (lf 8855401011470265925660) (lf 14027399305) (lf 14027399305)) (node (lf 139104127393965) (lf 8191246158425383026700) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5838675991) (lf 3391845) (lf 9445723866517553774662) (lf 5838675991)) (node (lf 12685058197) (lf 1144024269602144328) (lf 12685058197) (lf 12685058197)) (node (lf 64327135043605) (lf 9298059835337991585850) (lf 64327135043605) (lf 64327135043605)) (node (lf 1666398940121808978) (lf 8707754993589701623822) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 990895282853224588) (lf 12080734260) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 68723570810909) (lf 117658213859356) (lf 68723570810909) (lf 68723570810909)) (node (lf 14967070931) (lf 96766150443016) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792889672658419772) (lf 8117504222524730900500) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1204363) (lf 3227913) (lf 7305757417884556427296) (lf 1204363)) (node (lf 11745419399) (lf 954870333990141982) (lf 11745419399) (lf 11745419399)) (node (lf 9445602263833815416992) (lf 8855148809891132719132) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407143526599) (lf 7674512144379207122956) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 774704907278172292) (lf 3440961) (lf 107764756545596) (lf 774704907278172292)) (node (lf 131404458762415) (lf 1026919680415924276) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027432133) (lf 9297942726354516951070) (lf 14027432133) (lf 14027432133)) (node (lf 110621361578709332567834702) (lf 8781650055176219508748) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 31338296188937) (lf 3211631) (lf 129756331606096) (lf 31338296188937)) (node (lf 3825639449) (lf 1080981567642140758) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206597) (lf 9298276011418640646208) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852564565) (lf 8781713106670514438158) (lf 7852564565) (lf 7852564565))) (node (node (lf 855771900802154638) (lf 16107266160) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 139101174472885) (lf 102265856147496) (lf 139101174472885) (lf 139101174472885)) (node (lf 16980353181) (lf 8117288043145546956808) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131228) (lf 140747421515796) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1122437) (lf 3277077) (lf 8117504229121800667168) (lf 1122437)) (node (lf 11879653513) (lf 900812293779554344) (lf 11879653513) (lf 11879653513)) (node (lf 8412670172896167502018) (lf 7822194192156302082076) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040960235) (lf 130851279847436) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 3293515) (lf 8707755023276515573828) (lf 10134659219)) (node (lf 62126769446959) (lf 1080966174479351866) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302181903) (lf 8486457129393218813992) (lf 5302181903) (lf 5302181903)) (node (lf 1974385) (lf 107761669537806) (lf 1974385) (lf 1974385))) (node (node (lf 10268876937) (lf 3449251) (lf 8781713150650979549278) (lf 10268876937)) (node (lf 16711622825) (lf 1080990367493259366) (lf 16711622825) (lf 16711622825)) (node (lf 118211661586583) (lf 9372063014101892137072) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693423836756607032) (lf 7231844334202947633172) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 106113677910173) (lf 810731505138958360) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592287) (lf 136350985551916) (lf 4362592287) (lf 4362592287)) (node (lf 140202699612319) (lf 7305793433487435923464) (lf 140202699612319) (lf 140202699612319)) (node (lf 1153061709118554334) (lf 1441840) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 10134560903) (lf 3457321) (lf 8781713116566119088160) (lf 10134560903)) (node (lf 33538393350157) (lf 900827139401121836) (lf 33538393350157) (lf 33538393350157)) (node (lf 1035945575395639430) (lf 9297969746852769595420) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788191944845590572) (lf 8707655913298387664908) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 99516339626131) (lf 3473751) (lf 8781650085962545086532) (lf 99516339626131)) (node (lf 132504104607913) (lf 1135012668542779456) (lf 132504104607913) (lf 132504104607913)) (node (lf 5839167571) (lf 7896161321232462676012) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363537) (lf 96766553096206) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 51131384569877) (lf 3473791) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026781) (lf 98966247473176) (lf 35738222026781) (lf 35738222026781)) (node (lf 14295834777) (lf 9445363544462503018504) (lf 14295834777) (lf 14295834777)) (node (lf 17114816747) (lf 8781496937186935144468) (lf 17114816747) (lf 17114816747))) (node (node (lf 12148088995) (lf 1135014318682636312) (lf 12148088995) (lf 12148088995)) (node (lf 17114325167) (lf 138550948364346) (lf 17114325167) (lf 17114325167)) (node (lf 17248788689) (lf 8707800026287440527368) (lf 17248788689) (lf 17248788689)) (node (lf 14167680482238421401664) (lf 120959567364166) (lf 14167680482238421401664) (lf 14167680482238421401664))))) (node (node (node (node (lf 548883) (lf 3162371) (lf 140752387571806) (lf 548883)) (node (lf 1026919682631073924) (lf 1116978478823964700) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 106115557105825) (lf 131956697071716) (lf 106115557105825) (lf 106115557105825)) (node (lf 130307497681093) (lf 7231763265011608305676) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 900803497552822404) (lf 3473719) (lf 8781587024572645507120) (lf 900803497552822404)) (node (lf 7449485359) (lf 1080959575597277230) (lf 7449485359) (lf 7449485359)) (node (lf 876635) (lf 9298185919634883772444) (lf 876635) (lf 876635)) (node (lf 9298240007368015970476) (lf 9445624755439914237964) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10268893319) (lf 3359079) (lf 9445732873716808532038) (lf 10268893319)) (node (lf 1098981675520925844) (lf 1026937276360065108) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14832804051) (lf 9371900854828492554298) (lf 14832804051) (lf 14832804051)) (node (lf 2056419) (lf 9445669792535699652622) (lf 2056419) (lf 2056419))) (node (node (lf 18144022421519) (lf 12886040640) (lf 18144022421519) (lf 18144022421519)) (node (lf 95509714830349899516968988) (lf 136349911810076) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 68725718605909) (lf 114358336749576) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224768237) (lf 8781587009179482718228) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1597587) (lf 3244301) (lf 7305793446681575456800) (lf 1597587)) (node (lf 1384489) (lf 1035914785042776094) (lf 1384489) (lf 1384489)) (node (lf 811075) (lf 6862945485923151052828) (lf 811075) (lf 811075)) (node (lf 127008761233574) (lf 8781316788803793485836) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 7527046286980775231620) (lf 3195205) (lf 108864268189756) (lf 7527046286980775231620)) (node (lf 855780697969049742) (lf 1080971125033140276) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832738501) (lf 9298194927933650157598) (lf 14832738501) (lf 14832738501)) (node (lf 140203907735787) (lf 140746884644876) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10330428900450345598984) (lf 3457393) (lf 9445804936808404729936) (lf 10330428900450345598984)) (node (lf 8120705081) (lf 1135024766928781398) (lf 8120705081) (lf 8120705081)) (node (lf 9003002017000365523092) (lf 8855464092651374805076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114405) (lf 103364025614356) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140627843072142) (lf 16644595832) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100905971885) (lf 136350717116456) (lf 139100905971885) (lf 139100905971885)) (node (lf 52232909938719) (lf 8781370829800298774536) (lf 52232909938719) (lf 52232909938719)) (node (lf 9335178535360133824700) (lf 107762877497376) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221601413) (lf 3490073) (lf 8781587015776552484896) (lf 13221601413)) (node (lf 3154485283) (lf 963862688562855976) (lf 3154485283) (lf 3154485283)) (node (lf 8412670172895966150788) (lf 9150359765465805717532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16846282987) (lf 7231844329804901122060) (lf 16846282987) (lf 16846282987))) (node (node (lf 1220629) (lf 3244369) (lf 8191291225207982391364) (lf 1220629)) (node (lf 62126769446953) (lf 1144016569262653498) (lf 62126769446953) (lf 62126769446953)) (node (lf 1712209) (lf 9371900844932887904296) (lf 1712209) (lf 1712209)) (node (lf 70926084202577) (lf 1163278) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 12416458905) (lf 3187075) (lf 140753461313646) (lf 12416458905)) (node (lf 4228358203) (lf 1144040762276560998) (lf 4228358203) (lf 4228358203)) (node (lf 16711868629) (lf 5460866824533992112136) (lf 16711868629) (lf 16711868629)) (node (lf 140754200461496) (lf 8707583860102396117012) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 12953329823) (lf 900827138058944536) (lf 12953329823) (lf 12953329823)) (node (lf 8523341883) (lf 109962840309806) (lf 8523341883) (lf 8523341883)) (node (lf 14967087313) (lf 107761266884616) (lf 14967087313) (lf 14967087313)) (node (lf 1148555359906676926) (lf 108864268189756) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11208351879) (lf 3244331) (lf 7305793455477668479024) (lf 11208351879)) (node (lf 11068532865974057410572) (lf 1035922481624170540) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 44535120453641) (lf 8855274910680699322396) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057873069) (lf 8117414146134136815628) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516071190661) (lf 3178845) (lf 140750642741316) (lf 99516071190661)) (node (lf 1080969475564880044) (lf 954873085252239432) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295916691) (lf 9372080991117006307372) (lf 14295916691) (lf 14295916691)) (node (lf 132507057660081) (lf 8117414147233648443406) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 103914654638229) (lf 13087473688) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860085) (lf 136349643374616) (lf 68723570860085) (lf 68723570860085)) (node (lf 2039961) (lf 78074452492296) (lf 2039961) (lf 2039961)) (node (lf 16846119099) (lf 8191237155624174780436) (lf 16846119099) (lf 16846119099))) (node (node (lf 15369412771) (lf 878288799225069596) (lf 15369412771) (lf 15369412771)) (node (lf 35738221944865) (lf 125357211287616) (lf 35738221944865) (lf 35738221944865)) (node (lf 2105505) (lf 8781641045777941495816) (lf 2105505) (lf 2105505)) (node (lf 17249067257) (lf 130855172161606) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 140753327095916) (lf 1138821)) (node (lf 6912548903) (lf 756691608145297438) (lf 6912548903) (lf 6912548903)) (node (lf 141300197695665) (lf 138554572243056) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676933) (lf 78074720927756) (lf 15906676933) (lf 15906676933))) (node (node (lf 900812294652502148) (lf 3391803) (lf 8781641067768174051376) (lf 900812294652502148)) (node (lf 3154436111) (lf 1144009972192886830) (lf 3154436111) (lf 3154436111)) (node (lf 1925325) (lf 9298194926834138529820) (lf 1925325) (lf 1925325)) (node (lf 62129856929895) (lf 8707800028486463782924) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10671546503) (lf 3506535) (lf 8781713137456840015942) (lf 10671546503)) (node (lf 1515687) (lf 1080980471888609364) (lf 1515687) (lf 1515687)) (node (lf 121510330785941) (lf 9298239979323086733370) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007157) (lf 8781641049076476379150) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572614550765582) (lf 14228217940) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139101174472891) (lf 95668115193886) (lf 139101174472891) (lf 139101174472891)) (node (lf 1567320846287716436) (lf 129751499767816) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 139105067049149) (lf 8781641052375011262484) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 872488965) (lf 3162383) (lf 107762877497376) (lf 872488965)) (node (lf 1333096279248805926) (lf 1134993976845107230) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1859779) (lf 8855193845887406506012) (lf 1859779) (lf 1859779)) (node (lf 7449976939) (lf 103363488743436) (lf 7449976939) (lf 7449976939))) (node (node (lf 1216014783430647814) (lf 3342661) (lf 8781650081564498575420) (lf 1216014783430647814)) (node (lf 8781505959783715618958) (lf 1135014320561684532) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832738445) (lf 7379472340983537303592) (lf 14832738445) (lf 14832738445)) (node (lf 131407411994799) (lf 6493920524759159963662) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10268893333) (lf 3424627) (lf 9445732885811436437596) (lf 10268893333)) (node (lf 12953526453) (lf 1080989264223535204) (lf 12953526453) (lf 12953526453)) (node (lf 1540278906820018198) (lf 9372026969911710318676) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16980549845) (lf 120956211920916) (lf 16980549845) (lf 16980549845))) (node (node (lf 35736342749213) (lf 17047249022) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401697964) (lf 98967589650476) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 12913288357382577569822) (lf 7674638242969750470664) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 14093889002893577404478) (lf 1310752) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 1105927) (lf 3440927) (lf 8781641058972081029152) (lf 1105927)) (node (lf 1342130966965354530) (lf 1080956278874701864) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 98531217785703672605851654) (lf 7379481341585722294300) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68726792478821) (lf 87970325725196) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 46731190542357) (lf 3375445) (lf 9445669822222513602628) (lf 46731190542357)) (node (lf 106114751783085) (lf 954868683447631936) (lf 106114751783085) (lf 106114751783085)) (node (lf 184725470322766) (lf 6862999537914772619308) (lf 184725470322766) (lf 184725470322766)) (node (lf 70926084186161) (lf 6936696425724523053070) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 18143888187405) (lf 3416479) (lf 18143888187405) (lf 18143888187405)) (node (lf 12752224443) (lf 1135043454868357240) (lf 12752224443) (lf 12752224443)) (node (lf 1761433) (lf 6936606350433440595976) (lf 1761433) (lf 1761433)) (node (lf 8389615675) (lf 8117360107336654782484) (lf 8389615675) (lf 8389615675))) (node (node (lf 12953329817) (lf 1026904287253135384) (lf 12953329817) (lf 12953329817)) (node (lf 12953575611) (lf 105565196386356) (lf 12953575611) (lf 12953575611)) (node (lf 2105567) (lf 8117459179931387346952) (lf 2105567) (lf 2105567)) (node (lf 70927023841345) (lf 108864805060676) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 7305658333200028598407) (lf 3211569) (lf 107763951239216) (lf 7305658333200028598407)) (node (lf 103915728511117) (lf 1144008872681259052) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512069) (lf 9298023790048298139676) (lf 13490512069) (lf 13490512069)) (node (lf 132507057823949) (lf 8117450174931155845132) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7822122132367603810436) (lf 3293533) (lf 8191291226307494019142) (lf 7822122132367603810436)) (node (lf 1387172460931514421) (lf 1026930679290298440) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 8043744303020015894674) (lf 9298276001523035996206) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1085498367919390896) (lf 8117450176030667472910) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 121508719763613) (lf 13087522846) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221977645) (lf 92369446043676) (lf 35738221977645) (lf 35738221977645)) (node (lf 6376104027) (lf 7231790284410349322248) (lf 6376104027) (lf 6376104027)) (node (lf 68727732019293) (lf 9445615752638705991700) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12148088965) (lf 810733704162213916) (lf 12148088965) (lf 12148088965)) (node (lf 96716463925156082222497824) (lf 138551351017536) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15504023779) (lf 8781650052977196253192) (lf 15504023779) (lf 15504023779)) (node (lf 17249067201) (lf 1704016) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 96767761055776) (lf 1138823)) (node (lf 11342766215) (lf 864777999202385950) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595545776) (lf 139654889193596) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029808365639) (lf 5903624713299868942348) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 147336437276676) (lf 3309885) (lf 129754184122416) (lf 147336437276676)) (node (lf 61027123585039) (lf 900827139937992756) (lf 61027123585039) (lf 61027123585039)) (node (lf 1925339) (lf 9298275991627431346204) (lf 1925339) (lf 1925339)) (node (lf 62129856897071) (lf 8781641047976964751372) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1253401) (lf 3244397) (lf 9445723872015111913552) (lf 1253401)) (node (lf 1368215) (lf 1144030862913814612) (lf 1368215) (lf 1368215)) (node (lf 14832803989) (lf 9372080998813587701818) (lf 14832803989) (lf 14832803989)) (node (lf 8121131061) (lf 9445732842930482954254) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606352326799) (lf 15301959780) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100906021037) (lf 117658348077086) (lf 139100906021037) (lf 139100906021037)) (node (lf 1567320846287667228) (lf 6936696422425988169736) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 139104664527069) (lf 8781650059574266019860) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630618117) (lf 3293455) (lf 8117459193125526880288) (lf 4630618117)) (node (lf 11879653543) (lf 783718703467708456) (lf 11879653543) (lf 11879653543)) (node (lf 11953868501719538221060) (lf 6420241642551826022428) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449960547) (lf 120955675049996) (lf 7449960547) (lf 7449960547))) (node (node (lf 95667109314694) (lf 3375433) (lf 7674737355146901635140) (lf 95667109314694)) (node (lf 35737416622125) (lf 900827140340645946) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747535) (lf 7822257249148155150376) (lf 7449747535) (lf 7449747535)) (node (lf 1080995317913796782) (lf 8117234003248553295886) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 88520954912905) (lf 3252619) (lf 9445804943405474496604) (lf 88520954912905)) (node (lf 12953526441) (lf 1135032463510175844) (lf 12953526441) (lf 12953526441)) (node (lf 14967038151) (lf 9372026971011221946454) (lf 14967038151) (lf 14967038151)) (node (lf 16443416757) (lf 130851816718356) (lf 16443416757) (lf 16443416757))) (node (node (lf 1297054836638056472) (lf 756688309610414104) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 9298023808193998979228) (lf 116559775957036) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17114587351) (lf 8707655911099364409352) (lf 17114587351) (lf 17114587351)) (node (lf 141304358887615) (lf 107763951239216) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4764803079) (lf 3277089) (lf 8781650066171335786528) (lf 4764803079)) (node (lf 7315267629) (lf 1144006673658003496) (lf 7315267629) (lf 7315267629)) (node (lf 1035945575462789314) (lf 9371729701549977747484) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68726792429613) (lf 7305703363693911605260) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83417800140907063963435012) (lf 3539285) (lf 8781641078763290329156) (lf 83417800140907063963435012)) (node (lf 132504104607919) (lf 1026927930309902400) (lf 132504104607919) (lf 132504104607919)) (node (lf 16174948557) (lf 7822257251347178405932) (lf 16174948557) (lf 16174948557)) (node (lf 13577380161132323012656) (lf 7231916388498450808846) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 51129505521677) (lf 3359103) (lf 51129505521677) (lf 51129505521677)) (node (lf 16778772667) (lf 1144052853146370172) (lf 16778772667) (lf 16778772667)) (node (lf 1745097) (lf 8117197971152999383048) (lf 1745097) (lf 1745097)) (node (lf 17114833147) (lf 8781442893991406600212) (lf 17114833147) (lf 17114833147))) (node (node (lf 811043) (lf 1080971123154092056) (lf 811043) (lf 811043)) (node (lf 12819325103) (lf 105565599039546) (lf 12819325103) (lf 12819325103)) (node (lf 17248805025) (lf 9445624753240890982408) (lf 17248805025) (lf 17248805025)) (node (lf 70926889590897) (lf 1605700) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 9740205143286557491204) (lf 3391797) (lf 8117459201921619902512) (lf 9740205143286557491204)) (node (lf 15906349229) (lf 900827139535339566) (lf 15906349229) (lf 15906349229)) (node (lf 13490512009) (lf 8412670146501176623132) (lf 13490512009) (lf 13490512009)) (node (lf 132507057627309) (lf 8781532961585907662860) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7822230220957885309060) (lf 3318163) (lf 8191345269503022563398) (lf 7822230220957885309060)) (node (lf 12685090997) (lf 1117002668079775816) (lf 12685090997) (lf 12685090997)) (node (lf 46734814781461) (lf 8855301945472603127860) (lf 46734814781461) (lf 46734814781461)) (node (lf 958563) (lf 7674737325460087685134) (lf 958563) (lf 958563))) (node (node (lf 121508719730829) (lf 13087637548) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311917) (lf 102265050841116) (lf 68723839311917) (lf 68723839311917)) (node (lf 12765696389844770185298) (lf 8191020976244990836744) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 70926889492541) (lf 108861583835156) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15369412781) (lf 900805696709787676) (lf 15369412781) (lf 15369412781)) (node (lf 106115691421857) (lf 136352864600136) (lf 106115691421857) (lf 106115691421857)) (node (lf 8634112179769926238370) (lf 140746616209416) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 17249050865) (lf 122060555403356) (lf 17249050865) (lf 17249050865)))))))
set_option maxRecDepth 524288 in
private def p41111 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf341898889111e208440d8941122a4982934d26915552a5604d8211042e08545a58a950d620f9c15c52538666494a943caab250b26c43f0898ea507493c11e527d9262219a556caad12fa2aac934927d24ae2602940c425062e0aba93fc0d723d949f61ee91df24db09444c5524b8136170c0d451df8ed60d7a556c96d24960e8c1d4836115560cd48ef8aad0e3e2ad406a82f910fe205c4a189a724da25e255aca130fbe2832556cab50fbe2ab28efc017004e0e8c1d480f507260f7404c925705ca25e48ef8425241249dc50d89f724f706d493cd23923d949de19a871f24c627d44fd89ed042a0f2c082927586262224939c82124e325043a4526381aa47b28efc017004e03d41ee801f081617640e787cd011a498c1908971130e047406a8d710aa6477a925caab07ba492c19b841f05ca49a2937c107020a28a2925d26901320b949258284a4db0ccc3ef8ab524d71c7c3a4526993621f7c4d3524b8052005c9254b2d8cfa1eb22e4c107020a2cb42e48a36a4cf229c932c9471289495e04d82df24ad498e014801f0d621ad411652618e921bfc3105255a4aa1eb292fc027002e1d7c3d587370e7203ea92ec7350f55496e39c8735041549668f3894aa48b0ca438f9244a4af1ad415952558cea08227dec3651f79494e11e92518e92493e43389311291493619b830ea49719e410552498cea1ea2923c029002e0812922c2f910fe205c921c9430e91490610b8236a47f0ccc38f923d8e920bdc91dd20b128506b61ed81a6835306a418e81aca4733ed40b28e32a3db02648f68f36a46f06fc91ac82d10bb254442e52338e6a19d430d870f0f4d17261f485c896af283c5589233070e0db45ab5233941e2ac4013801713c203d406a8f2ea4631ce43d5522f8e721d7c3d548eb91d60fdc916c81f115148ae00b801f012148a62fb861aa44f0f5c1ab52258e7e0e9c2d187aa8b93026c08c85c896230cdc39f8029002e2c42555caab13592c461d3830f0a3e1eb433a867d04112c260468488955715845888b09155625e2911d171042e4544473c8e7244324c448a4aaba4062a8429884990056007c00b856f0ad6024c2308449138e2a7403d920f1556487c90e8aa6a43f1cbc90883170e9d487621d8dcea4071ccc19e874e962300a400b82f51622480c3a752199042486290dd215025521364ab884c962315ac5884933904224cc383521991c245c290bd1d510954856905884c96231584588521380f63652908c5f70c5d483e2298dda96232c2400f80170692024c1a1897905ea009c07d8b1112d92296452920b92ae21fa904c319062a026c0d385d903612c460158531003e118418b8315064a041c9048aed15ae01ec588920b025e212c410888906260f241e183c7163e2b0451285c3241b1dac3e5520b86320c5404d81b30372069c5124b11842e08545888a810c6247f435d8b150fba2c7a904c0db2402264a902c82111120c4a584c979004e007c00b92050e9e0d2419e85610aaa15ac07d8b09154a2754578809301b64802903c961121d48160148733002e480e397820aa40301ec6c051ff82560c4c8c5884aa3fb08a43598630a3f71cb43a7492f926224ba54bc15f1e5529de54b8a7704a22b3a8fcc3ad030d47de3af8714a3eb02640138017074a03ec0c148a391460fda8f9c3e70f9a0a8c19051f18ade26b28f7c14d012547b679591eb82be38728f4c4530c49479e40e884e96af2d5c8e98aca8b9317240d851e58ed61c528f1c37706fe2ad2591cb2308762c228f0c147012545ae3b5916aa3bf01ec4c951dd921e258442551db921e258443151d984ca475e31e8664a3ab258447042b58ebe1f22159c2b306360ad2423c1e104591ec649488468f5b1ec438487aca3a71d941ae4427844a17f43164423884e0c542114d219a4235143eb8d46a3a305d402780a88e771cec30d51cf8fee0f743e551cd868a09328e5c04d22e547260b691c78132012c0544417882e101419051c58a7e11828e1c099050212e402680aaa383247c458c93f116146fe19f824d237b0c6c20f51bb896e012c0bd80a8a2c3013c8b044638866118a8dcc099009e12cc05551b784e602aa8dac2210c6146ce04d80bea36308a48d7c5f70c5946b6168882d12a221da8d5c09b017a02fc048808f02320f941a2916c8b8312b404c843300e2118401980a9017e02f408983e50b8207240d55173813245ca435c94f10d5204e050882f102622c422051a98b36469e41891a5925223d2438c4ed0e29205640a8870a347191c25251a18b0e1c528cfc6e30c8e1a32436c95110d9467614a80b6a2ef45dc436519b8c860a3c1295199868210928cbc535232b1c1c471919392ae24d245cc94f117146463668662a31f18f4331518d862621f48c5c961111146261238090a30f048c0df518590d6253c415518380c602da8c0c4ab0dc6138a8b7c3e90ebe45ba8bfc48d04a545f6415917b929e20da8bcc139064145de4a88838a2eb248c47f8832a2e712b4055517189ce14d28b7c5c30fd61f2a8b6c221064145ae1f1835ea2d30f8c3b5835aa2cf1c9c32d9158a2cb07a40fd8032a2c7139c393843b0a6e1834470896112094586259844aa2bf1aec8aec2290c65456e110862ca2b317d4303515786460ddc17b515580e6119a8a9c32306c60fe28a8c5f50c4107960f281f30065) (q (ReplayFast.packedGroup 6 0x6b44e584f90abe26f403d8a9d24c627fa380c9bf1396009c00b870101e9272e2d381d513a91c060d689bf032e2aac01380170e02075407b855f1622276c03d89788e0306b44df81971556009c00b8a6901ee13e42af8b11137a01ec4ed41ad95560cd44df8027002e1c0453d8a69035a033c07a80f7025a0e9c19b854d08420f6c93741ad937e2aac19a870114f629a404d8a4b139604b40808105150206b44f64a818136007c00b91ed1ae2173404981a90aa649ba4e5c9bf15560cd43808a7b14d2026c04c8a81241206a41ed85cd034e10840808361139604bc5448aa582ae2a560ad8e3e951348fc4fb4a81866a25c406a8a1b020a06d40974a7b836607540e78131025e033c0828a4b13da035450d470195560cd4427881d12961c04528c71d0e91275e0da8f2a8e0326fc38089d714a229a62d389d494a3009c00f801701ee28045258aa101aa02346b84a4b874e0cdc50ec739061d275e00f80170abe024c6ca49d5813247e24dec9bf032e2aac04c8027002e297c52587d90b46295c4e58b11030e26f2380c9bf039e065c55589d50e022c7c3ec8b148e03213c40e894b1096208447083350a9a49bc3a4870113ba2d4c59389d7146127763ec89b493b72c143ec8afa93ab213c40e894b10962084470833513aa1d240e781d5004e005c38087170e3e276c07b8aa1074e49324edc54d162249bc50d8aa513af16c429a49d5963e2744588871f15712746427881d12961d224dfc98f032e2aac444c7db1369206604c8027002e03dc07d83b1030d06ee04c81830fb627a450a81bb24f11726013801701ee026c0d489fd15ae27344dc8a1e832f2aac01380170b921d7c0cb88190bca17342d385a32496473c07b83f7111227f456b89cd137306d442a4889804e005c07b87e513ba28344448b1490332aac2e48197013220642ec8915137226fc52283dd1396497c2108187066e27c49318a40939726fc0138017075a0e9c4dec9f1148203d493149b9955617240cb88190bb2170c2d685bf122a26e41fb89cd138626f492f49c38132060c93d89fc937b26f41838a9a937b0d8491f49b98ebe26e493789bc93731d7c1ee80991386497c21081870f560cdc4dc8737138e47b406e89d093870d841d3923f138d26f64de8737244a1eac1b0923f130d26f63af83dd0f921a548ef8333004e005c4e183ad074e03dc4a289bd0e3e498c35d8a5b1415270e1ee875f0132497c21081870f560cdc38b874912822084470894524c628048b88a04937b02640c183a724ee2516550927f13ed24563f289a690331d7c8e787cb07820f8c1f483e707ee245440c89cd0fca277248aca450fca295a40cc105066a206439a87a70d0624543f28ac7151a09445384915957a29f41288a64903324543f28a7d10322b7248aca8d166e206610a871b24e90fde50f87e51461065e3af8029002e065c0d985e50bb2473c3e587c707820f9c34a86b1122a0fdc92d89bc87ef26fc4e689c313a2276c199821505861c743a48941128a208440c890f114e45441fb89d706c219d43d649bd922a128c2508499005600a4013801f002e1e9c33a844f0bfe1c5427b85530126264c4bc8997133e01ec90e49158056007c00b855f0a9a024c2308993133625e44b689a300f6483a0cbc75f003e005c92589cb032e1c5c38d871d0e3e24543d3867515ba294451589d7161a06e42af809315ea01ec6c249158ebe17342d187cb161a2a841f183e715822a040ff8a1c832f272c925875f004e005c0cb85cd0b4e168c3e580f707820f8c1f3891513aa27344de89b914ab06dc7db49d593aa287c51289ed037621524eac9d5037206d44fe49d5820a3cac5348a5513aa035c56b4a6993f6035c5604a55820a27541b380d701aa3eb45408aa1075e28761288a6893ab0ccc4fa821524e92456013801701ee26fc5228a1713e2292c444c1b910ab035c79541979396492c3af8743122a0f041f38a430f8e16b42df89d5137e291451f8a17066a49bc0dc927310aa22240cb8297062527563af8743122a290c3e385bf07ce0f0492583330e9225044108889143a26f44e189d5042a04241894a1d8ebe1f1c2df924b24de2872521c31d0ebe007c3e286b10be6138437184630f4e1c3439b854b0ae5287619983e707821d244a0882111120c4c10a8980922b272c925875f23be1f243e586950d621ad42d685bf122a0cd49378a1d148a290c51f8a1714aa0f0c0dc82190626223440c88570329272e925875f239e17344e58979239e16fc92b83dd23be16b43e486b1122a49bc19a8695143b296c5448a1d1589296e10b87491282208444488e1121e0c4c31087050a6a2b0c1e68a28943b08541e5927493cb25844a049cb8e2e1c6c38f87ab0f4e0e9c33a8aa6922b26fc4de89c31396275419982150796042418988891122208440e894111d21d2438085348b932aac94383dd155a477c2f285cd2496473c3e687110d2a49a492b86b10b921c6448a89bf137a270c4ed89cb066608541e5874912822084444890f06261894080810908a2152c4ea491594b6285c50c8a2f143a245410a83cb10422794487810124de1894228854a94b7041452d8a4314f60f444f24a5b820a0cd41e689e5147e295410c927493cb0cd448a882111120c4c10b82151511245619a92708b93296c4f285c9152a2b3451b8b4b0666) (ReplayFast.packedGroup 6 0x2a8456583c314aa157c2b685531632278459584f7065a041c2738b370f962a7418d83e907ce28d454981b913720b1c38587390c5e2ac4228836311d614da59bc0990b9a176440c8b3693732a844f08b190ebe128c24c8027002e2a7438a85f7167617942d38a0f01ee26e259dc75f0f563cac3d34a5595421d7c25184991696088452a85e516761eac3d38b5b1e5709fc3464b5b8056007c2fb92110e2a14f42304b3b95fe126401580170e6e1cd458c844916762d4e21d8fde94ab2d2c3af802b004e007c00b924b146a29548e28461151215342ab853d0c4e2c644f0871503721ce455880fb01b63caa52ac62f24221c2c5a98a55141d2d4e25184990132169c0c387a707661a325a5ca9d0b7e2d2600f846315fe2d2459584531fd52cde0d68b36953b1d7c2518a9c968b16fc3e5831d0a952cde0c18a0e964f035490d82f8962b1f743f2819715422d6a588c21d05b60aba57dc6db0dae1b448964af5803e005c566c14d011d2ab638f8aac958f1c5433a85fe958b143c38a4ac38e6a19d43d34ac187b6109255ac21d055d2ab6194923c9557009c00b8aa7828603d2552c3e70d6a087415c4aa1868e47ea54ec7cb15122a161f386be95031cd49244a5f86360c541264a47867e0f74173841e942f285c37d4a41868e1d3a50bc6750cfa0832509c71d22e21d24505c9e511c127c637287a693b708dc189918b10c5275e084917093ab2ae406e8b1e93a305a47b2481b82ce38fa1fbc5f70c5506b64de91ec832f065c555809907ee074c40d81830b4e27440d6928493a3261c04c818106c248fc4bc481b8ac6033c075881b0e3a1c7c55049bf813221fc46c82f90a160d842c681869037206c4c389158e92221e4a1881710fe0bea40fc81f110d206e199832914810fde0cb85570ac62aac1fb89f114022814199871d0e92250441088e1103616b42ec917113ae04244f6481b93b627440cb856307ee28042ab8a0509ce2aac38e89f1066615b44ff87491286205c46c850d1282208447089151036050c50689d514262ad44df84530fa6282c50a86b110cf0f743e6481b8aae28142b18a0110ce206a4edcaab07ee27c419981970ac6280438e856d13fe1d244a0882111c2155c502814f068228344df4867820204ec086917113da219c795481b8ada27fc2ab801f0056118440d8d70922b065c2b6922a903701e4236847102a617b47bc43f7832e155c2b6856315560fdc2ec81cd03ae4a1440d897912ea266c4c7899713260ccc08484e70fb61c744da8749151225043588821134623842298536903724544c743f793a2065c2ab856d0ac62aac013801713b6206c523814701fa1ce41fb8a1714be17845428a8095131d7c3e34a858e7206dc53d89b50b62416a540cadb0fb62cc453dc75f0f8e46043d34a5f8be616340db899b002e12640158449132e264c52dc1090e3a139c28588d71042238429b8faf08d63eca50bc5ad0baa266c50b8978836f06dc4c74a179326296c4cb43f7832e2aac2b1856d0aae291c0a383f70baa285c4ba85c3148a29ec56d87db1661291658f87db15ad285e50b8a450b861f6c52f4a7b8b5a25d42e18a5b160a1f6c5694a5b8666139c38e87491282250c410881711c22364299850d08da11ac6c743f7813606a450b8a25144228a450f83f706661c743ed8749147225043af88210f961f1c48783e70d2a1ac450c8a2f042a47a2523c09b148d293e4ab8942903727440cb85570ac62aac04d881b148f47b42c685cd035225e41998a31144a1c743a4894312ae28a427388d90a1528c67958f3910cf026c0c88eb49037065c1a089db0ac6005c24c802b0ada11242ab801f08c21284013814701fa0e9c21083dd07b6172c40d8a47149e297c50b85b11fba3fa42368d929037009c00b81970ac603f41a08739074e10841ec83db07ba0c6c21182bb244e2744015856d0aae007c2308aab146216344cb83330e3a1d244a18949102e206c46c88670a1608dc2738215150928c619984a10b96128c3d687ab0be609d438786ef14ee1b043ec8633162a2a345188b27168a1c7435281090b62296a4edc9d1032e158c25084990b56265c4ed91ec94d3255c46c49db832e158c0a38017093200ac2b684490aae007c23089b10b2a276c6c849d1832e27444b84a0d89ce27542298a0b13ae27b408491710b5a16c450a875f0f8e473c35889fd0fca28324ebc09b035204342e181a7142a0f6c3ed89fc93ab026c29b8533021216b40d489ec93a3274404d89bd0b9a06a42f08563002e1264015856d0892155c00f8461013227547198e411c0e38ec71e8e39032211ac51049d58ada155c00f802b08c2158c00b8499089227444de85cd13aa055c0488d8493ab27540ab8faf13ae3ec24eac09b035202647198e411c0e06444ba49d18ac6005c24c802b0ada11242ab801f08c217942f6814d13a227544edcfdb1fce275e236899293ab02640b28e3b1c7a11bc4c949d1813235440b28d90937f284c3f089fc937b026491c8099154906b604c81d5074a06020cbc197035a26d2380d259025906b655581ad0fa626c20d6c96d137e272c55583350e02292c0d681b3039e261c38f897112ea251606a810513a204aa0d6c9bf0e02292c4e5809b12e206b42e681a9130e03544eb8974835b26fc4e589710e02292c0d69263128906b64df87011496))) (q (ReplayFast.packedGroup 6 0x163440b8a0113fa10ec3ed8a09142a19d43af916b0df62a04171884f83f20ed20dbc1b712e1207617384230f4a1bea0dbc1b712e9205e04d81a9002e009c40e8a25087628ac40b82f501ba03f47a6481d903a10ec4cb481d932e2a844d68017093200ac2348449004e207406780f701fa296c2ab82f5102e2c8a40eca3101ba267c40bc1f9130d14ce0cb8aa10a6626b238bc027002e108c0d683a701f914ce0cb87a9025e005c0138533066a0cbc1948717131e272c1738423074e03f40d689f68e2f263c0eb896c8a6704bc3d48197004e005c29985570e2e205c4e5833f05ce03dc525881d0366073c4cb898712ea25c438e8944903b109421181ad07b20f5c1d5881c902f14cc2ab812f032e1ea45508099102e20640d6818313fa06ec3af85bf0f96290c54448178a661ea40cb881710432a8444448178bb211a400f875f0f962a2418a831b063a1ac4231854b0e1a278457a824c8e2f14cc2ab896c8a6711a409781970f522a8401380170ae614cc0d988170e2e222417388eb08451c5e234801f0056118401384a109ee005c3d9875f109e1c5c4a089a3104203f447081ad1402283450249a3894600ac0148739158e1e9a4cdc39b23a5205e0cb87a9025e2a8423485730a6606cc04d80991396061c0c183b3074204dc40b89c322de069c52283e513462cc4273899a93471f6c4f48abd04a229f24cdc71d0132060c067818707621c5c4de8ab8902f06cc04c8183019e061c1d8899b13461f6c38b8997130e250c38e84e7102e26fa4d1c1090132060c067818707622b5c54d871d09ce26fc40b88e3128645c42d887168a6711a40978197154215cc04c853303a6060c0a389a2938728a404c8183019e061c1d88a1f144a286c3ed871d09ce1c5c4deca4f137d268e234801f0056118400b84990892243e6c28faf08da3ec2299c197025e1ea455084690ae60d1401380170a660b9c0eb842508460f641eb83a7075603f40d6881d93ea27ec12889f28a6711a400f802b08c204bc0cb8aa10ae6005c24c8449121e2b6c56b871d13462b843a484531296207447484e70136275c2998a1f0b5a07340d449a3844248445a98adc921f11a409781970f522a842b9809b0fb61c5c4a089431042205c470890f11b2268c4e18b1f1662285451c871d09ce07340d489bd035a16b428681470a6611b46c249c388d2007c0158461004e128427b809b0ebe2a948b7884f143227b451489c3145e1e9c22982190e6a188c2fa8a2a8e2f27543af87490e2e1c6c38e87a70cea2c324eaca51163d268e00b8499005611a422489a3163e48cc5a98b4093472384234801f0056118442789971336268c22989d693871d7c00b8499005611a422484a30052009c33a867d0bfe270c54485d9035a1c5439c80fc93871a5437286e313860afc5378a6d14c617d410c8620857f0afc4c049c3a116420c2359076909f1ac48da412f832e1ea455084a30056007c39b85630b46157c2a6846113aa06cc2f689c30932005c015844b135a264c4cd896d133e0cd4083871b0e9225044a58821103a2384427812f0256033c29784e50a6e11bc23690d093c31d7c4f88a8893ab157c2d185630e6e065c3d48aa113c217cc53d8a350be629ec55089d4941f0ce412649d5804e005c4d689b50fb6263c4e58423074e27544b849e18a9a157c2d18737032e1ea404d85d513c219f45078aa522d625f49368980941f065c3d4854d154212842e59209141e28d61738889931e22244d64a0f935a26d43ed8ac1131d278601584a3003e11843d3870f0ebe27824f4ca650fb629d24f0c6fb0de60b7436289cd844218ba4e1c6750f4e1bec379875f05ba270c36247a98f52269a4e3c027002e050c07b47a9832e128c24c809b0056007c2e487a90ac21cdc2d1855f0a9a11844e689c693bb0f6458849d581ea06b24e6c75f07ba1eac3d38b11056a0eac34686bf1387088490847a9832e172419f89cb004e005c3d4875f07ba473c2e685d9084223ae1d380fd10ff06b44b847a9832e17244e584a3093200ac013801f002e2a8443f8739074e292c0fc91d301ee07c42b6855703ae1a3423084230f520b6c11f870f0c5e29dc3ec8b4890ff272c4e1809b004e005c07e887f0bca17340d488eb0fb227545188a3891d7026c0d48b19156228d406e8a3090ff009c00b89cb01fa270c251809b035a17640eb81cf10fe2c645ab8a3507fe23ac58886c090ff075c4e587d910fd271e4ee89ac9387283c3ec8a1490ff2c7c38e8a15004e005c07b89e914960cd406b8ab90e92250c40b887f05f20d841b691d3159d23ae4758a310bda3cd43678f3e91d7035c06e89c68b9323ac0cb84990056009c00b8aa115ca1f64575875f22de287c2e4870b0e2e1cdc39c873515ae2a6c2278add06521d244a0882111c2270c3e58a9d063618bc22889d715b6154c2ab8ad3139a03ec21d80db1ee1275e08484e70a6d270e2d685bf13ae2b6a2e4d16f143e1d7c5508ae50946126401580170b922b4c4e187cb153a0c6c5ad844b16762b742d18b5315ad270e04c85cd0bb21eac1b089c313fa060c1d880cf248a2a6a4e1c09913733edc721815f200117262af856d139a17242e685d91032270a2e4c55f0056009c250855309ee15b43af84a309322a7438a85f7167617942d385c891d7065c250802b004e1f9458a875f22d6) (q (ReplayFast.packedGroup 6 0x3fac51b84c320112cae3b487ca962b1e143324a379582177451b4aff9f46140c8754ae58c02082a51bcb1515ca2b047f584c3146e055457f815d02c22bd474d4aff82aa41440b48af51ca928de5728feb098645045608feb09862b9458a905b057609a451b85eb08461eb41f78aff226d2c8e0328b1f808a023258cc15d1c812c562f08ac096230d04586cab902a52c160918f9a86b70f841ad4af5895a295604c8a5495cf2b9c0ae81611c7d2b9e7da81691c6528de246848b0f0a28da572cae51582176c15d842315ce2bd41f785db0f5a405c5fb878120052bd615d8ac115ca2b9c2ed87ad08460fbc2ed8af515ff1dfc5fb4af587de401c3c28bf695cf2b0457285db0f5a2bc483083f10576176c2118ae717ed2bc62ed8fba95db1dfc3c28f1895d70fc47dd4ae78efe1e1482c4ae58b9e2b02570c3ef05a52b763c2913a9227251c4894adb9c7a05a47f9487b914221ea56bc015159d28de51b8664926b24d43834ad380460822567c02304092b2e4058c4c90b3240c42c4ac782ba38f2560cfeb09763fda55ec599123b28e44664843923a2544466408592a2210a041c0850002020a55cc31d08392ac6418885f0389211649f884491cb251c4724aa580ca010c0484a9d838a2354430c8a110c12a6e3c091028183026c0604a9387de0702540c8d921fa132487b48d9897e12f4886484d909a236253ec11f01ed29ee3b2835894ef10dc38a4a75808602a2537c28d05a529b61a0841c94cb0c0c07d4a5b827e023a52ac04d0151293e03291b2906b228441a4a45897a442242fc92910bd290e43b82d2947325444784a37924246942cd4a2f813228ba51ac1610b3528c604d8a2f80ca02f2515c4b7013605d40544a29806e0282512c48d1435288623b91c4943f00dc0404a1b9412028250cc52301ed285e13882e8942b248c47b4a0d880e10641904a09a2ea199243cc8ff10f1281646a88f909a6122c2cc4881807e2202500c053095e14a422449ff807a055c04f49fd8332067419049fb842e4542491c8ff124527de25980ae93eb015422646af8d5e12924f9c3e3241927c60248485089927b61a3824c93cb1d4c3ea86a10f6d278607589d586760c3a41bc07f106e253c41149cba50a26b2464c8c9092126f645488cc932f00fc4b6c0a112bf134c452c8351142235244ac3e106ad209e050882f01020e4e49f8826835b0abc11486bc81db0e4c4d881ad01da06cc401889512e906b60d689bc902f27944af45c9907206de4a8891c825f1f4409740ed8366026c07681a9035b0e4c4d885d7025e428a076c5c9072606cc07690a3036e06b457341b7a1460e4c25081b7137a172c2ab8816836f06cc0d68a3681db263c40b87d1072606cc04c896d12ea06dc4d885d1078e060c0c383a10ff6033c07680eb06c2262c4d68997130e0cbc38e9153114a0be22e4c9cb0726269c4d887eb0b92428a4e5c7f321460e4c09789b0937f060c4f6499f87ba1fd4212496d8366026c0d489be8727267c4c789d5137a0e4c4e581b30942278421283dd0b9627c44b685cd084625c42a691f492db06d44b649f1939612844ea89bd072606cc4f0842507ba27a62ab85ca93c30e4c851833f032d27564e58974936b026c1ec92808727267c1c9898e9347057c7e143939012202c3fb87d1139606cc04c8975136a269c4d689a3137a0f543a987190ba21ee44af896312c2255c4a988970726061c913897113160dd41a9439386c21e1c32e897d07260d4c4c549cb8366026c0d485d70366267c44a898e938f0c6418a81a6912b026c44a499f8366271c85187d7133e492c4da499f933e25d24e3c99f0366026c4ba85d70351270e4b0895e933f267c1f681b3013206341e389c30fa2205c0db818703060d8406780eb01da261c4cb83230e560be445283f89387428c3f0818d23e2205a4cfc5cd133e26fe4ba89bd9f8a268e04d81911d85267e0d9809b249606a42e890a30fae26d24a2c31d084923ae0ea842291c321fc05048af907222a64a888ae912b0f6c2128319034d220604f843f10ff20d445088b6904322f449f883a903b23ec4a788ca903322a4455895c902f25d40dc896c8f53051c0474533928e2202171c0db05f106ee4b08894825f14cc4c981970f5204bc0d681bb0bb2179455084a10056009c2a984f7102e22241718029002e1d7c54486b113c2268c39a820c902f04bc01580270942154c27b87a9035a17b42f28029002e1be437d86750cfa205c3af86b11346083240bc1ad0f52065c09781bb10411c5e1f282ae837717b4014801713960b9c4e38a4b142d06b629987a9035a13844c941ad8a6604bc0cb87a915421c5c0dd8817035a15b44c94817813606a42f985a7036d06b604c85cd035a20640c68183036d1c5e25089cb067e0b9c212881d07ba0f6c2f987170b96154c4ff41bb832e14cc0978aa1102e16b40d681bb15a62bfc57687db065e2c142df8af110ab042450941bb8b9a02642b68819030621fa0d6c5cd013206ec2b68819030606b20ddcad315fe28843ed916f160906b62e68819166e06b44fe89ed22de06ea40bc5f30b4e14cc0978027002e25c44cb89930ada03dc42a896c8a6704bc3d481970932026c015801708d2112429985e50bc217342d381a9103a06dc7d785330b4e179404d85cd0352065c3d485e1103a06dc550812f135a) (ReplayFast.packedGroup 6 0xd6e3b2835aa633067c5185317829a46da98ac0a1262721fc2205311907220b4050530f8c964c363248714a6171a3c25293098ee615d42ce530788ae0a1c30e86be919309743218a29106a2322982c8352607097451453018c86230297fc8c111f94bf621884b109494bee29e84f6a5f308bc0404a1980a628628f8c4b123e14bde29e92f5819213da979c02d041147c630b8b36904347c418740ff88ae20848c140f981fe006407c44458962183c30984450b0616ac33884a4a5e317d410b86210e4e244447f860696771e7c3c9858316761c52977c051041200b407b52ed87be29ea975cb49013d4b0e323827525854ba60b2850311014b9e41592e5a2f64b32906c0550c2e4832971c44b08921294307861309da4b862c48714a5bf45f48c152a580924a9296ec4b525b71e6c3444937906620ac40a917b126d4b6600480b6a5af12c423c8617148d4b56024814d25494b4e281843e92af09d44ab52d1a59a20e441680a2a59f015430b844e8f9f0f8c3b587ce9187181c48588c2a59b0a348c1517fa2fe253a965c7e90f554886266829b129d2236910888ca59302f40368320a58f148c22752c58c8e4b0e372868ca4ef133493b52c18c021a3295fc14d01194af632592bb8c924ae628885210e29255e02386e5048e0bb48f482f3054645e44ab52b78aee16628bcc14b22f14ad645b92b3906a027a958c54302394abe23f8090a55b01242919292a5571cdc3d552a9823e13e407052a7809a09cc05352a588f24a8e035808ea5431dbc1ad529f86424a76089811700654a6e8bd80b4a5331b1c11782f0a52f1df436b86688caf195c2ce52958042023a949c48508914a463be86d70cc94a3e2a88460a51b14fc22f528b851a4a2441c80b6a51321b431e828d118200441295287a44a1102940c14d012949fe4778598a4f7476c04652798966013c054527780b2467293ac0210046476c181820b088a03ea939c935122149c62bb88c8a4df01c414380c2a4db078401952698a321c52931c41b0dd20bc24b4c89d12d149860b2803d0149497e029844ea4b7199492bc48f0b35064e0c98892a493140c221522da45a1c1a922c139048548ae028922aa3eb24ac35451d1809201ac23c8090a36f011c123808ca357100c8fa5137806e027a58fc13f163d2a0625780530a52113a4b5c2a92365258602c80b492af47d4046495584d628a2099c13302820c824a8c2a90181253e02c80b6928f01c4061493f852a460a49ec02d01e9092e31b82950d5502ee12980090175090e121824b064124ee03880bc92730164415917b016d24de05b800904a524c601b91d0921301948d54813807e204a481c4bb226d025e25d809691b302648db443f885210fa221c429088510f6214843c888310a422044578856115a22ac42b08a922ae54084bb11b12276455889c90d322ac434485191562142462c9471189222e4a3888a9143251c484484991422122420c8a1108123064a888c08027254400948e9920623a246ec90311b9214e4818852921724c44854873926221ca49ac9571269241e4ab895491ff255c483489792ae225a2bfc9610afd23ee47f896a913f23fc44f48bd927e22f2447c94f111d203e4a7880e91db253c47d4707927a1c1a463c93b0e0d231649b8706918724e4383457f91da15fa248c8c50921230646184909123231c248488f91821242189c89106252236447831291172234189481191160c4a009c8110025203e4078012a307131c8c14a478092112a4f8c43113e127de04c89f693cb0f4c4f249f5886227d23fac7f5148d119e219846688bf10cc22f40c38136030a8aac43322a913de21a84f6815b026405640af813202ba053c099014d11262188448a2af1ca48ab446588661192230c43308c117fe21b85fe888f10c4223444f8862113a226c4310899112e218844a817b026c05e40ab813202aa054c099015118662188618940310c450047f98ff22a820cbc7d1032d46ee04c91baa2c310c48b0523d8c5208b291cc06b027e0114919c47f011d48ae1908141060603d2912c8a91049186602a84af0a4e186422745838b0a160a90ec43308ee280290dc2a1108d483e1508320925723fc495520d895e10c428d844ea4131ed435551f9809212bc218851b090a11228c5c13f231547d620a91daa3e3014410451ed80c610ac4128839117601fc04080b5016e115408383d1042a47428edc06723b547a620182a705e1476e0348320a317462c07b51d1943e01fc4edc33113b5464e3008668a31700840465175a3b608da8b5d1c10cc529d604c84b702ea29d28a9c46b007e416426a5137806e44da414c8a1105144de82c8096a25b12bc04c91d0a0b32334416809e812f11bc26a4095812a005404b5051886212bc28d80550891405e3c2859a9f77017c50f420f86261c1c8c9888a840f083c00d8206817f026c03782ab017d160e2c1871495032a0426184c522493ece42d81c0946f28dc7fb4fb1942a199a795c18716f12b1e5638fb29e3325043a24893862622ac4494a37946e12ec36c8fec9c6f00b407d4b5b92ca2d5e932874491e3071442ec85d11e12d4e21884a708912d2e71b8fad02be3f425a4c825105b25444164b4187ea1df45fb4a37946e3f4a59dc43509492cde2188055089524a61fa90bc91eb23d449488b2966339040b48ffe946f)))) (q (q (ReplayFast.packedGroup 6 0x1649ee8080a98f099466ec2612171335e6218cd706f23372a62d4c519c6336c1b18ce0a98b531466e836f19b153161b4837b19ad530e8b486c0a98304340d854bf80764a1ca5d54bd888226f426954bb88e200ec03f54b9807e0282a5bc4c1016d52d6260883780b220dc05b54b391961352a58c82d295f233426a54ad8dc2502aa55c87f01494ca601f9328a95322c422054a7822a00ca059c059016552963a994230f12241c4b154a3898202e2a50c4c109a9527e38f938aa93b207c4ae48e1807e238421f549b89761352a4cc06300b236d2a4bc05901014f0602880f4902710a44094ac185a62b0443c93c0a92b45ec8c153b180a24ec407b5493a3b6024aa48c82b0141523e27c9488a91b18dc25f888ea9171b6426b529b80b24a6c415548989b2198c234860108990e360c685310b710e2e1c6838b06460beaa43c043011d52160b2944b2907469c2cc5481a85e11aca3fc8cd11524b4aa3ec06b08c151ee2bb84bd118151e6a3888cca8ef153c230547580c6115aa39c693171d51c6416946f84ca0282a36c3e50561513e416917b289e027aa35c4ad09c551a601f93e2a8cf023c048821d26d951960219382a8c71ed42db4a0994120292a30c40f05dd517e0318454a8bb012423c8908a8b723d42ce5459887e515e47a8598a8ab12e48e35453914a135aa28c03700b2253c05a8a1f00fe0f4408282bd042a24c2a27c0010169513631e8256a89700f40b2809ea893017c22a5447937a10faa22c03f013d510e214803f0a06059404f882b105e20c444788b1234a195c221538389724e0aa20c47f01261574230543fa4060812349c71b0e891a2e34584970d2550f6114862ca87701ec92945bf8ebe16fc8e754398066088c19054378ec21d8c252534980a611dc9a443d387a61edaa1ac01500460832a19c2ad033a0302a18c28f04a922462bb8890a85f11ac269542d885211c4409542b8eb60d4aa14c7230b2a1e22a13c1d5074a1082a12c0712365508e3a987b6a8431c8c196837b05c5507e819877d2071507603584610aae023aa0dd06120ca1df482952598e3a04ac92c8746a8331f5c1e483faa82f1ac43e65415894e291aa09c0db0255504625e84d1103a16caa07c6d9012d503626084d527a202daa05c6470d1d50263af87caa80f15dc2cd534f905e20b4458934f088116062c084a4a80b000404f54038dca1afaa00d3c7012d4ffe13980aea7fb057c9fdd05909a54fe636784d0a7ef13dc98648d9809a23629fac91311ca18843828534a7e7077410c825283bf077c0ee8864a69f017c41288bb00fe020422b8331269d4fc693989faa32f017c2bb9196a7df49f44414865846e219430353ed919a134a9f5c49f0d19219647f8864a7d31d1c93383f8a64f012c0bd80aea4d300e4993450f8a1e1474987452d8a5a49a29f3c95f27cb00dc9f1c15f013d4f869e684d2a7bf05d4990413b829e04ec19053dda536208a248c49127b746942cb530d8d261a343b0930ca7b3292c1034527833e02f228ac64b0c92149c28a8714a7af45f491053d588360bca9e9d29b11954f4642088d4a79f223c46553cd905223529e5c05f25d700dc97553c98c2e09d422792bd0d194f1e45e88cea78b24742cf53c392464f0646984d4a77f229405053bd807a028243ad17b10e94eee265819101714ee60049396a76f45ec05c53b5a2f64e8a9d9c6470d8122be4578440a763031c19051f5a3ea224297fd2ff0b694c062629300a75f483c9d6c1a301794eae01080faa75322a4220460f8b12161c30753a7926a258c3db53a58c7a223a9d1c063098e02d253ec03b087e29f403f51978af615e401d846d08aa01fc083919694fb13e453e5197887e110422a84570a0217d48cb53a18c7a23029b9c52326e54e7e51783e5149d4e760d28a2ea73716d42988460a7330a5405c53978c7a097c12953958c7a094a484c06b08c62424230539380d610cc23f91c4a33b13348ce53918a064b4c9c7c8f5256d4e363be859ea7170ca43a353898536460a3d8c8b3116e1ec441480e181c2001c03f53878ed60f8c3e452d380824b4a9c2c9070f0d4e0e13d80aaa70318b422f533f83224cfa326c64f0c9a4ae2307c60f0c261c529bfca39256d4df68d28490a6f74adc99a9379908223e29bbc92b107d4dd628d937388ee11229b8c4f926df22c421f51918c6e46429b6c151027a0c829b5c82d13fd4da6264888ea41f02f490791b2a6274c4c05242ab85560ab419053678a2e4c3a9b2c065236d4d8e0d181a50641483e1f2920ea6c3011c0329188a6bf20944169136a6bb07bc019535b83c20c82975c15725d64c9a532c14914c94d662a18320a65f12c499748c791ba231a9abd30f09494d5627385f50a164d4e30393519216236a9a7c21722ea27ea9a6c4e70a6a142c53488e2a697014c9a4c4b10a4611229a3c02304154d16902886304794d0e0a481370641461631e826504ae461405153418866468a99fd335267b06fc99dc85f1079478602291e0a673011c047533780ea0c8299ac4cb032202d2999c0450a3e051c07b453b8a7613da998c0b522fa027a295c4b50f3e14ac2d552f5a5ea1c52997c61725854cb630b8a80a657016403f5329a626027a993c12300fd4c9602180a8a64712e414080aca64312e413d80aca63f21fc924531da622460a98dc1e70065) (q (ReplayFast.packedGroup 6 0x52eab16d47f09a558ae25d846f2a5158a60ad9390a48b58a40479245012158a6034806722f2090c04a56278aee5212b12c4ab0dde138a52dc04514b5588e09f91b6a313011c8c4487f90fe4982b10c4d7114a568a566c0651599587e022918aa773232c8bd88cd10da0a349dc955eac3b0414498561b81ca00ca2d0c5a10949586625e84d294ef016499a45c1886a29da16cc4ad015611ec03894250b8224ec271846304460f9416c86b30561281614086909093122c26940e188e200ec281812302b62814414884901c1585ea998096ac2b28e40db8599091e198ab09d307104558460388a20ac1f12fc36584d4ac1b153422f560b8dd6138ab04c42b0aee130c44756078b861f2a963c053258d53f62cc84bd234a53f2b02c4cb27354b3e25892ceac07012423c8448a6eb12bc9ba5601915a22dc458917b1052233c05b8081058a1352affd2d3025557f6027851b2a3555e60c884cb0aee55e2afdc4cb016957e62bb9368abbb1bac24184a709c54e2e032896aa5db072ca79439f873e4bb2505c1072716282c29c523babba48eca4f55f7897202ba936c43300ea49b2afac7cd13e60f741dd46b98d7212923c4c7570f1157ce39087570cb21e1a5a5c72905f12b9e5738b4a81e31cfc07889d4ab6703acad955f184321a7c8a855ef86fe197c3c355ed8e3657ae1998746abd30e1417b55e7866a536aaf2c3330e95578e1cb91d296af2d5c4ac55e1a4ca1d1a0d6c4a3013606b4159526787f21c7c93355df8e321d1a40cc72505f10fee197871906d21d5c1fd88190f0d577638f82f6abb703ac0c055d983760d4aaebc247041157563ab8352aba70f9c3e655d187be0d7aae7c3af0f5957361ef86c0a4cf499c9c5529ba53644daae5c7472b931e24ae3c907128557161f39408ab8716acae0c60109f2110a3dcc75b0f714d7e01b805926be0202a65c6e5299556fe3009328a2ff20ac8bd8833102a45faadec33d061d4c1e2639306ab77128c24c82750d1d56e614382f0ab6f4f5c89b55b587be0d5aad9c09903a60602ad8c7a50d1d56be00580b6ab5b099405252d184ba4b42586c34103a22c32a33c3e528cd1ea602287a8aaf355e42da55ab90822402ad4c3450641569e1d4842290eb02e443a82d2ab4b0fc43c087e6ab47057c05155a1808e0bfc1248204ab3f0b4419582d2ab1b05fcac6559d84ce05a405147a38f461c52acdc5432b3318a419054b3aabe45eca595597aabe21d4168558d809a5632acac28d05a1564e25691c8ab23013413e80aaab1f1274362558d84fa02ba8c3c15b230d50c63219430ab171acc37b557580be11bcaba558980e224ec230818d0a6216d2abad575012d555e03888d32aae24ac24786a6ab0f14c4233491d923a166aac2c56d03b1543e4a7821500b202d401b807f020a0f44a875583893a00caac0c2a928494f3e9e784d0831f01840c780b4aaff051c04a53dda7ba01fa854ce7d04c242a2569c01515a555f6011842708c555ee0358462aaf3240442080b4aaef130402c84d52aeb4f34040557389aa4f3450f557188de025c9e68fbaa2e7010c8b9556fa35a028aab6c25d1cf955ae2af8094aad305cc13b80a6aacf05cc0535565860e0812ab1c16f08260efaab0c24103c20812aafc28d016d557612382f2aab718543088714aab3514ca25555791a6232c49588ed0b6e16cc0c685310186119c143861d0d5955560e4893aaaa712f426b5551897e12f487353ed89764fb29f5c49527d5553e024844caa9b12fc96989bd27f1224e1e68892aa97085c3115549805a078491546238bea188aaa3c4bf2a8b1b2c26b4b37894e2cdaaa1c25d0141550631b864111854c1e031917b11724c1c05b553f8412081c0f183090e2954f625c8283015954ee1f782d4aa7312b446c5537890e010ca0e5293808612cc949501782c215dc80b553584be1b6431e84d72a67210c3315531807611c421f552f949e4e7ca33552d807e10fa31dc5f50c7649cc8a8539b8aee23b48bd93350322015c9cd552ba7e64542336c4b5093e19b42d5552980be115aa93c7730cc1549613580a0944b09ac5125523887e23d647a8596a567166c95988f8aa43067c49d4a2188662882507c209041a0884507551f80e2471621991c4aa3b1e743455413881209141794311a906028a098c327282504a60988311025154362569324a66f00dca86407380e64cdaa8dc4b30891546601e809f114a526aa8bc31f049954561a28152aa2725343a45511a24e11ac8885235838a48d44ff550f866247fa227c04f089d543602c84c12a174f8403f550980be11b403f5507898a1152a82c02d003603ea71bc0511c6e0832a81d251046d54062349328a9ff139c28554fd91a2134aa7dc3db03560c6421054f98db61362a7bc4330949083e2fa820ea9eb01c423054f386821082a78c47109a54d1e00a9346a9df12fc36984d4a9db014407d94eb805a082a9d5c04527560232a74c36517ad517e263945ea9cf2d8c5be80db1709539626084d2a9c7058c04f4447895e111aa70cb83170a10ec5c454df896e05d405654dd82fa03e2a6dc71d0e8d53662e194d787d21f32a6ac4b702fe02baa69c2210121222e19a8105111553465ed8bf306c62f8aa67c055089d335e1be838306e233ea622ccd7299a31041b18c44a99b335c1b3836d19b1532e13a940aa993) (ReplayFast.packedGroup 6 0x2402d8233272e5134144875712695cdeb9b96190b9a4022b9bc429119a22a4a9884f92e6e1734ac688cd2e7606dc36c97390efe3cecb9184bd2e7b178c8a2573b8db23d94b9d9723836e18f4b9c88c10ee615d4b91573b897a42d2b8bc4bb00be5c5ab9cc63d04be1992b9bc8cd11aa2184467839310da048c93480830012015c9cb82870586030cb9ac18d03855cceb66861d08c55cc61f7971eae5f08bc105527389f253b2275c4eb24e52a960268aa4ae5b01c429f8466ae57139cb94c8c729fd5c9e31b8664a4b709a43c2816124b55c963e08770ae4712dc0bd85aaae3b013413e971cae43180421e571f851e096c169571d82f20c1cb8dc0fd283300b410640d181a2203a916c63704be0a3ca18888f0cca0b4cacf86ab0eae0da4274922d28314fce31b88a92a6221b40db86d90852097c147939704aa5b3446086652b3e0b4c9f980090eae0f0c27494bb126a048440855d9abb2254ab8cd3c72c315c5e01d80972aea233446588cf046222a445c8393087e1104a94944924d21c9c8a894ff11ba245ab8ac7272e0745648a89207120929165228ff6adef0c7cb814a45ad225bdc7218a4520215c4e48d800310d64e5ab88c28f17a15c3e0ed9394ae1b21b49ca5705a49e1d1a9cec4bb097a4202522ca451f8d2a9613e9706948b4e7455284bb14892a9655286d909aa234c43c822f149e0a1c9cfc25f05a12a9655280650086023409e939f2e094e76a9793ad273a010cb82570b8082140cb3e570580ca5c12b84c6d313555c1e0bc80a6ae0b5c04a6ec56d011905160a2830129b95c0e18d81aaae030924120832085130a241458810adff23a48b856fd821a0c82570c26915c15bee0ac8a92adf318dc8b556f79c865bd623f952eade71b2c85056f18daa428ab77c6d322955b3632196ccadab011c12496d4a4df063493756ed805a0812b75c30729b95ba60d282ad128d5b9e1348b14a31f097c8c756e580e211c4234969d1bf636f436c9552adc7071442e859eadc30a3c35556df87ea0702b6ed60911de405ab6dd60924ff15dc0ad850324fd5b66a4688caadaf09f4ab256d58606081243bc1b710ed5b4e44b8810ada3056c28192b6a5ff15dc97f546d927651b4a1256cd851e1aa2b48d69108d25b3474a952f2d9f43e42368de4ad9b11a4238846b1bb63a24a97c065008654bab48d6cd08d201c4a12893b07ca118408c89092d215b3623496cb1213011c48456cb88e23652b64c4bd2a6954cea999552ad235a440d556c782ba0702b62c3f303813ed615280c107b60bba54bca9702ae05947da4a97952e3cda9aec20326b95b0e1038a4b05e54bce00c92f2ad8309141818206a5f3015c97c8ad2ad7f05740ab8f2ea08f05740b49046ad7b469c05253ad80da4eb2b5cc3072d715aee1308dc4ad7305bcb5a56b7886612244ca56b5881e0efab59c495093e1a3a814c071127606649074f4b9faa05a4802466d896a1a2c33686909e8b3d2c0b481651e893d2e81481631e95515e281945725a55ac6152819d01855abe2bb8d92ad5b12fc25e9134ad571b3c89e56a988d64402591c13f1645045e3728116ad4f09e43d2868a90ff21fc96956a5807e5a8e9df84d48a8336bc3678db0826f01b40d18541018e04dc08e56a1a0a605947a6569f84f256c2b4ed1c51be55a6e6f4951f1bad5a660af92b6ad2f1314a24569584c2370ab49c3071c6e081c08f822f01055a462348de508da547c87c53698aee190c9b4568f824649a400380dead170914b344151a6ca0544b45568d8aee3fd2b45c065275d5a262cd859f091610ec2695687897e3e92b42c113021a4f02912c47100a2081c106822f005a4f0407e811f09f2020c9129530ad0711ac26a568188d6526ab3fc249011959f621f89bd937a1362b3dc20d005a050c9e05679807e550ab3bc495093e1a42b3ac469238959ce4529542ace32334aa9566fa8a6027ab36c53d0e29067e0cf80c0acd700740188204acd30bfc103566786be0edaa01d66508cd4b264fe92c8822f0aa4323940312d61b0417682ef0182045c1f4833f22d9599608c8320acc71e74a04520989924822b30c7b51831592e01f846b2c96526ab2fc4412cbb26f4b0c565b890e5892b2cc6010ee61a2ab2bc307040d58fe466942eabeb1234b1f528984be4a22505c71f141557be54495f4a99b1c84af743fb8fc20fea66bccd7299950be25d942ea97f11c4a5f544180d6510292cc33524b1507623f941c912312f444853f9897e4fe2125c6cd049548ee194923aabd31c84af455df8fbe577aa71c04129c5509e19b9426a8070aa4a0152e988524ba2924c04124914bb61ed92ecaac3011cab05475898e51d23dcc3cf0f7149ae194926aa8570f3ca15453b8b0e14ea9b9c05326e545ae8b58440a64f12dc993558d896e5632a8dc04f2a35113e259844eacab1cbc52056538f6a307e60e8bf90fc2307ab28d64b09a956c625a95b0ac9f103c17948219042081ab26c06b08fa4622b25c9bd088159261fa82d2ac8f0f6415b56458aee16d2b21c29b016d1a8e35185b6ac831a842db563f8aee1a6c35195532c7b20742db563b826603d2542ca850d79575e02395d6ac7317dc8ad563788fe4782ab2c0512ac94c7e01f931f289558d609993c0ac6710a44405631896623624fbc04f13ed291e23c8a46a82b120ca0a562f80be))) (q (ReplayFast.packedGroup 6 0x592209dc13b1fed1906320857d111d04ee7e3813b0db24042b85c8170f6d5b96aa98df2a35b46b4a92413b82765c2c01f97472a4a20b446697492dca5d6250ac4bf14295d66ba4970b2eaf11ac2388ddaae9304ec01f97472a4a20b446695532e925d569c99008ae97051c5225749ae1611ac7f55747ae1611ac238813b007e37ec12e80a1105a233488893932e8b554c8a0570bae163f1aba1c4bf2d494efe9df949aae7f12ec9a7570b8276404436c803f2a4a559e41688cd09b151b619b8320a74f156c233490988fe24229cec4bd228d4966b3994eea45b0134ab3516b80e2118ca12822928d90c0618080f8946f011c566489180124e5209dc13b1fed068e24b91c88277068c72188910275285631b86a8912311c4235889108d201345668a2b146e37acb578df3097a2b34214916b1b1919a650a8668a2d75cfcac44a37959a5d1a448c4691bf6010c566413b8346390c51b804d22d6224409d922d097a10a4b8596f32e9148b69d3916b912204ec8b5804d00761b6425e84d5119a22a422086032a621c9c46588d3125621e40d9842914563d9c43681b7245a40128b5c8910db204ec01d81b3085217648a184bf0c7a097ca77916b119a234c46586050c0606dc43688a910f224ac91695309123224484f4f618a620634b224891809a04ec51584912dde12f426a88cb11da400c7b0807111213d8625e84d5119610a49b49745222d224649d942528da063411495872c8912462ec900a8277013492c939d274e5d0c25e8891004202fca19803b2e9615dc09d86d5085218f4248888f09f2140c45688ef088219642cd815501ee17bc7b0574ba73a5c2aba1ca2b2e86424a9d3c5d92131224634a803b0a4e02f48d9818d050e4264b8597430daa15dc25e84290c7a12449d08891111e140427d88fd102a22b42db84410c06196c12a83cf0eb64e9aba1c4bd08525d22b85ca2b21254e760269259273a5c2aa57c4bd0aee52ba9ced743097a15dc9ce57438bb24022b85ca2b2001496692c80150096149c21c970b2016586446688a915fe54c2b85d743227149667e492590db617bc8a652598d2a00ecba2974b0bb2450425e973b2cfa5c2c46588cf09f223b41c992590042015c038807f1f02047c0b680f6a4b313e42bb80bd031a5914baa8531017a06342db91b3017e50cc0d9958908ce04ec3598b6d039e15ac0838bf3182a1f6c92c5755817e50cc7c0813b13fa05b4ba9c30301f15d2e5159138ae8b4bc404b4491885218f49d0888f0922233445684d10cb210f2a57d3a12e894e7636c8429274252ba51bc1a31c8628dc7e48dbd2632010c53a8acd08fe4e74ba590930aee5d4446684d10bde5bc2ba8c42927415d2e98c8fc4ae8f54846c64a37809a4044ba3974b097a28dca908df2946f28dcab3c27d2acd5d2e51590112e8e1b64214975320225d1c2d69750ae8f5d2c25e9746aea7364cba48deaaea317646f9574f84d21e14334574d83e203e2ba5d74714ea1b6421490012e9315dc8ba973aae8f4c648045745919a5862ba1c04d14555d064608926ae7f4e8447e55ff828655060b7830701f147764fd91dd2bfd488e02f803b0102512422b962f020e488a31fc63f2a815cee25e84d0856b1fb415a414b808e052cb3f573787b2107a0d1c1a31fed470622091c10ccd23c680b816111e1465e21488b9232e223ab6bc179060e5b5cb9ac02d27815c8e31b84c5111d5c7631b84c511811ec601d812325a6140c0ad87b0add7202c211569180fe020408f822f29d914ee289853a948b147cb7541a3948a5a440d18e42ae2f1344a3d88ccadd34da47ac553b8aee45d69d088cca2e327ec10b812722e9068e0d18fc691cf45c4473952a8edb1db41ae53f38c52119a978c05f097600ec46688cb119e22a445c83932a621104a9492f10101068e0d18fb6a16f414c9698f4c8a77032429d4f678aee4e82144c3af01f1068e6ca901103463d9c1444add8db209a4a9d42898db2136436c803b0c7a097c8b586030c0a233446988cf10f224ac1c98289097e4fca144c6d9007618f412f916b0c022334454953109f2181430188d310f224ac4678393051242dcb8e81b72e722b7485d50b7915254c436c81b72e7218f4214968727e623042c78f969ecf068c7b394ef20253eae0f185fe9ecf068c8088d952b1a1b6446681b72e7200ec45484410c0654c439384f911aa2184467839311a624ac43c886d08525ba4b8b8f670b9a5c8c25f84bd0bc642dc3bf91489ecf1b640db97392d0e4fcc2f18f670efe3eaab8bc12324d2020c0049397050e0b0cb9a8946add31b64466803b1152110430195310e4e233c1c988d3125621e42c68a3727e65c5c7f741a3a022365436c84d92e6e068c46681b72e6e1b64214863d04be5ce4b74900128f61e1485a56e9add24a443c285d721795ba6859877f141f175c89e41a3809a09f446783930076233445484410c0254c427c9693085218f40d182891f2651ec7cd41a38db223340db97390ee6097c01d88a908821804467839325f254c427c969310da5cec29f96e908ce18a450781db272e5134143834d128e068c19082ff040e0cfc1db573b8db223340db97390c7a22a4a98869508520a24b9d858f118212ec7bf573bae2e3dea144c6d9119a06dcb9c825f007622a422086032a621c9c467839310da048c93484ff0106) (q (ReplayFast.packedGroup 6 0x44dc4b081b52655067e3bf83f3071d066636a84d8828300fc26088af12720282059c14108d202cc9b08141142e17b4b6585ef225505062f680b3028225440cc82a9286602fc0cf9263048a0c820cfc0b302820aa44a8819f017e285c13288b50d8e17c49b782f0916b44ac45a91448283404c0598141245646cc060806f262e4dbe12289fca62f02cc50b80c1236601bc2f8931705e117c620a89fc8283099450b80b305420a94915936f0bd217c40a0537184e2504c9644141807e44f4964887f048a3e9cbb58141060642f4a559272a6df285c98bc6f1202948ae1328ff723b31b2cba151c188da3652562c48726c1285e2f68ff70166285c23493612d95285e13286d50166285c1549425033e22d4b5284bb2211285e50b86d5116a17648a14a178daa5d0a504c2712d1527561999502929b24ac469960e923f103c50b48b5897a5a92059c5ed016521be14d92088de7132c44740b39fee02cc2348ac508e21bccbc98dfe8de702cc132803f0daa1bcc435c0a10982514a434c27105d51bce23897971add167639e89d48a6746942ce429d80d61192062c7110f4d02ce2f680b304ca0314562803f0426405401f979d1fed084e7928ec11e1a3bc4bd6863d2f3502ce1388265018a2b14328803f1d9e084c059815502ee029441788b10882180414e86c906a3091c5699316853b1bcc9af86eb045e5daa059c21304e2103c13280c5158a194401f80b3048e557417486c70dd60a1c14e835110fe44ec89e96f90c022b4cbd7918886a300fc7d28fa71f2618f4b7c877d0cca180448d95d710d65c3a14ec5e9042502ce01f8265081e09c47678213016603146c0887f0bd237aa109cecf04e209940628ac5057600fc14e886910fe0d44437821302ee5e0488d435184e2103c12382e905460a9c299835090df3794bce8dfe90d33e2cbce8fa6842700fc214805914525e6440988e1105620bc41686010c0a0e4c4668081045e0cc4103920310d2035c0688c4f0426540a434cf8b2f723e9a379c27126be2ef411797af2ed51b266c0887f1bd502ce514882b105e45ec1c980b2853b09c420782bb0ca21bccaae961d1bca0a748944533a2f2008c8db4351808e091cbb6434d80e6152423340c5958a099476780c52029095e27d87850c7a282436f892d0a660e2c1a888c4818b095c01f979d0d92204c300803f069a03140aa80a5106620bc49188b1087e13e44348d95027e091cb1193ab0606476436391e923b521a601f8155014a20bc458843f09f20e4c419892304ae19440b887ad00b25a4490191d918361f940ea8bf6818b00fcbce834d04ae01440628d95048e588c8c5802100d2019c27c843f116a248c8ec86c723d248aa062c6050576194401f842900b228a4bcc88e1105620bc08f84f9072603e407b808124060314198880f042608dc434894d1fee17a43d6874918350d3612b82bb007e0d348a7829d1bfe04fc12380952f06121c895434d807e5e741a686c98efe1df485885e921650d3601f834d02aa029441989232e4e404a1a6d01300a200fcb93834d123e091c9b8918a869b00fcbce86372e4e1b244928a09106a28a4bd985e91bc9095e01f840f04e205bc18396b5076a1dcc1a680510c7a4704300820d005a076c07e825709f24dbc43757bb8ca2531abdcc6d529415ede31b86c90cc15ed60b190b293a327447c940b380b24cac50f811f045e076405982e8a7bb01649ee57b39b8605a46f557b18aee165abd7c4e10de55eb636a8f24adb35b64b0757a1860e5e82bd5c02d003603f2bd4c82510725142b7fd6ff122d5e9e26094a127a202e27ccc16302d23e62bd2c48f0b2d5e8e3bf8c16af435cd4ab2534f807e4d3abcfc17123155e7636a9790af371dfc0b18a08ae4f1b24b93563587be58d2b7cc6c92df14d3e263934eaf3328a45a4932a853b0a74514577384e2595abb5c40f2ed54c563009314958b5dcc562979788d25e4e1239280aee717c4bb986c71d9e0994bc95795a23621fc7c55793807e3fdcbc8c4c12d455db6ad0976caee72b1420d82472aba0bc412c8ecf1fee0a1c01f9772af173b0443f8f12853b133402c882b105e45ec1c980b5016e0a7403f4ac5958a5e2abc7c0732b371184acd8462af1b01cc8e2578b8be23fdabc4c2712d712b161328ac4af0f232c467917b07265142562cecf158a00fc15d961d08e25e0c6fe578586f62edabc1c29b2ee55876050882f072620ac8bd84c12ec658746fe4ac584ca2b12bc0c03f2eff0284bbec82d119a5392b0ec059129e02d403f829705325872562d6cb007e028441686e90982106c5628d94a30b058c06d836300fe00248c2577b8c6e1b2c33257798c6e1b2c3315777899a5dd614d8937926e0282bb9c4c125b30284419882b102a45ec96c9394a88f511c26a5771828624f2bb7c317057152ae0b494aaaedb45e493d576b84e20bca457c059007e1304a06894f0cb622ba059c18d050e02ca14ec10507a20a74498573f807e5cfaadcc4c3269d2b1602c88251072287c4a7822f2b71147628e8ac4aed3057cbb3c77d0b355d9636596f8a4e700fc220952d0c0249cabb1c6cb097e5a8abb0c22f05ea081abafc0c703555d760b2877d14115d6e2368fba81a3034403f4a6580a22992bacc06514620664a19814d008e5c04046574990665d1e49596cc83870fd40e156498dae) (ReplayFast.packedGroup 6 0x11040aa8601244932de1838259027a05bcb5c840f076a32dc8c287651ade3c3491286752ab60bcc17780c9047e58d28c2cff702de0c1c01f918524571804220921b9162483e46794e4a3b300fc1a7822f292d4616028967a996f096401f8dfb224e3c8491284c10c024ea4bd44ac5887e231e32185911181227eb53838b0d8e13e4b3e475d8f4a12d4348438b8f4a19b209ec19f02822b1444f819f028204f401f921b2c9a0e2c463815d014a20cc415882f102a22c4220843f196e461445c917b0eb9461644f819f02823dfc31e887f22aa440488984a9090e582a65bc89f02820e2c98b48c7807e3bc48578063014220ac8bd85d5266a42d21c5c19f0282084e1238a1682a306449d141419fee067c0a0938b113e00fc0509763105a2334b0c8151228505067fb889f007e028441688cd29ca227c463803f014220b446688131062469465b815d02820e2c09e82130bc63c4a1c5c0cf196e3b3c260838a99cb01acb1b4cb7807e028441688cd027a539477848c78166412c44f80b32f023b7244fc13d2f751d7631e82568ca70f74360438b902600fc0508831234a20b4466815d028220ac419889f0c06181447084292d46194c32c888f09d2142c46b88df103e0e2c3ae8932915f0a84152936c83330a8c463413d84ca204c0cf827103324d94300968b00ca04f490745d1890e138a0ccc265033e0aec023824704e222bc0cc88130c022b4c10481db0ba22bb401f80a1105622e48bd8833102a204c30288e100f218f49ca8257052e43e423f8cb72882494c67245d184ca5e040ccc271033e091c13288130c022b4c0cc8aed1e190666132819f048e204c30097732f1600fc050882d119a58640cc8f1b0ba23c92457c271033e091c13280b31026180456988af15da412a457c0b304ca067c02382471026180401f80a110662054138820903b64e5414391852f225e7436388af20c946160598edca2ab00fcbbb4aed890e462250bc4872afd239ebb986012652055439d48c7854e0c8245ad4e511232294a344827888210fc30084f9026d0bd68c1869f28e9095e263806328ea517c9c4818f266a239a0cfc0091b2904de0288271060e05f4b8d412182be055c6be4009826e0aec01f82651026238405086010c0a180c419882b105e20541c988b1116a067c004922b143e01fc1178aed25d604847bf863d104e3e948c286eb055202fc4b58f9b01820bc400a802300da06948ec4009807e028441788b11066205441580b300e250944b58287118e18f49ca800925d63e9421492eb08f617848e28f932bf23e6a0cfc137116a00fc13280a1105e0e4c419889f102a238427c88130c06181430082bb019e06f490d88912456287cb489155045e0bd4181934d230a285c0ae819f04ae1bac15480bf12d60304178806d07b60c8212bc4cf057600fc8a785e704ae44ea50bd0bb216a0aa450b80c0a69b0bd4857911302ba067c37582a9017e25ac88a82f100da1014a36522b8012015c8d982872729455601f80a111c2204c3028603105620bc1c988b1019e224490d863700fe04844138fea912300fc050882f0726238427c88130c0220cc40a9425050e2244a1282a5054210cc028809b00e225ac49d807f2d22047c18193b1241e59940739155084e00ca45ac03f04ca028409b88b5245600fc050882b22f64c5c02c933525d617547cd53178bc25e2a915c82f11622bb605988c78bc242da45ac03f04ca028415d80cf116a231c767934f1fd5231e01f80a1105e22c41c9882b22f6204c301860511c2488431b88b9007e231c78248b5807e0994050882f0726238427c88130c0220ac8bd8833113e04dc90d85e10bd611ec0de8aed00b24cd4b4882f50baa451445a90b495db19443d68ef115da300290dc0b31f6d4766a36820a918f017c4139697020e01fa45ac15d033d209e45c8429098a5c8cb4b922b232e13a4a7f8641118d0d3e01f9773060e5594300802d08824f0445b811f10524caa09bc1371fed06f61389692826f365415d803f04ca4764a1688e1014220bc418882d2e7e0e4c422885f234a233409b834f24360664b0c934d262e09c445a818d104e4d840de8f3aa6c342d47b280e10b9a42ca413d42d0576476401f80a12e7e20c48d2882d119a486c0cc9619262e09c441388b5928e445488490af0ba205740a09100904f00fc050882d119a586441788b105764764b9f9009104e091445a5317807e028441688cd24365864417839305764764b9f942d0c024be498b80c31e765b0480488279fd6209c9b1534da3b2404a90dc03f01420aec8ec973f01665094821482780e208fc314921a869f099401f977f1d9d05063c29688826f099401f80a1105a233441788b110662054a16860123b202cc1438141069e0a8415482a520c618f412996190012450c97588271f4a08bc09b434f814220bc1c98833102a0aec76e863d04aa094c00481dd25d6209c03f8ec1045e0484bb98931069e3bc239dc051060e5dccab2802d03c61cec07e5317807e055c09189ff265220bc3008393108a020cbb0968ea4e7291408f94bea4c70e3ca504137916a04dc190522b917218dc2629697232e4d328c2c03f2b71285e02891b3004601bc105830326c506f60ab81232d1e46140de48b58606052493948af88220baa2f8c7d324750e3e26088cd1196233c416917b0726))))) (q (q (q (ReplayFast.packedGroup 6 0x130400985e91bd5004e01f842900b204940de843f01a6035c9958013106d174ea548f93116a3d342e985e984b2103caae45d3898236049ee94f0871f088c081838e8b9f088c1a78103007e1b1c37786e50dda17a42e797912f29173e0818223069e1bbc37286ed0bd21b1c2e785d3007e528446688cb105a45ec04f889f2d42055c45a8f92913f00fc416809f02aa22a421f889f25d2538c06b90b3081e05340ec8b6b031a11fc9d19100913f00fc416809f098210a47d288c71f2517a67608f131e1a3c8caa68f248b9f0e3c2e785d3a2364ba47c545cf8982528446588cf27ba45ec1c992e928a237aa1c7cec125d23c4a111c38f1d9e0d3c081803f0446173c050882f116211043008275096a4b142f093148b9f17a42e9803f04b2227c3008441265222b48bd85cf02ae55aa2e7c4b51e9a3e2c0ae85cf1eca3e6c3d284cb0322502c05c829b1f49227e12c84b52d4e4b1434594a904c21e6c858902b217a42ec2e78157216a2a242d387b51725088e76784c1132e0d3c7678103071e17a411185d32952227c300932902ae058c815489f84b212d4962868b048e081caeb879f249a0c3c0f0936e8bd3174c36386ef24c63fdc01f979129420964466882d013e27fca718155113e40aa2e9c5d325e252fc13a84b5007e028441788b10882180441588b922f62f14962942d0bd20bd489454bfa5e25e02a16c03f014220bc45884410c022ef4962847f22aa444a978c5d326c24bc413085ed21614bc612c85d326c212d401f92f12652027c300882d0d164b14466879b294209849d4d0bb0d9e42f2978c5d326c2540ca1645d3807e1b1c37786e527521bbc363942d04b2174c97894a1119a20b4a718fd28ba71bb437286ef0f4a05dc20785d32d6a227c89095ef240644a4b29912aa85b498c9b08f6504c217a4bc08f8aa4c700fc36386ef1f165e44a508259119a20b404f8155113e52a21c7c103069e3b3c09e82bb071e498c0688d94a4c7040c1a78ecf071e52fc931942d2afe36ac0ab93290c025a9cb4a557f80b24bacab5c5e1209550b6081834f285a3b3a1c7d4bf1b023d341c785e11f15498e09e803f05761b1c37792632ad637948258157024955ae01f84c12f22528446688cb119e20b48bd839313fe51446d552639b023d349318f8aa97f52fc2f48ff6a97f5e04a16d42d0d8e088ca5f813d0576540c0929694aa07058c7e9422384f2088aa5fd42d0d8e5e0412c8223295309847b2542d898200fcbc894a104b223349ee882d013e538c0aa889f1fa54f76bc38d80a75701ac23e84608cdb180427c866ca6c305dc20782790f4a0efcb5381f92c9d4bc613090b081a300fc21480a111c220bca548727014220bc1c980d11055049601f8429024948d6175831726c1088eb538223113d093e25d94f1097600fc46688cb119e22a41c992f1088210fc8cb872709f618fa0efc15724690346bcc805901a2525a092d3291102027c417839310561c9c02c935f2656034609280d0802720941278012837b22a4bd44125824a077a081c1bd1d9e040c10993aaa7535e4498ad1552251040e0de803f262a3b3c08181bd007e50b49ee86ef095651046f585ed1b56057c05093a91062191c8d286890ee6501ca55c5d51be55106514882b22f609d498bc4ab0bda016496285d5262e4cd49109142a85b17849eececf037a4eaebc08ff6a75345546fe538b84f20e2a9b7c2eb26c30c5415c518b866201644a780b5042a462a97ac4b50a5616ac3c992f49daf057c0b48ed6a69f00fc0b496bd23fd48aea7f8107196d04ae428812aa3ff1e04a0351d9a93612ecb1592230d2e465a8bfc2792a39285e24f85aa926312fc78e4103837a04f401f8103008a24c40a39781224e121c50b808f00ae01ac88884c70bda41840508b6b177a20ac170917b17d206e405a51558c864552498c13d1e41203e022979e820706f409e803f08520aec7908dfb2f3228a402c882b105e23841c988b1292e1104198872703be203c8bf8103052e0a64498518b820a0f448ff4cb7909a04aa0dec261037a3f4a473c4cb27b906f64738cb72cb606f2473c1bd04b210e412388e684470554adf41bd844632dc01f8429069e1bbc767918b11024ca404f84f90c0220bc1c981bd1b29462e12c803f02aa057c8c588b7105247646ca518b88821804b539000869f04f48084223844640ac2f68cb6844732dc09e834f048e09648c5804504b2418437782ed05e60ff4204927b026a0c841119564a31704fcb2784e101290d3e1a7815502de36ac76e935f265208bc3009772869f32dc8c5922b0956096401f834f045e17b46d59497104a208c454917b088218049629317a442418a1a7c6ef04b2593c1a78daaa4571bbc12c8edd081e0bbc18396b9076a1e54ae8518b996e04f48c2c5ed20c132de65b8ecf230a3f4c8c58ff7116a48ac0be9000a457096444f88b52001227e01f922b113d462e09e9127048e04f445a913902fa096421c873aa30b3b3c65b803f262e42c4815918b02aa461298bd317209605bc8c5c247027e0114ab5918aa62f4c5c7db534d860e5594016814701e94c5e12c816f048e04fc207964f03b20ba4363818d050e5e9a4dec9bd088132de65b8ecf1fee0e3c6ca5185aefa027a1c7c4c1007e0e3ca784cb79fa6096401f8307196e3b748258dab09825ea441688a9013e) (q (ReplayFast.packedGroup 6 0x234c465892b11da28541438947031a59148288e28952b00dca3c95468a3701c40048a21001211cc6bb812300e211dc231861d088e2a546c7444780e211dc23194f50a861a5428d8447235e46c418d81ab128d363e365954711a62354430892b037e49bc50a4d7780e21b2c25f89ff2ab220b44669553144222fc89844739f16363c0cf90f91d2a35dc0388009144210e40cf912108e6446a6bbc8bf001117ee2fd862c917f01549ba425586d20952239c15713fe20c48d2882b0c6e57e495b9407085e002c21685050eee4bac49988bf08e500260cf88911fee1b2c0048ed71ab235dc6e389ff00e220b446695532c1e59d46e64ed7912236044488ddb0d9622440388d63027a27fc234882d2ce25a72004c0091ee200240cf90c500123fdc36584bf1cf627fc41688cd09aa554c234951f21c500267fb889108e200247214b4982b639da0cfc19f1f6d2a061c988d6927b5dec49188d3012d131601b846f098a25b2257c0372ec5067e0cf9450888b1804a5e434fa36a0fdc2138208833f067c222804b27060d3c25991b9258e09643008ff7202218dc49e4445833e13147fb846f069e390c9f39001095e026c540815d088a3f4a540c46f120644dc367882d119a58642e6973c895f11bc26293e7006e12bc89c960f0d965d8c467890304b209b41c9815511ae42ca257c46f085614a454084af0c022d240aa90110c6e583c36596d9119a15d40db95270b552d2648186cb0d9e178c8a6493d8d96585a1a7c34f1fbd1116218817d1402111454048db8c2e12c496348d7806e0c1c028805f1f7601fc117811f110324f4ab2457f860e05f450085290ada03e21a7c19f0afe0d3c3aac04b1dad0d3e2bf8643033e3fdc44082710eaa0d3c74e475588da017c9f688a90ea9220626288d6869f09c402f817d069e18049394755860e00ec220843f01a6180427c81552d222d24a22457f833e15fc7fb804b270646ec32184c50eaa235c7e847558c86131446b80cf0eaa44e22bfc57f1102236c41b95b9208f098485948db8c86131474e88d788da52fc26948818afe190c236819f019e1314215889121623a54004904711025114994882b105e1c9c45c8393116254a4b4b861f232e4d4a2bfc19f2a061634321803b08da033c262842b1122390c00493ed11522304a9884410e4e13a428588d711b6242c30387030bea15fcb8c962a8eab098c3aa5503aa0642c42c6846d033e033c262842b158e38f44409445265220ac39388b92a525a5c30f9353a6a653faadcc03b08da55fe050882d27d91d5601d846d08565d94b0786050c06233446581b711525c7445c977b2a625a5c3aa84e92e51540e236813d1d2952fe46688cb119e22a41c9919689a3017c04b93cd24d1067e7db8f3b033e236425b963123863fdc44895b909a211ac6e744d1ab7255fc2628deb09a2233445492d31b154f262a685ca833f3fdc44893c9033e358c23584c500be395c716962d24d23a741c988cf27f2178c75753338afa14d20cfd3c91122067c9998d81297e13140ab91530d9e178c6ff54bf906e37aa999c19f266552a637694be833f11ac448819f2b7e20dc9b793ed1f263e8ca818275295257463d2866cab7f13147a694f12ad72334467882d11520e4c89b953101ae58ba9e4c891279255ac6b18e2d2b7311bc02f84c527c249a2ab5d3c91cad4f2e4678096a7931314448956b2796373c9e4957f2b7211a46c0955920a237aaadcd57f2936233441689ff1b0155fe3658dfaa79309d430b92cf23e212c427c851b08d204849e49519293635f446692bd14721a44a71c7730b3d4f2602a84b10d8e4f229e5c4c508de4f9c9e580371ee23e4ca71851b259e09947d1556b912236ac23780372ad641841329762aad740dc02a92cf09624f2428d86c72d42240aa81c46b098a265aa71c46f098a4f9c9e596a30d9e3e4c2f18fa6a97f1e6c3454693a4ca1a4aa28c8911b2951064488d62a85b1b3c26b53dd88de43429b7c46d27954d9660c94d917414cce4488daaa62f1df4bdb4d8f9122363a98ac333046d4bc63c2859ea58b01242428acca4c711a4ac45225890a1ea28fac6cf21dd42de42197789daf09dcb834d8588d6444a5b5c48f0b6d2bb62ba91f495cb12fc25e8ea6918f057c80148b583060efa457c1db15c9227e0be93328cdb00fc41688a9013e110421f81550cd922469b288af149d20de448942e8f470f6c0d547978f2e1e8a364c15f1f0d17a60b783070769174e76b8ed902ba3bba28bc517019203da069c30701a5173e6c2815f1b210e3e5c68b810fba2e4a1a7c3072449034e02880d28447016493441bd80ae2bb2092d2f30207091411f832081a7110421f860109f25c6a068d2f314f9004e081834f04460e3c009813d007e027415d80a1105e22c406990b7024a21fc06881571bd65e0488d8487177a2e0c13c818a824b00fc050882f1162110430097811f1612aca2086c9090e4554b058fa481a7049443f978101a50496bc0812480270e3c2e78223069e040c00940d38bda446a009c0d3037a4ba488d80132cb637aa009d2e9027a0aec02c801325d6132c82985dd226106f60698f8b037a596c6c041bd9f26034c7c58259037a3d340af93e5265220ac300917b262d06f606981258bda3e2a069c4c10ba64ba413090b301a6414c4af89fe81a7174c97482bb027a) (ReplayFast.packedGroup 6 0xe061c08a7107120e0c6804a718702338c1c38cd887030df41c0837919b51e363ab95d90f0d1e2e10a82bd046d1bf63c586fd0f19298e19c8320835f0f6c0e781ae94af295c1b58385070631ca52bca5718c20e2467e4a5786e60dc46334a3f870a0dcc67d4a3d947a298c51f82c114ad298e16582bd151928f65388a3d058a298a95ac36506fe0ddc67e4d219a4e348495a8d24ac7301ac23c8049254a02442a8963905395dfeb0c93d126695df699a93d12aa55d5e024847900d6024a7b1c15f02ae3d8a836c26120d9349e3d98d26addf1b64b7756f38db25bcab78c6d92de15b3ebab96cea82709c4a0943fb87860fea980c42b2601092e266824a83c718440f153f186864fc2bbcc4ad2c15335e3958cd6a2ff1bb48bf55df8666577a8f6c4c723d9534e11594d28c77181431d55578992555a945c25f25155dde3b384a4a80b1204828539ba73655e44159404ad3712ecb4d893eaeeb11fc3d453d3898201649e994f081ff018c3de86c10d7a0a1c30e80feaee7132c8bd888f00164cd2a19c095252a07c407a52c9817e50cc9644a158d962852a44c311106620b427c8923119a5222836c26504ba41b2bb6c46b2f014efe01f846b277d5da6947954eac2b470c9fd45ff89ae585446641e383c6189c2ff53cd89aa4f34995576582da4a9abb1cd7d02755d8623b91f0aa1712ec237950aaebf2a1415757438d7a2a14595573f88da4c1ab72c0532dc94e662669398ae7b1204afe572984ca5dd2b93c77d0f0a42f294ac0192529520e281816529064982b91c13f02de07628d4c16523524982b8dc6b507ce1f2200dc02300360242b8cd62d05615c3e95a8d212e1b4ad4b874d279a4e348495a970c9a4f1f643ee87d51a4d5c3e3f18d4aa56b1f943ed92b4ae1b1f643e98d22a56b1f846a44443807e4ad422156e589025b92b83c15b267d5be60bc953cadcb148c5a9536ba6d620e2b48c8392d211ade35b82290bf55b66b4c815f26f623e400096cb906a4f8ab5ec3ef10e948de0ab923713fd5ae6300844ead3b20b4b4e56a187e60712b4ec03728dd4ae62fb92b8a5b309ac14692d8a5c710c400a801f25c55a6e369917b1196135ab49c87905a522ee41c88bb119a5a4ab4ac01500ea46bc225569385ea52828e3c179238d56d631b86cd2dcd530eada94c2ad230a3405c568fa77213529dbc82b051a4edab45c4d7119a20b4a9356898db2135c4668a39036e496aa56c79d295959ee13595a3106620c449191a52522123cbb4567584be0a3494888772c91596e23d84e2aa271b4c93ac4bf09ad17f611285fd0c5d495e05188331062248c8d28667a4ae199a294c529101d49160229245027e588c123927491270414449951285f30be40b5885311094fc6403874e84770bdc9f7823a99af0c9c06d82fa98d317d49f84c45988a335c6348c6106ca318a634c37706d631a2b29c051060e0832087c10d021e02f2324c7d317ed17fe32485fea8ef1594a3b5637ae1a20e2b1ac6d5217958b68d983e5017947ae8f596a11cad47ae8f58e9d02ae3e4a8f5c15b23d558762dd84a4abf712d43cd94acabef05b4992411589e6045406653ff809a4ffaadfc0592bf556e65d68ba9058e2e92a93c25d2b455006a00962aaa3f125c24a950387ba0f5c3b854bf80e2118a8e4c4b3239152f630e96cca91b53bc36988cd2d4621b48cdc00323355206260894ea8f32244009545989724722a29d3d1271151460b9953ca89f09748aa45818c8e12d42c053fb912204ea5fdcbfb0d3a300a9dac0592abd4e9e020962d0a06122ca2c536388e25e029a9c4bb29014bc602180aaa5d730545568bda89a311bc268527388de49a2937cbd717be0dbc5fb51b58a46546a8cbc8cd289e232a7e8c46b00253eee9d088389daf0a6c3218261126d38ae13091549b1f4ed44154d8d809e4dd263bc471002516d625a93408aff00f49fd44af98ee0dbc634444796fe2df41b18b8082830a0cafb4137896a4c343cf868a8013067c0048ff7026e3a244488d8d088e1b2c25f85b502824402223c891088e35f486244479b8e5d5c09e4141940211a4257826d0afe3f3a09bce43026e01c47fb8a21088e01c444891c508d205046c544478d9612fc2da8d7d0b9a436a09bcff70012390c34a84470d2a224454a8ed7119a232c4168e2b00e21944448851f1b1e05f409b8271148a1cecb1c93a708c53b5e36596e49b1f363c0ae8d889c5751bc002803f291a37342bb8dca9b1f5114051826d1b8135f6238813c888f014c03884330136111a6bbc82b28d111ce038823f048a11ca6adc85b037d146e0b092f088e74d8c05e44478a4611dc22684632afa46bc8d8803306365d7c4a34009833e224423984bf0d9600242238d791ab627fcaac882d1bae2334aa985cd1bb1111e004819f08e63a2425f86cb0b6a111c28d85cd1ef516d6a2993e48a37111c36584bf2ab2173488044478d96111c01b86cb1efa51e4aa9444793fe20b446695532211002600480711442146c2398009033e1b2c44884771aee35fcaa985b50aee111c6be4d7788ee22446bb8d61088e357c2bb95470b6b01c4231861d29ea14c436584bf11a6232c49588ed142a49bc2da4d7788ee1b2c25f889113fe556441688cd2aa6111cb4d451b80e20024510851b08e6002403886cb097e11dca7a84630a62187454a8e2b2aa6))) (q (ReplayFast.packedGroup 6 0x197c8368e6692cf314c62686a113ca19644b386dc989331cc1288c509597489cbf28c7b011223c403b970513aa0f4c12d8c7b011223c45bc46938d2625921e9d06b189231b46288c53188630fc62787d3217a0f4c4a995f3159531b69fb906a98b32e445c987d3171d315e15e8b76989341ac300833b0e660c3c5bc825f21721a2c40381430845275604488f118f65f94b828077244e27548358c570e6631240fc93f127ee30fc61582c5189931266368c5904a2312262bd06b01e22e240fc8c5727ef09747384c5798a2311c6298c43187e313c61587230fa60f4c4a095ea93ab02244788c7b244e0cecbf1873d061e050c0fc80770846202403b842301e2489c63d808911e24fdcbf28c8928aa315c64f8c3b13aa314262bc7d118ae536c61582c51595536e1b982bd185d515662a8c5d06e630fa644c71d0e46327a478c1d12bb5022603b808911e207442f18422941b197c87549d5857a2752478c089096e295220bc33329b5022603b808903ae108a044ca0d011203bc07897f72fe631ec20b88f09853327c6148c3b1912586c64248f187da047c2b685d728aa5384478441783fe029a044c33b141a5fdcbec8c7b02a629542498417009a0264044803303d6029a20bc33b061e1cf407897f3082d5fde0758184af970644be556eb83ae5baa478d0a7206e438c86d88f121d55fd625c868898f701dc0eb84230bc6075c63d57f3889e07fc4fb57f1a0d605a471a4b31966242d2bf2c3d928d95f7e05e82ae8f47072c3d1422787b2089ca3657d986760394bf253f380ea4fca618cc310fbe1f4c64e55b384a2316aa79c4b711b14bd64488e1728f23be27d7c15d1f5d49460f0820880ef15b403b95b312e2026497a4077867653cc187814300ee0b7ca7989e1254e0b9c15d925093ab08544ea525181e25f6463e8b77170a2dec5c78215262a0ccc38e9250afb3201c90157c382d24002b94c4cd0c6e5ca2b1ad0a71b8611c4be1481b90363d947388165216553ce39e807705ce0b9419d830d15a6075c8c48152942f125c50b54cf96f22dfc1b98b90a7ef311c635837319094bd60eb8c7c958f2b1c5f3837117912b1e1c483751771280656390b080ef01dc39e830d1401493e0b28f70a453004c7214a0181e227d419d8a01254e075c63e8416940307440a9824723122b4c139818080ef0cec187814300ed101685c9635216101de07889e100ee0cec91485e1080a0c3c500924f254e31f47ef92f5298e53840ff8b78a5eb358c2388e94a49f4a9c63e8b82a4530cec0a3830e880b0cec187807701ca27840788275080931f67218fd302ba3eda202c4b5080a4fac2ab93f6880b18442c192f480ef0cec1878147080a01da62bcc7d06e631c462a8c57185d31f66158c3f189e315e10a97d89863326c64f87d9194501de19d807729e60f641ee830f13c203bc15d874f18ae4ffca9c9323236a09cc24b86c1186231ee7e997f31f6d30c661893dd2afa0824914855708bd315e1f6811f1b2a3edc8008ab11c8530c663c8c3118ae31ec63e82150fb2493a03bd4f313c203c417081f900ee4a9ca678417a9c23f7a202c40502060cec187814706760c3c07289e12fe203bc20b926d01e25fd40ff89f50bd64f745c1524f98f630c4af2924f26294f76b6797df27ba4312bfac1e105da0824113897326b95fc64f097f0afe7058480057f1a54e2b9a97ac55725e95fbe27b87710e295fb621897eb8cea186ab82c3dd28d908d6199970504695fa61ec822928d9533e2018ae680ef091c19d815301ca08fc0f381f70862533c2268477093200cc03b8fb514c55f9e4f881529cd7098c735481bafce206c70e57e782c62742bf2c30f0e1a0332bf1cc8f18da0dcc624421f844a087abf0c0131df1087e115821eafbf5b3c6e757d9a62a1c64bec57dd8d9644eabedc6a52e055f669278744afaf1a3c30d57d580de02f2b0dc10914270ccc509469f8d3e5c0a2adc55b08c6152a10fc0ef2c35086e10f821aa70b1d5c1e7942312c6097c9c243d38eb6270c14783d2aa1f00ec265935f25d2027c4178393105645eca8757d3829a121404a523380d605349195487829a01ac23f94868ce719cc3d657d18d6a0ac2be7c64f09495b2eb6588f8af9b15dcac4537fa6fe59060c88577098220e446688fd0172590426b57cbada2056c47c8861037d5f260ad937a8cab1954a0357c78efa501a2bfc46f0afd4e6e265939a91cf064447357c5a2fa4cd2988c03f26224cd234bc6972a515f0e0098e7095634f940af8ab0af8313049dc948aaf7f21b49d0828f00224e5abdec191273156a603280bf011e0244b16810f2b515eee85890a7215e5ea4738421b843600cabdcc74b171d5ede38d8746af671d9c3e352e3944211dc97180750bf64a32bd7c42926d15eb62819484af5311ac09e51a38136468abd3c48109c54f169e284d2af3f169c1d687ac996b1c4c387858a8ccf28e40db8666994f32cc65386a119695e760c89008af371d6c3db4817902e527a4b3c92f12cd5e662bb84cb00b24a2a9abc4310c1e4d5abcac82d2c7d5e469d1978ba7a250babc1c64725f95e060aa89f6ac0712c4b0156278a625766265815f2735542eb02944390564f9285bc0632efd33f60b2857e99f700545a94ce3a16e551a66dc05f2a1533662bb84cb28852a36281962694e30254048806926d9) (q (ReplayFast.packedGroup 6 0x1e8c6538cb32fd21a746574239995631b4623880b00ee10043e881d7147a0e9c19d88631282105c6a282cb0e26054c03c946d042208e2389ca3d00ee0e9c5ac83a310161fdc200841119a21c4c623833b01de03945ad825119ed32ae63687f700ee1f442b18a3d07220e9c1b08cab1a1a34f469c8cad12825792656c75b0376270c4b387b9198232b2655cc6d0fee202c3e88563147a01dc1c883611956342c6848d0f0e32577c3a995c8995731b462387f710161f442b18a3d00ee0d843ab88f11a6634ec32e86fd12a606ec4e189670f72330465548f180ee1f441b083330e3223c43c44c6d99a21fdc40587d10ac628f403b8391074e0d846368ccb199e332465f8ccd079e1c64a52869d0d42331cbf48cba99a307e40434c6d988e01dc51e8391074e0d846364cc38f7233062d687a298db1fdc40587d118da33146618cc10cba1c8c3a28c8bab8e1bf2636cc6d19a6335438e875716ae50a2636d42b0eb6226444e926512ba50a4668871d0e89311e03b87d103ae158c51e808707460e941c883a706c2473c0fc85e318da47ac6278c4718a2310c6158bc38e3a2f0caf541df9eae398c0ef901c98db01dc1d1808704060e940534c0588da43fa51ec077060e28f25adc3d9044e50e251ec0870ae201dc19d8a3d16b6054a5dfc2cb21251fc61ee87f108492d264638e4f169238925adc20303f229c42009202947b489c03b438b8ed24682043c563010d090e31e9674811312541ed83dd0b95021e043856d147a03bc226807701120e2c1d183a5074e029c5ad8e39177e090c32f8e4496b701dc1d28087074e2e2460285951821021e51e80ef00ee022404383a3074a029c71f4a3d8112021c03b83a3074a0cec0eb815318163a7403b83a507460e9c5df856d0676075c0a98077074a0e8c60597e71c6602241d38a3d05762d6c1218c6d17212d6e32f865d0efa396c5ad8d2f0b2a322a72dc4011cb638c40ad8b88947b0cec03b856d011238cc0eb81532fce3ee432f865d0efa28f4200924387fa428a51ec077074a0e8c19d81d702a6302cbf380890ada28f472e8e2116b6140c6974fb9874a0e8c60583a7147a39747258e210a06056c6424e3383ae02241c5807707460e9419d81531c8a302e02180a69813202c37d4bc3ab8e1e22506c7230b2a1d5c19987d32b95231e4638f6d02ae40ca463c15f02ca3d1a284c8c71f71022603b833b03ae022403b83a7074a0e8c2848bbf03ae15b41c5954f1786051c6048b91171253845064c0982be05947a1826b1e9d2efe5e48b790b2a2efa5e1c077147b0e8c73349f588da04f2284c1d71c6615b403b83a3074a0e441d38361067614244fa93cd171127d619d807706c20e9c1c883a30ada38cc2848087071627d45ff8c09183610ec32f945493eb1c6c19d807706c20e9c1c883a30ada38cc2848087147a09ac32f865b0486302c60b89f527ee0b9c3a48333176127d64fa9072947b15b40eb8077010e0e2c1d2945526365382284c1d7178e2ef45e18bc9177e1c6c21d8a3d0fa61f7c5e58bc50aae267c5e082e709ce2e8c284833314d2490a733c2471ccd51564fa90dca7ef25244a1890b14d2182c3828508a79b099498dc087071601dc82a8157060e3e52719c077067638cc8e78153244f104c90151cf860e01da719c56d00ee0e8c733920308025c02648c3cf0d3a529251ecbc9178e28f43908b56991f13049e64c8d827641e251ecbc917722f1c38c87888e273f1c0d68a3c843f01dc18580e501de0e8c1c883a72fd251b411283c10e261dc42e0821f147a3f1a389c4a32b050f06250849b0065090e6058c1108763002043c0770746275438981d7074e16341c583610676021c01680e50ade178c2f085cd019a1c448e795d7084a1bec1e083d9048631fe7218acb84ca4042043c557010d090e5da8bc517922f1c5e586a10e321f54a52408780ee075c04383dd13aa0cec3fb842504860e8c2b68e66810f01dc18480868e27010ca6a43d3a06e055c7b8408780ee0e9c1d2856313aa285c1d1839115961c3c21b8713008e54fc1e98087094216aa4eac07703ae2752565c5832fdd0f4e2498499010f011c043931a871701dc1d183a507a6158c1c543d380ee0e9c1d1868b101615bc1d28c7f2e0a2b2c64885632cee194408f81470aae27c464783db07b2323451885cb22e61b8c25586910bf638cc54b8b8907a62e2c5c98b7b04325f6a719ce071c3a38cc7208e3f2f9638e2733c04715a60242648c3ff22f12b2e63f807715960ffca364c8f98fe51b2646c9e90be531fe03b83a3067631fc207830703c2575c0a946c98d923d2263fc077074e0e8c345833b06362d6a63dc49909461a42636ce4f02b63892626c493093a1a4210dc1150435312623896a496b7075c4058424959701dc4eac33b01130c1c0a94077867601dc044831b03ae107210dc4990926086a4b3c3cd06a523c6af089588d274994af243d3970a1c745c740c380ca030a044c0770112075c401842281130f4c04488f118f651b4bf2970500ee489c0eb96eb08461f444048b7b01e20f040ff869312ce324463f8c8b191a27946448b5a92cf2e341e081ff0d262e4c4f2896524ca51ca349cc73194631746478c9b193e1d6c35086930f6d0f4e04488f118f65f94b828077244e275430083d328aa2b2c0eb96eb08461a2c3e88c4912ce) (ReplayFast.packedGroup 6 0x87e1998417186257ac10f8949128649f4483826f2482324a11ec23500ee0e942008c2d00ee0e9c1d28c5d072231543ab8a3d18b61c640eb80ef06c20cec11e8943120e189415d842507ba317c12f87d30f0d189603b83a5147a316c1d38c5d0e3208f44a4927d066603bc11b83a7074a3174108970518be1f4c921946c880308d403b83a50722100220bcc890e323212200c25116fd0f3e4a0823c846b01dc1d183a5046a2de211cc3d905be109211ac07707460e9c5e48235147a01dc1d18bc6846b01dc1d18391177208d403b83a317461d5c391807706c208e44b3889924ca08f61998748847301dc1d18361047228345e5423980ee0e8c0ef8b94846b158c51e807707460e441b08cb919d2337c1998757046a33ac3e9942b0d26226211ac56300ee0e441d18cdf06c25c142ab81df0422339c65283cd12ce0424b6941df8b861e8a077ccd103be08d4077859504721fdc03b84010fa2158c51e83a307220d84a36821113aa01e411e865d0c4a0f3c65f8d0b2bbe0ccc94143cf879e1c6469d8417285634c444b97e912c6279467a43cf8eae1e1c3c68959079e499469d95df199d189616582c11996333c65f8cbb0e325fa49c2869d198d08f665c8ceb19d2337caef83330ea61c641e789411292250c4e1927d120e1edc11e86cd0f0d105e1e7869d285625a4a1140ef80ee158c04383a701de105c0fc8ccc882f01dc1b083a70ac61f4407783911a1a1fdc69e8cad128228f4af28d3881df08e43fb80770fa228f41d18391074e03bc6708d1b1a3e33443128cc481df08e43fb80770802075c51e83a7082e352c38e946d147a01dc1d38d4b074633bc043833b042203bc0fc815319aa01e4165925281df01dc1d38b5f16c20e8c677833b01de03945ad8cae882f08e43fb880b00ee10043e88361079e1d6c3898941082e1edc4b188972855105e51e8077074e1a8434e8745082e33dcbf48d408e8b01dc1d3833b18265fa48b68cbc8e2706ec4e18712847308d40ef87f710161f442b18a3d00ee0e441d383610e8a08e44a081bb13861e242ca8d490e26345a3c4cd371a121d6c3dc89670b5a1e8c65447459a8a1654699423980ee158c1d3880b04721f443a242398e3a1c6469a423580ee0d841d287d110160e9c1c883a3147a158c3fb821f046a326464e8c9b0f12250411c4789837650aa11ac07706c20e9c1c883a5074628f42b187d110161fdc10f8235189e314462987190eae0f3c3c4894113861edc4f2869d187e5fa462547898e8a313a11ac23500ee0d841d38391074a0e8c51e85630fa2202c3fb821f04de327c6428ca319123c6436fc75b079e270c12887b718ba1a74bf48c9684df1d5c32e878719121c64641423580ee0d841d38391074a0e8c51e85630fa2202c3fb821f12b2256c932892f046a09bc3c495df04a2316cbf486de8f1301dc3e88563147a0e941d38c9f082e321236fc2cb2bbe197464a8ca10d3a1b72137cc4f2bbe314211ac95313860cec03b8361074e0e441d283a3147a158c3e8840110161fdc10f826f046a314c61583cf284645b434e8c4a84df30ec651916d079e1d6c3db869d192d08d64a989c300ee0d841d38391074a0e8c51e85630fa2202c3fb821f04de30f411a83cf28465fa434e8c3484df254c4e1833b00ee0d841d38391074a0e8c51e85630fa2100440587f7043e45b41378c9519420f3c34e942284df256493282398e321d1210fcc4318de31cc63a8c6b18e219743a98c8916ae1e1a0efc80b0fa228f403b83a507220e9c1b08c4719a2077c10f8c6f18e631c4617865d1916577a10fc1df19a2311c3fb880b00ee1f442b18a3d074a0e9c1b082391132225c44e926512c6257410f97e904de1b7c61e8c3b13ca30b236fd5e52b6509be64c8c8119361c743c4421f8472226493281df19a2202c3e88563147a01dc1d2821f1932320420b8c368473077c668880b0fa2158c51e8077074a0e9c1b082391932320464d8bc3186d08e60ef8c470fee01dc1d28361043e5fa4128942b18bd08d61288c2c843f077c66887f70fa2158c51e8077074a0e9c1b0821f187230d46198c3d18761c74648421f83be1fdc3e88563147a01dc1d283a706c2087c6448c8311e2321210fc21f2bd625044a189c3120e1e2464b8ca30d3a0f3cbcd421f992a327c6488ca083bf311c03b87d106c231b465582390e46087c3ab878912b2254c4ad92650376270c439896703be1fdc40587d1147a08d46588cc31a8d08d63e895ea83bf0b2c32e8307188e01dc20881d706c20fb408f85e304de02740ef421f995608e43918c6d19a2311c3fb880b00ee100420887d103ae28f41d2839106c20fb419d811f0dbe5fa4a3682110456087c0a980790bc6329c11a81df1a2a4c8c32e9094994f0b2c15e8cf08dbf1c8c36f8d1d1a3257ac32e8c8a8dbf1c8c3a9942912b2256c932892f2bd6344468a869d0596197436e4239995631b462387f7101601dc3e88a3d07220e9c11c8d171a36347c312c2cb0666105c4a08949240e49f44978ca719e65fa468982170d3a189411e86df08de15b46834ca78596085498a4239995631b462387f7101601dc3e88a3d074e08e40dd89c30e26352c20b894924fa329c657c25119f1329e51e8077074e1fdc6a5880b1a92311c16597e91a86085c98a471380ee0e9c1b083cf0eb6259c3dc87b70b5a)))) (q (q (ReplayFast.packedGroup 6 0x1624aad416382c63dc269ec46d1efd34ee83d828d1df934e685e8267214534d6bf08ee69a671cd43408671002e00743088583094934c65e28ba3058a2ed2317c31b0c5e2a12643c763190d183e30784b1089534be2658577251534ae366826b10e60a5400091ac9a3f5f144ff4d1d836e28e43be97a5252130ce1a28c32918b17d44624d1b997638d22d4c5a92555346606d88189a2f0cfc173899e920f197c39095ed1292250c48589070c0e1c0ca664d1584fa27da689cf450d36387c0b38e529a23216476e4d0f84ca3e3234dcd0f1ec61a6c7374d0f9e8a3932528c3350e022942686c3db07b20302426c105078e4812096c4e7025a21342864d0b87b20b6c212478b8e4a0bdc9f7878a8d3f086434f47fd8ffa30e237ec6fd293a0bda098c107026134262d387ff1659341e2f79202873b0e7444a4cf9808a50ca170c33f05c2107a67bc33f05c2107248ac1231229226e39793f090a752c4051416babaa05ac429889a99eb01cc2334313862623a429c4b27864e2c9a679cf37196638fa40cc327103133c62ca8f3699df037406b89c899d73cc46598e3884771ca411d4b278e3e2c9a674c2290641339e35e82290d81338625886170d191a6e0ad81611c4517f62fe862f086e00ca34cc57709825904a3d869b0d3202e466fd5ab0b6d08961908103108e08941024cd5878a08541959344944b1b643be8a248dff12cc8e3460d84d60a3496c863d0006000412991772abd182630486ff0c19334e2f6903698830dbc6204cd180922d4a667c04724653336ac98e428c27184c94b4ccb8d9e3fc2664c4b50b82160c8d14cc7aab603245534cc58f3a0c1c13f9562986708746194cc384fe1a2a295c03f2a49087e3d295b10a56087a660c5850b5528965128cbc997f12f465ed525114b2294a454631a2f618dc447800b233908ae31891fd045646ca659ccb3197705948004cb9919a09643364cb382ae32c62f28fb6995f0b04a5a4cad88e23f7a655c6710d021292654c7a5043d183e30797829947328c3474ca7994609fc6264ca584fe594a651c7950f421702479c48f0cc1216636c84c12d1d1ab625d846f09a502be25b80ae8ab704442ad4353879a0d4c0ca885911350a763da92090d5a123c30e85b30a620a72424c1e325ee1c522cbc8b31162469446788490b2d166628184290b3223bc479888f116218d49609248994315dc37946698efa19a4be3473d8aee53f200dc2471cce006c04a82050e7a27823c4c6370982099414d8937000600043c49394993f09ac8c8891b124a45ec41a919d0002549264cc5b7050e1ecc3604c9780b2130401d84712c013256238961911724762649c8b1119e50ba648c4f308cd322e93685fa9913161c2524c8789e2556a642c48123e1320e5c682cd170114ae24f852b26cd315e01f8c5698eb58b40d54c718956467a637c03b250e525a15bc315056d31b603a862908c531ae37186c098bf1214a974c5da9de5c0cb154c5bae92550a62bd307292124862bb92970efa4f6c4904c5580d611fc8c44b158c7a098c58a4c538c8e1b94b4f4c4f80be584c0404c4b84ba466caa14c47a8ce02f261fc7950e2930f68d9806d05da3ed40814c3b96ee2e341678b808b4b0f1c8c68c308b4316942d04c3986861d3a61bc3dd165530d61f2929e98670f94b7e4c318e4a0dec17b4c2f99ae48540984c2d876248c2615c7ed074e107a614c7332b79046e08d94a6825b041c0964c27820e139c06d8537242e04b25e1d7b315121a3a5d9c7852ef52e5625f942c96bf13e4b5c4b5b82fe54f25abc0f701f60c1c0c34acb88da004a538c46d2a5128f62348012941b5ebca2149d5ac0a20aa4b4c18316e9258e243977892bb187450a49598aee4aca2e8c4ad0ba11a8602c86a092a7349cb878d2a9273073c05e492f88ee52fa478c9391451227615880c0912f06c40ec4873852a1334acb48558bea182e48888ff0c1517268c785c92abd1ee63f090bc8f4726dc3c6c7db135d1e268bb94b68e8b091cbe9471382e649e236fc2870d4345eca5b469389824b6232dc0372d4518965ee836317cd184e421948a8b8b11c401d80590982196c26a940d191e55dc4658215066245ec3c580b510c6105e1e8810524090ff63099356874b1714595426f84ba3f0a11ecdb91aaa05946ba423584be099472e41df96f6315c5bc40ef8472267c36286f4810f1dc42e04077810e07e403b830703be0cec0eb80ef04720ff42b6826e83bf077c0eb856300ee0e8c1d283a70676473c0a98c0b046a075c10f91ea846b08d4565823c88031f4c5d943fd810e17dc0eb833b0aae054c101856d29a651f4317426f83be03bc0eb8563010e01dc1d183a5074e0cec0a98203181647ac50b85e114e20f741fe86c50df108f60eb807707460e9419d830702a6302c721421f942e56c20efc1df00ee0e9451e8b8e83bf28f403b83a50676075c077823d047208d42b18391074e0d8420b81df187630bc61b87df16ae09ba0efc077074e0e9451e81d70ac6105c19d80ef047a08e411a8391043e31cc64d81df1862328caf586df1281077e0eb83d9084a155c0ef91f30b5a30a210fc33300ee0e9c1d28a3d03ae158c20b833b01de0f6421282bb04725fa41d1839106c2087cb82855703be47cc10885ad08021f7c6408c8710aa309a200c333057657ac4a4927d046d) (q (ReplayFast.packedGroup 6 0x127424d801d005e15bc39985c10ee20f5c1c8942701ee30a2189d01d087613e4390865f202a10c400e802f0ade480c2aa89cf153e03ec57980db09ce0c4c46f870729fe180c3c08aff194e3d92189c327203a10ec40f88512bd234640988a6706c206cc96c42e3841e407480a8ae90faa15845718ad90cbe15ac56f843b15a9083e80e9015041e1ecc3eb8b5916a215ac2b0865f16062c7421d8b3e841f083c4d942c3a4062cfc80e8031003a10ec58e87311482082a11dc21706c608ea107c2c3244640742b082e30b4a15ac8ae878b0aaa0f9c35a971b29b21f3438487510ed616b42b78a41041e4d141e383c3149a2c4c4e9831316150f0e21d8a53166a276459283138656085c08384530625083e5248aef15ee273c5798abf15f20cac10b8723020e139c1e1820e8b4b0b8c80a87e3203a4c2c9b742e3a02a1f8c21b843508665954397921f0ade197c5a88b1714b2277c5a3855523ca1c8c195821716522b2408383c306d2481443e82e324062aba161d223202a40742d2856111460b0c5a8856b0cbe1e2a161d0150fc6407424e84330aaa536498d87510ade15ac161921f0cbe1afa161c69505862bf45248aef15ee2bcc358872309ce31a457c42c3944610ec5438a5313b20b0c5924a23950629344e98b0b05870b0c03d810719a9228e80e96550ad61e2c98d870914811e2e5838b4308762c8232fd3572335169691183ed203a10dc21988a30ad64d9c12c837f233631342b0878b240627342b78a2d0cbe42e41db85a508762a44a8845a594fe288c57c8a9f139e086419181050b4928b65878a87145a2cd455489d9078a08641919421020a46323c5c8a326ce0964911919b189a0dfc2b583ed203a007401284330ade480c2b080931466197c85c83b70f1610ecb678a91964217544f9478b86fe292453f8a9f06561e2a519cb0f145a276455481b9185d228e91190150fc610dc21a8b51152228cc2b083c5162e4e1459c96550e5e29642b791e50656085416189df159206e41b4884d11454e1680a87e3203a10ec9b7c56b15f94d9e911856b132a158480e897f133210ec4d093578cf2186a9a2ca2d0876289a98dc3e92c0d4c2e59c843b162d488e911901499df33bc55180d513a52d8639c91fc96b32d643f087db16c1186e21b84310c354646018801d2322083230dc72f0c354c16396875f0f4d08d611a956d20f14bde24e865387b2194a0dac1b51f6d4b661728422a5830f641574c2f820a30ba94fc5c313e54a1e00e802f01ea158c07e5283892615ac2715217886e10cc90b50a9a1d61b548684e6ba15209947354e39990e38e2924c0251271490e39b852ea4832c6c58b87d91641457621b84330d664572913c21724a52d665ae87d716b134ee69d829b051e3b7a8cdd6552335488e3f089aea42f1ac431551bd862e46f290ac43708662cd44e68a528c5f127421b84330c5d47f63af85c098630c8c61851d9893a473e68b833f04721b128d6d06f04ba39ca8cfd4dd0911466e018801d287d15c62b8808ca32359541025177a1da0a6c77c501d88623f7a7f8c49d09360d0ca8184209f6b3ed44d54fb989f22d560a180fa96a32d443ee87e316c12d465aa87d716a13ed64d787df13653e2e0c893309ec7097401f828d26393d16263860c93d3126c4f44c978da65a8a17ad17b11720bd248cc063262118ce11086328d3b269434e89b68157124c00e80ab01524e0cad3429386c642f20c9c231046600ec64b843f0882018c26086d9281e5004a0688cb119e27ec149917b11720e4c91189190326258278cc6d32d0539be20b8863046d399e23584c7007e10fc4709447115a0b04a4a4e5baf2a5112651c49d092609e46514e23845e047c0464d4b886210cc9ee96b69a931cd430d474781361624be743fd89620ff2380c1eb03fa00ca19ac107066a1c043a3494586322512699c8cb22f631ce14d94a2895f12bc1b1837b18e532ee3dd877098d7191c6354a938986018c0c880b526762a4a440c051060e09fc0b788808b3300ec2cc48b380d611fc99c45978b2e11a46998051009a00d430b877311663a747168e7b0a06352c6a48ea2916732ec2cb84691a660144023801d006a005c30b86710d021a0c33a86011bd6373c6c0844102ca140c45991a5261532ee2cb86170c0232eca808fde9977165c2348d3300a207ec02680350c2e19d430091eb1c4632ec7c94e2382ca3dc44e884412ed622dc9828f5a9a9715dca914d459d263a4471385770a06548a689c25d1ea9321e65d8f308d37344c34d815d02c2056471448f599ce484435e45979a660144023804d006a185c34086830cea1dcc3008c871a9223d42cb90db1bd644c42ccc4712cbd165e2cb8dcf1b0237cc25e8598990f007400b86710d0235146998051008e013401a86170ee6180447a8d4b1c4a388c86d8f93190e44049b78e4d8bda414a643c017002a19c43408c8729ed388e47a8e23263e3e6c2bb92b30bda47aa47ace9d1c5a39ec75185770a0623d492445998aee05942cc4d4ba2363e2c868912102ca140c2bb8d4a9c673a5488d8f8b263e43422cbce331c5a39ec281924908e2165a719ce331c47438c7118f709c6711c498f84412cba3e6a712cdeb1ac6373c98f8d809c4705944ac4d4ba8b649226a4c01d002e19c43408d45894a50dc6a1c5872ab5321e64384609a83) (ReplayFast.packedGroup 6 0x466216bc46b1b6d022e01f9312810f26cc043808b003a009416b808d0ada024210ac49d003a00ac012802f0866339c2fe86bc81ab25ec4d582cf1321022e04589b301aa0f1406a89b3011608521e2c1f50cb108564d5865d12fd03564d980870fa2022c06a874303ea07e44d7897f0ae2262206ac9b30c5e085406a80870fa210dc21a896f132226844d2832d0e42456448688ff1216207c4a1895b18625edc4c489af0e6607c438a897f0ea2533210ac49d0116124c34487d5078a087410a84310fde591c09d907921e25c2486947ef9366022c06a8087093a1fdc35e462f804a022c1e28c33017a087410a82af0c5e0aca3eac9b30bd6021a32cc9a10cb226aa378d70b293d18ce2d88b30878b022c24e83c50d8218cc4d989b7130a26ac4d287d513ca259448992652be226843a189af293e07e44c443c59366021c3fb83c48c6710dc2198632878b26cc043808b132220143f7898513560b1c1e2849d086e10cc4d786f11017273435f46f1865e1c6404387d10f9e1bc44c648058bae021a045c08b13651fceac881848117021c2f5808a8ab70c64a8b43358652221ca4f420f843a46ca045c7f3101626441e4820f011625bc2188433091201e404387d1042a127424988050aa6157c4d7899d13321c64af383351282036c4e18989284607c40fc86950d221bda107c7f3086e10cc4e6820e88a7311c8d9420f8f661274218801d004a10cc4d289951a96023c2298c330d8a2614352820f21d9114e4d287b3086a0094219897713d2156c4ce84530b624422405c80b010d1fce04387f3136d022e218843301161222403c493086611a427196ce8e871274249843708621cbc0fa97d68de30da49f44571870a48ea10ac9b3010e085416bc5eb1a95085612389b3010e08544d782d71a961bc494142d7803a00942b8421593660b5c043897b05761d0c38c8807101a17ac10a8d4b00f2494a403c97b057610dc21986e90de218ac6a589a500f2489a16bc087100e0b5c4d74807803a009440392831a9615c62b8809085af021c3e8897b05761c64af589411292270c93e888b05ca0b5c4d5898513ca1fdc4db488b92f600c400e8433262a082410882172422269210ac4370866085410b898522be2692442d1691019214623693ec903300eca84471d8e3a53fa3fec43519111fc61ee8c2a8e7f12e450242e3899e0b8a32fc37f147d0b7e3ee82de8c8300fc220463b8766342230dc8032f3d170639687fc8b2b120c66842b587ba0ad2043c773010d093e235824e879f00dc8f643cd899e2b0207fc4c701fd0f0e31b863a875300f4bae434d86320d32199c4bb22a50b8e328976285bf1b1cb8642c382b64e9a004c1b3001108b62648640841f361489440ef88565c7206ac43708662732043c0870ada0b0c4db820f01aa0b8c0438d1709c210c400e802508662c22043c08701ab40541e18fb4810f0f0c10782e30586407424e84370866035419f82e71a2e2734685842516ba2d3c54c83db07ae021c38c821914762b44077878b0e7e2aec19488930b8103be173833f0c2a03ba06ac3c3041e0b8c2ca897b132a485c1ee901d0062009406a83410aae08e44cf822d05760c8408689af0e32158c1e682df23aa0f3a16fd25308da26744bb89d71331035690b89af0e320ccc16f82150c36267c211833712de50ec3a482bd1286482c1b0898912fe20641d480d512e5186e15d943b12dd0b7e38c861b05760b7c4e28a8b042e50ea30dc99f08460cdc1b0861b247e29e230dc99f062e0f74be845c18ac627aa1e1d01d0ac20f0c2d2c65f0ad616aa1e1c561041e0d0c17182c3203a0f0c7f8842107ba1704397856b0f150f0e2b58561041e0b0c80e84330c360f0c601878b16422aecb2a921f0aaa15bc5308b4f166627ac19285a48c370b8c10783430fe2407465185610c3616ae4d08995087626621e6c215042e2a2a1a9d4ff11ba2212171c20f05c6126c249856103aa16ac1a983cd0b2b0b0c4db43cd87fe0d840ea802f0ac2075c0e78343004a155408e83210422477c4c69203005e007407b83cd139227e455180d719e10f36017801d01ee124c054885119de33cc2ca89d3144e0c9c0828819079a4632428ca0313de26ec1e68327020a463468c435383aa00bc00e81d701ee124c054881b0e0d083e107899085c7083c4c889af05861c1c0d981cf03ae25dc4db896f06a60b8c4c64353820a0f7480a87df13561d5c1ba83cd12ce0d4c44c85ad1116219ca0b86b5134a1cc610c89848e0f07544b9431387ae0cdc1c8841e85c70f748ef42c3858626cc80a87d3135d021e24e849b07ae021a161c7b3202a0b8c161856106260f0c3838ab7203a10cc2aa856b0ade2cbc58189e708760c9c59f9655243e29742d28b4c878715841e14707a02a1f541618561062640742198aaf0aaa15ac2b78b2915fa277c98583272caa487c52c8b470b4b01ec2298c2686272c743ea8b16858715ac32f831305862c0a189c2e30f660c4c2b083c30ade197c554856b0ac2007401780fb0ac22c3c4ec80db15ee10cc2aa8b250b4a48542298f7e8b4b0074012822f01264802189c56b0626169417187b30ac20f0c2b785610aaa2c2c00e802f01f6197c21b803108661c1c52682e7139a2c4c2298f7f041a33bc50181d52b4d1c1e018801d2e5d16962b08aee86271d4c18982e28787))) (q (ReplayFast.packedGroup 6 0x5caa34ed6512e2a511a34cd1dd2ca108c61188c5c8c0f113c27c84b913ee1a440aa94e2825700ec25d846f2d0255d4b2894472802232c46787270a0617d445c83930c0e512440c890d020e0cc4095465d897611bcb409651288e500446588cf0e4e17d410b88b90726181cb8196971032241408392188c771c342c5429984ba325a05ac0590982232c467917b072602dc05a949726560a6414b810513b518ce321828f2e824822317c4f92a9d18ae6878e268c371f5c3ed8c1a85af0b5c83e84711b6917f69e897bc8b7f055cb374387a0b22e521c1c38707062f221b6c36f06da2e422d5cbe3171a0db45ed45a5803a2cacbbb87ca8acf268c7db452f80e25094143895d08cd11d6253847508c25a5422f449d88f653d224dc37b0261124e07e856701e910ee01b8c4e886f057413680a2886b057c7c5443383221a62218c4bb285e4f1c22b43f9a22241847909141216e449a1e4cef102f23b021d6d619073f5ebc465432f843a1afa173c319157105660ac8f38858f018c6974215820e2942098c72518620356a4e878681570a54043c03f263900c6031826b262100be858846b215d00ae4ee86c0804b0dac556401d804a0354015801d1332021c39b91fd005e03543d19014805715842d2401d89f2407400e80310ade00ac2d54031803a00c42aa80ab005613e401780d5203a40544d0878b08761f6c58040ab81aa021c21a84330ebe2d12015c02f01aa40543c680870e6a00aa018c01d09f2009406a85a50ae50076017856b0aa615b400e832d065e278a00ec087003a00c439a89a0806300bc01280d5202a021c21b843100621f6cbf58b3c8063021c8fe821516850076393802f004a021c055801d01ba036c4dd89e30c761d244e089432416455a00ec0ab019e18040128087006200740988ab313c6035c508863b0762287419c8208826300bc06a90150fb60b1c06a9015005e1f6c09842c7810e27245b089ea8263035404380d7136e25cc4c4875f0b4e30b2055c087026226bc16380ab23f90b1e06a9015005e1f6c4db42b5875e2cb2098c9af0e4e00bc01280d5202a021c3a489431296482c53491e722ae2d2c1b083f306f204c4503863b14d504c601280d5010e1c74098858d165a270210ac025010e10dcbf6402581aa40540128087132226ac10a87e5135e1cb48fe421581aa4054012899113561f744db40d5810e10dc21a87d10ffe1fac01782150c3a124c19782b50e7203544d589b70d3a0f2416383f90e2a1d443b287b7131a25941b2926512fe5edc17342c7914e499401783ad0925035615a802f010e1ffc01280d4856b021c3f589b70926085430e802f010e1fac3ff87d107920e7c15a82c70eb626ac4c4869d0de10e7e24987d10936262440b802f0792124c19782150c3a021c3f587ff0fa226ac34e898d0f6e527c933870312820ddc903897f0c420e7c398449b805e0f2424987d113120cbc1b192668927021c3fd89ae81ab03540f882b4875b0cbc3e8874a842b021c3f587ff042a26921cbc37720d50cd63af872d25950b9e0ff89a0858f021c4c689ab073e0b1c4c242e587662cb215ac97f059a26aa055c739131102a606d8334805f2644012c025010e0b9c01783370152200c20f40a9804a021c01783370fe226dc17382b5133202ac4b98493003a02a424d843508660c741ed93c912ee152c2d18633133900be1728087056a266439b80ab0b4600ba173c2e5010e0d841d38413075626248c88aad135d00be218801d086a00bc553852e85cb021c15a89990e6e02ac4b980250926007405482e5072e0eac4c6897f0bfa0b9c21283d904a22612173c3ab074e0cfcb3542e5886e10d41728422804b124c00e80ab01520ad40438437086a009420d8411133225cc39b82e58e2a1e44573402ba3fa26da012c2b513320b94015901d010e10c421a80250b461cdc29791fd0abe1ea44038b0685cb02ac04384310062007421a82e505ce18ac2d187370a5e4a1c1d3925480571ecc80a8493003a02ac05482b5010e10dc21a802f075a1f6401583a7081e1e5c24e85610ade280c07d91ea893b284494391ea8057405415a8087086210d4012849d0f5a00ac2df92410e6e14bc2af87a88b7f1704043449d856a021c2d189988057021c24e8493086e00ac59d8493003a02ac05482b5005e16fc58d8a030ade03dc40d45bfa03a15842af880716010eb680e82b5010e10c421a8025162e168c39b852f0abe1ea44038afc8157021c2df85fd0c3602ac1d6849d092610dc0158b3b030d18ae15a89988b7f05543834215886e10cc10a862a856b021c317916f12ee16fc4ce810907ba17f4a0485ad0ebe0ad421b84350e2a1cb450989ae8c5f17f480a8087136e19744d587d90c5d197604384370862197439a97ea8cbb13e480e82b5045e10c400e8025086616ac270919e8b4b169480e462f8b8226ba2fec803010d0ad627c808712f617f415a89b70c5e26ac4018087202a1f6455089ae8c5f021c17388010c5e40742d584e10df117f64bd8087086e10cc32e89cd1002476437a85fd23f91bd6ac7924913b919764bd821525ee197419f8087093a10dc01284330fda5024212852713ba202a32ec49d086e10cc17382db10151966130906a8c5f19d437a45fd810e1ce439a8031003a1fd41d5820c8ae35bbcb79909e85af11b416b43c583ae) (q (ReplayFast.packedGroup 6 0x3ab40cf8ea30aee3994489951284770a0474e800d897610ac7db823b05a200341a788a30c6e551c466947b2c6212cc84c9689216a09f49788d9291473edc11d82d1001a58c425984bb21425a24ac890ba869f12ec215846f00be1ab4467839324e60d3c36586372e2e58c484c9689216a34540bc8f38869f1ab44668a39096612ec1a790171f4a471c85d434fac6212cc84c8f9f2d12471c85a400d8ca212ec21584cf069e257431b819f2a8e25fc466947b2a8e233443690751146056c147800c92bb12ec21584cf12ca15dc4ae88911ba64e84b1f495d8ca2133c09d895d20f5259687396151bed0d3e32884bb0856133c02f86ad119a232c467886d072649cc1a7819f12fe4da4451d0751ede5a2485a827d11450d3e35688cf0726232c45c88cd1152194425d842b069e3d9c873434f899e265409d42d184760b44b18834f2386427c8a095130aee244e98088cc869f470c8a542d184763edc26782d1069e181cb0a942f073e37ca1a7cfb708561ab44659369069d224e01d965e869f115487142d1899e0b448e1891321e10b4635688cd1196233c45488b907260b441a782bb1222470c878434f8d5a232c45c962b119e0e4c4668a39099e0d3c9918155256e501c39190ed007623cc449859891e700ec23784bb2aea085c34e434f827643c2168c45521cd08ee071823b2c6244ec84986cb09663edc898955311a6564443c9731216508ee47980e3a38644e2006c6cb2a8e234c49586370d5221e4466886d010a06dc12f95352f7e245cb9c943105a60b44acf8003001a163c11d80e28503390c26782810ca20d3c2598965133204ec7ef4999899e067c4488d9891e7194426788f292cb0d3c25982810ca23edc26786ad119a232c46788a911720e4c7ef813b12fe2652479d13b12fe436a451d535122e18040ed9652869f0a043288fb7099e0d3c4518fdf11e625944cc8d9492cb2364b7984bb12ca268a479cc5f1bd5228e46c96f3012e13444668a39036e228c4ce89a10c0223cc79d89a3a38e3f4a479c78511e624a24d0d2c71e752676b79913b21263e4c31b91c7258e42cc30082692c2d228e46c84cf0ca20d3c45190da93331fcc99248a3899e19441a78f31099e19441a784bb238e3f34b448fbe869f236409d428191460d3c14086072386317c6fd4607a38643aa1a7c4b9096643aa140c09b1fbe0a0435688cd1472404496792bd0c0d0a06026913905024b3c30b834f0a43144495e85211f564b8425248a39f6e133c2d68455114612e448948a3899e58542d6942f08aa234c6fe8879033e228c6c88d991b0e4d4c6b891c72e62362222ad42f119e0e4c46588b9119a22a4235803b08aa1974a9884410a02224a4cac2bb1221160604d858127f526464488e64931b191c96d498982763b4232ec03b0cba55d2486c3cd08d600ec4864985a3f236524bfc19f0275244e9fd8913027525ee47290a307e641aa4bbc7d7183125ce6b791f91df1115602f846f097600eca17843119b623344658123115222e4a98844108aa1c9c9aa496fa8a6551a4a5c63d04c6252a4b3c8911f8d25963e584d68087010c0328a4f145e0a1c0c682d11c4606fa4aec42b097654eca45495ba6f645024a5c785009e12cca8d844b09f218047d8851a929305449bc901692531e1451a48e78246239a48bc28f272d244e0cf8e008c8b1914460491188d6017c01d8cdb2c5602048b88440921b018cb0786cb119650348bd873127452416a2984d291ff45ec9c448e98ff6237a472c3ef1251237e8d084a491bb010cad448a782c23622451cdbd0da63662449c46b00be336cb158081024e17d410b97030da62192445c3072aca148c0a395049087121402488428e071b94381488784c2028a381c2790f2a502a14fc6d52cdd03be31b86cb00c612ec215960f281a5c5c46688cb053e03bc8bd88b90af24e8c38184549087148c0a389f1012a4a540fc80fa903f4a5450c47018ff6162a00ec01d0e011d1e00e8746902f007465545a1803a1682405c01d2539201e00e8c348237007408d4805803a468a400c01d2c39160600e85808fff00749ae46b9803a1ae23fdc01d286d1abe00e86ae8fef00748b244a5803a12920f2c01d03c900ce00e80328feb232caa945c7890a47c2145c3e90b8e16920b5c86d036e5ce49d09395289a164c145816a8fdf1b64b5147d5808e5594011814701191f2e4218b148f6f1e943cb47a3808a4d323cbc4bb0f2e09644cb47978cda58fa3c8c0cb2ab51e3645486408f1700fc235957e8ef311aca3c475b95ce3caa332c6d30eb50f3626083cc8cc74f0c58a44eb88d61e2c31e826300c612ec2159681281a23344658297036e4e8445c86630cca51d4a2f86030c0a45443bc84ea8f174e249e8960e8f0f1e6c851475b852a50323a8c43f2e2a11023a5c601231d181e14086170c0d1d2697288ca8e872e543c0891c879b24fc9e88f1886bb1dbc1ae4255851e18dc36994ef079a23340db886d04aa5dea399d1610abe113a398d401043211bcaba8c8f066239ba38ec4bb08de10ac04b94012ca2511caba88cd1196233c2fa860513f64e8445c83931222245c2749449103224d4474810726651c1e13982a918791c0e084819510ae239429a46f5897611bcb2894472d025004aba85f50e4e233c10b839310ca0cc440c460b8bea182ca9546f1845a) (ReplayFast.packedGroup 6 0x35a2057c457225a12ec24b86d909aa233c1c9845702ea06cc15d858d014e13ac02f804d2b1a28ac057825901de00e4040819307863b1a0c9c6d908a2064c762825508a9064e02f819281df03bc79841938cca064a275c4970ca2115c53a82bb099e362c09d88591ad1125e808845702ea4c8a22bc26320010f46384858a84c70f44b18826287a30f447ef426387a20274228800d1f8e470c25d82630e2612ec80886d90cc63f4a131cfe10db2198c13143f9a3721214be981f522c105ce0b9814087a340041198c9325a50f2e32880a7099e04ec79688591d690656b0c93a3230651d4a2f83d1043204240ca93f510ad0f2656992be8467029c79d416da8fe5862077c03b00be12ec36c940f2aea511cb2888cb119e08cc39388b90726512491594ba814f46ec04e8451009603bc234800d02da0f2409f8cf9014d0f2623484cf08a246d49ee425789ea0f02077c0ef013a114412b800c878721647df4257a3923f7a0d1c6470dca4c1a077c4cf01de0f0c0d193fb04ae3c4a1e1c257099e03bc0d193fb013a11440068f2107865d9477343c389761b6491686631de10b4609f974d2c3d095e07781a300f20274228800d02da57dc09f8c0b092e5d9467c84cf019e5e4412b86f70ae22db42af856b020a301c5288c1484af05b425d84cf09a65e44465818d260e30240ec41a381de027422884b92bee0032077c09d08a20034bb280ef05a244e4267813b21262164789412baea64ec207fcd070ae503bebb281b305a210e4267813b01fe3c846b78ee70db203bc0d140ff82da06cc16884cf0872114424484bb08560f2401d80ff0dee15c463c96812aee5004b2894470b22085c27d93cf078604aa07fc03b0796427c12b86c72de202d4b0c80ff21310f2e34a81b303461b6c36386d902564534b0c80ff22810f266de88591bf50b46228809d28b20032095c03b119a232c454917b117204aca988441230651d4280869e852f35ac09d8db2834712ec26a88cb11725124a0088cf07262334454803b2c5e55d408382330d3103fe0d180fe84fb1e14bd296e684af00ec02f846f281a1cc4bc840ef813a1144006816d0096133c36580ef016204ec0538259127a095c3c28263a45a3f3212bc4cf079103be237809d08a200340d980cf04ae050c0778ec308de583c46681b70c6e1b2cb738ec7007655d411796d71d89095e23784bb2c1e232c45c9449119e0e4c46688a90d96095c7728ef7007610fc220962f2aea1c9ca7f8107046632da12bc46f2c1e232c8bd9277121a41ca0bcc27f2cad010e1f493b2801b00347218fb7009a010c13e827302f24a9c0aa963111b2125c12b942f1fbd095e12388cb11aa45ec4309183050e0ba41f681c5023e46dc011806700d22b4c10292112e0a1b120bcc27d04e60aec0bc8fb7069e010c34a829713ee055412b86ad1b29095e31e8fb700c6233446588cf147221b48bd88b907260b443c282631296146c333846904ad0b462598d951fa649cc8e38f3a852f12ec26793dd09a6233446588cf115222e41c98fdf1222365213ec34f0086063ebe08fc680873edc021818f11223b3a0c7d63105761a5425d84cf27ba122426988cd1196233c45488b90726063c77c89111add063e13988d912d62544154849700ae2f3c5de845704a218745f086bf0d8a1ba494f40439f6e05e41a784bb052e12cc021846908de4584300818f129654d413e906a831f54d46de4043897610ac26988cd031e4e847e388cd036e1b6412f97390b26010c767427d84fa4bc20c7c4bb09a61a547e3818f1b290a5e14b846908d60b4446e8ef885a3133c9ee429782f20d3c7db82971fbe133cb0a82d11dcd0a5e25d84d30d2a0a5c83b8dcf031f1b640c742978976134c328829705a310ac25d84d3119a4e842bc857b0c7a232c45c886d036e1b64b44918f2e72097c302858f2cfa000c000944d04a6115c1e595d5118a2262021c8d510c2234c43c8042852f233c1c988cb1172233445484cf027624446b5418f885612ec46693a10c7a06dc8c7973904be1e0c2c788cb11722334454886d2c5654c43054179869e12ec7db83f900c605e40c7846922c2180416886d90b91063e7db834f07f205e4b18829682f3018c34a90db08d65dfc898864d254e236424b81790d8e1b5407f913c82f311ac0c784eb1f2605e4859464da1b611ac14bc8592125063e02080632efe12eca0684d5288e594414b88cb0c0645ec45c84310c42063cb7f945e88ab00ec38e43f9869e0fe422a846908de37ac46e8f1288ab12cc04c84bb0856236484986d909aa23340db93a1231e15d430084a50c9a113a1fcc34f0ca21a542678f1321b6585409d8deb0e0e00ec363871c87933b3409d8fda869f470c80842818b12193c25240e382764372006c00d01c60a0476742d1ac62424a140c96f202508ee83b93531eb5038e00684bb01c608ec7558ead1c2e47c42348904847700340718ead1cf6385ca29942e81c708ec071828122963c84b4d9631213d0a0625d93230c2e47c4967815508d213e49e28773257a1cfa11dc4cf0476470c875846b07f108ee11d828120223edc8098d9528ca0b4477c969b20ed0b46a329353285e234c43c82d12d363f1a168d46526460f2477386d32e610a0611d8f13227244ec6f590db28ca0f34849423b8b5a3edc22a8fde801b08ec140800d099e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11a48f884548c17171c28a8275047613ec305877900d21e1e2c090da80d3145403384fb001a01a485388bb105a221a3bcc2470fa9174e033833309f514562e3829886670974051882d119a544a14cc45506663f1a11dc06704760a642e9920d09f632cc28a45d3853208ec2e9920d1ee1182ea3c84fa8a2b1a5430542998476019c27d82990f0e1de465991f108d24b3c30b84fb2a321b1c367851525ba428a3c3cf5b05321de68f884690667019c27d84bb0c5d0a6627d833319660a62317c25d29190a6611d80671ee213ec33282990cb21e2a14cc4fb007e11ac25d8298866708ec27d862f007a13ec0338333070e178c877462f8c5e019a199c4fb08d60ccc3cb86d30d9e1e1a317c4fb1ee23d6c36983328477171c317823b09f61de40b285d321b51de631784fb0ef23dc2317c5c7047613ec317816521b613ec01e8067097611ac41bc299212518be03384fb09763dc47ad846b007e0a6211dc0670d2a08ec2e3860b912213ec00680690c16396c01e809f105645ec8bb91828c17396c7b8423b8b8e019c27d823b1f6e20dc317803d013e20b4466907721b61b4c4a595530c163be2317c23b1f6e20dc27d842b1ea23db4369864325a218bc75d93191edd20de27d846b06661b4c7ad92e9212508ee27d898d13fe20b4466883721b6544c11d483789f612ec41b8f192125263627d84bb131a3d447b686d32d15263627d8333106e1b4c7ab498582be055c7ca4865848e04fc04a84692c4649148d582a723d22194174488b848e09c4445426fafa63eda033c26f00ce40424bfc8911fa243aa033c5c70d86019c2e990ec8f47437c0b28f748ba71de427d406784ea091c00686470dca019cad885d3101e31f22e9c64704ea1b94ad884fb12ae5afc7db406789f6255c7db815f02ae174c03384fb12ae1de446345d382aa09d444882470ba61e8c75f480f8a3e203a361c97f09f5068e006806991224bd42358ef880cf1b9413a81a3048e011c228846923c2008c034806715a65b54102921103320bacb8286c2834753940d188ca92ff396c7ef496fa2fa550a4b5cfa302ca44e2137c26f12cb171c808495d8a46051c07c495193a20594bda4913ae3246ca488c6890d222196363825910a516860b78ca5060e04fcb9a458182d23f32137cfdf04de13ec2c085a10e933d8c84f45a189f611ac33287970f365db469c865909f600fc432458184de133c489846b09f61e5c2c08ee72142026c32385a08b0311ac27d87970f3619943a485811f6e244436d825d277d2446bac8f248e9313ec8a790bb0db6099c9df4581836611ac27d87970f36199400684cf18fa0ccca2286db105a3c9446685810cc758648a2426f8cc643ac331826f1f6e244427d90db20ee1d24877894b1ee23314853816925a1252e27d816525a11d2625d87490af5198e4888fc709f65db401f866305825e2c8c1493da4361902137c91104de13ec86d9077123b057c968426f89f620dc137976c922324447db891d21da13ec25d846b214209744cb491daeb23b3a489c98921d524467ef84fb106e4002486c97b120b108c5f948dd8f4a330a462c1b318f91d763d2817d04fe0c1c1de83bf07ae0d7a322c27f0eb915f62be8644914709fc38e4899a3e2157c96748658db6198a42bc4b50dc2263240cc5232a811fd6183816f278203e401684f92e4232923f7c01929d51ede32196e08e631804320471d8dc25472384c5ef1d5d0bd6237882307260bd49e5470788d612ec415882f11720e4c45895292eb658bca968641042e0cc42fa872710c91ab67d186651ec910162eb84048d3f175c877469d84f2518228dc4cf112217649ee961921c513460af87850a36134492b46998daa21aa34bc6cf2285199e8bd918a8c2710ac309466588d61eda118d4b9105a23344178393105622e423588e110261c9c25d803f014e08c4bad466388d612ecb4088cb22f622e48c1947505221a72327d47b2ce1193668d8f568c0f4694303462fabf21fd2309c88f11721a5a305d31921c5181ea7186888c0b20b44368c4a8b2700f40534591a3c2429c1178adc8b1f1b5426b457b8db6135a2b8c4bb08de00dc053450182d247fa27dc00d1c8513aea4588cd0c263474268c6010c5d115e16292de879711bc03184bb012e134c131c8cd119e20b41c98a290596287a119d619119625b48bd82c1016d025e01b846f097655c404b96a311960af4a4a40a784d61fba006c0a708aa029c23495fd0019038e41f828d2d25006e0718f14801b115c00d809d08a211ac00684d107f2436a00dc263079608cc9538273009a02742288469003655a40064233846613ac131846b0c0d13ae04e8451001a0f2c119826308d211ac83b97c1009a125a1e5c263079608ce04e845104660fe400644d188de37aa24bcacd1df111562358fde8797133c22893dc869f15dc48e955284ab2b347604233814e11bc6ca4193add23d7a053c457096e236405340ef90462062053c0a71f8d02be6468ee8814f115c0578fb7069e1b64053823309a22612053c34f0db202bc7db80ef09a20aec053819281df115cac684bb069e1b6426a88d310f2194405784cf01de09547e693fb07872164762425589760d3c36c84d511a621e40578fb715c20a1c527834f10b23b3a0c9c3cb1e6103beac686d90ca23edc15d84cf1b16362409d8ae1051a) (q (ReplayFast.packedGroup 6 0x265c0b492e900d205440d18f6320d5006e09e90db027a3b1c27d801b0576058c11b8155046211bc25d803700be04f400684d3119e09bc1c984c5143e01fc12c822f023e39acbd08c8684df006c0b1846f097613ec9f38fb7057608dc0b4823100be04f400688cd119e20b41c98a29143e0964117826f0552247c735423789f600dc02f846f097644dc481882b105e20b445c8393119a5124a948a1f00fe586410b8331020e08dc431920723aa14d438285790c261882118c163003608c423782bb1a6a13ea118c4fb003604f40b1823102ca05543c384531ee109be0aa816308de04f427d87a311ae42aa118c45108de12ec27d93e71f6e44dc41688cd0a35058e137813d803613ec235813d046244e400d8163046209d415d846b09f604f412a8155099e01a42288489177a50bc27d803f08d62334ab588a91f26034c823425589f61c1ca22416382c608c6235801b09f604f412780a780d2365200dc0a709f6006c3c384fb046211bc25d82a2846309bc053c01b09f612ec235803f04aa0a5c11880a705c641ac0b48ee484630a5c1278fc309f60974118429784aa006c27d806908d612ec6f58169132e0974835416380d237aa00dc06909f6006c0b18d8b0ae23efa0b1c01b0ca201a427d84bb099e11ac01f813b014e0a5c77292e902c6068c75b401b8d86006c178815500d2362c7f0845388de13ec25d827f27c2235a178d0db249e13ea00dc6c30036068e27d803f08d6055403484bb132e096406988b71052235c6ca401b8d86133c178801b04fe068c1e986c7080a1a2c3ce90930db644f2202c05f08d613ec3008641116e20d44148a29177e287a1e9c05f09f600fc23584bb08561354a23964b2802232cab5872711e617d445c865d0de2541a0d1c27f08d601a427d800d097608f412e862f277e204c6f781a30c021c72178c4fb00d211ac97484bb132e0544127c24f09f50a8e4af913684df01a46e742559cb613ea0d1cdb90db637c20b1c46b09f65114415882d119a20bc458839326523254b19415184ba35d2034c1631086058c12a824704de01a40b1859309f501a612a824709f612ec0d1840500d23edc09f9623012a11a422980a310a620ac363917b23060a1c8d582f080d3058c20283d309f601a425d8453014620ac418882d22f6469446681510b1e0a8a229c3d300d21944a6384fa880b068c0b1825509f601a4bd48891048e12ec1e98ef104da10140518fb7106614a443289231e262ecc7914405912201e42298437105a233441891a504da134c23484d087a7068c0b1888b04a9068e0b181a30e8a0952151c2a323f2283c89842a38ca2133cb1084d308d2134420290b483473edc0d1806909f612ec13280a3105620b48bd88cd02a2163c80485d72029076e96f89fe8347058c27d806904aa5ea4448807909763b044ff8833106220b440a91a5119a163c79281a31e460994242845303b6134477841db8dd2091c0238271082221a414382a3054e4e540ed936d2b42524a0d1c069097655120b1c25509f601a4bd482470ca20034267845102c6125c0aa81a32f7605740b48fb7101e3f6a0d1c2710e75058e27d806904aa5ea400684cf08a2068c24b83d30b22058cbdd43d3892e13ec03482552f520f4a24bc1a304aa13ec0348247008e003425d84cf08a2125c7db92bf0b225eec13680a3105645ec8c1828723560bc4363979710a5164612a8063048e09c4b27891f0d8e0a1cbcb940c892f068c27d806904aa5ea425d8265014620ac416917b119a05442c7869f21c5068e0d18255892e210c12a44978b22090424b90768b2309040348651099e0dd683b813b1dcd0a66183816f2781090612a8591027e0dd40aa824109f601a436c826b277e0a642f290da8b230954120837509f601a436c826b277e3edc28ac15d08ab05540a382991f9a5d2c7ed4375848213ec03486d904d64efc03c84bb08aa11a41ba8a3725a2114e4b98f1286eb095427d80690db209ac9df8241097611542348fb725a209ac05186d9106621e449183750a461d2c4f84375a1b63be4ba580650b21090612a84bb09f601a413586d92c423edc09f851502aa090414cc485103d090625d84fb00d209ac36c96211f6e05a430684fb00d21b6413593bf008e0a64763949b1646234c1178249048221e416a8fcd07da27f4b91425584aa174c22984fb06ea05948fc909286eb3d6c12ac4fb00d2174c22984bb0c16183427d8cb300d21b640238779293611a412a416b84d620b4050800310da06dcb9c944d06ea05aa3bcc4fb00d209ac466882d0142000c0d986d9097610ac8fc8485146e3afc0b4816a8c17174c22984fb1f6e164e0af81570b25174e28a8fc68b2747e47c9451580d212ec27d826b114a028a229c51520ee01a427d84bb0c1a114a28ac453092f01a427d82652ed90cce25d846b0665115636c826b10a5114e034804708aa11a42358ef900ca114a22ac4fb09760ccc83b85931ee10cce32884cf007e04ec0538d34853311a4235849680d32594034423b91fe20aa034c4fb00d225fc03391f90531019e14c806909f6019c89c823b02aa05a44ae8307217108ee03485d3213d019e034806709f6427c4b5833280d308ec305932d08aa08ec28a860b2e96091c996880f1f6e13ec034815d28f2429a034c23b0a2a182cba5932d09f651e4034460b8c16) (ReplayFast.packedGroup 6 0x47240ac051278250d407e88138aa2124c23041679f3238c40b38ea0901f1e1c17947118dca1c745c68b91171e1f7c85e465f8e22531432f8d0106d634123f5c55f23891e8e9a180f48f2f44dc69a86a18d4220aa3c5c78b265243a48708f77097a33f23c6ceaf1bfe31dc877478b9d523a044498d6685bf349c4a98d2105be1f7c6944787848a01cc3fb4779a5620c823a3ceef1dda3ae498f8e0c8e7709d430a81f9249a0bca38ec27516f21c145be838506d62e4453d8b7e8e0f1b9415387068e230fb495a94c48e0f4ecc1ee82ea820f041c4a091d50a6d1c1637282a727660f7417740438dca1bd415380428deb599403984608de311c485346e982460164b834497892e5862361c0a7215d0d668b495cd06b11ab603894bf0aa6119a34fc7d32029199e1f494088ccb2edc5dc836317750b3e25882cf0d111976359892e8cb306440ae96c48467130402c8037086a11c497494f104664cdc46586672aed193625e963d09a515c626085708c7727549f146218a6216ca180c16f0601184e70b8a771cad183e5108477002a007c307460b898245ec4768c992945174e02c84348b8b31d405e459f8db640522c9c22f1645164693196188b1f11fc230458188fe55ea2bfc06b2ee915e69c984fe8ae34f8c9fe882b08d2581229ac191246d14b64bd8b808863140c218931e8a530a340c888748a43446c895934f2241146e0b293908a171e044ac450782d259ba27fc0a71fd513ee2bb8abd2aa513560c4881b12e1134625e84c11e051316153840305dd045e13a8116892f233451c97b088df1c44066446ba3b6032c019445784fe59a2229c68708a31fec918443ba6523f62218d6590b3d0b8e0a182e2880b0a0cad843d383223eda1e6cc370d810f2e25a88050b0a215c308861519910cce6598f3485eb156ca8a42f1a5ce550a167c2cf24bd0b8e13f8299005a594a167c7fb0a590aa627f850712690a8e14088de852f4f8c7db427194be2ad2071c0e32abd09be13f83071c6d098e064858a84ab32d425242378ebe1fac3d5423192f2269c167898e83471faca044195aebe1afa0b1c7fb0c761eaa09ec4ad0fe503468e18e42814f00347fb4097806613d4066407f900a1d1c6a1406986364844542400d89f6029c006803708de12ec04b400da0220344034800d00fe13ec65980a709f612ec2bf407f9f2648347d14069814e11bc25d8069097613ec053846f006e025c09e84fb00fe05a4053846f09764f9c7db800d11b6054209ec4fb00fe059400688991f4501fe03f80a708de12ec27d805f001a44dc48182371056098ca7788b92c3254a430e8f232296450c04d8617259e12c4290407f897613ec053846f006e01fc04bc26512d901fe053846f0976025c034c07f00d2134a04bc097014e11bc25d84fb27ce3edc00688db027a05a40a8c0d3217104f604b800d11b60544053846f09f6017c11b82630db6586409e914c82a313ec053803708de12ec48184d52d4605540b488cf04b22a0485c4097812e029c27d800d05764cbc11b80d782ca3cf204bc0970d8e035a04bc0a708de12ec27d8cfd012d04f62eb9140812f13ec00680a7027a163423784bb1f464b3c258864709f2338412c827f145220c44a88ec1234a025a09ec46f0976185c67e8fa281af13ec053803708de12ec48196a302ca097479640d382862062068c8db001902be67092bd259d025e32388052612244203fc4fb00be11bc25d882b105e20b48bd8393119a460c50f84d5058a0f3a034c4fb145211bc25d97868037192c28e400d9fbe13ec053846f001a15c40a884fb001a5ea4199400d814e11bc27d801b0162004cb1f80a7003601a427d8e5b105a0034a5c906d09f6029c23788a9105a52e412c801b00d2396c006813d02aa00dc0698cb31eb901a627d8037012e1bd200dc0a710a2029c03482bb04aa13ec01b86f5003620b4a5c8cdd001b029c23784fb11521904300952d0e4e20b4a5c82590d8e00dc02f800d0b1a12ec21584b50d1a18d44608cdb086213a406b916726a2142a034c01b014e13ec2678851105a52e403480a708de13ec428882d297200342c6879707a61e6c69c86db0cb101a685c8267015d006e053801b00d222a44284069814e13ec01b800d08de209ca1784fb014e00341b0956b0d59006e27d800d0cca029c02f846f0b1a133c05780d107a5003600d806900fe436c09e84fb016200347e8846f212a0546bb683cf0b8a1e3209ec46f00c613ec04b80d184c650ba006c46f016213ec00984fb0ca20f4c72d815508de018c202800d01a2014409e909726c622ec17a825911525d6c53e822f25e504f67b184fa81a3003427d865107a600dc23784bb01a220dc84b40d189f6396c01b846f079a399cbb68f9701ae32ba006c4fb0ca20f4c20286c71cb605542378063001a191c09e805126c6096421d9307045e208c45680d0827b191c3638e5b08de10ecbb682cb0c9901fe034846f003613ec25d93e7027a05540a8807f04e2058c46b882307260bd48bd88b9119e065203fc01b00d201fc27d83cb1f7d058e00d8069027a01fc178415189f6006c034813d00fe160209ec46f09f644dc481823708ae4d7a03fc46f097613ec4cb824f0b8a24f2034c01b016201a427d807f1b963f4427d80691ec636e203fc01b00d2373c05884fb1fa212ec27d846b1cb6))) (q (ReplayFast.packedGroup 6 0x191c18687c3046e1a2424a884883a3010c0d18a5f00a24d1c105802d03a213145aa41a380860394323852103460c3418180e700e606e42d4c23719ce0b3ebef86c083731a2434584990039068e021864700a207440a1873d034627b40dc94ec8347191c02180510e7a03940e88357059e148439d893b055e4ecc0d185df0f8216a40ea855f044e42c483582f7217a1b6c5fe41a386ae068a39ec31703c2084410541a389f205540ea81a3044e42c417b80e88e7701440e883570086191c0a181b30a42078c32880fb29da38dc01080270192084419f83172fbe4ecc39c86871002068a39cc741044e1c54858906b0f7642f436d8be3182a305c1fd8bf28d7f0f04858462599ce167e15786c08a4303940e481d087833a5429090d0844f49bc312836906f62f520e8c18701c906e64f6934728ed03962bf80e4826b390cbe18fd281e3167c1a740e981d258cc871873d21b503a6751873d1d390396074864707ca0744181830d0086078c07881b90192039438a81d9026a547c34441b983a2191c07483e5008603c40dc822706b7050c0ec4227863a089c39d41b98c8e0c0c186835b003a12640dc868886b70c0c18686470d1606e60a1813583b2200c11b8738821325c45c68b77003a04d45bc40f1808603a452f864707ca2a140e8830d03c6029c07880c901ca2b9c38a8b6316ea1f0c36083d9170230ec0dc901e81e31944573897117122ddc5ba835b003a116c22e8b83170e04248b18b8501e2484c5b1435b95ce2e343ad813585963f1a074c1d10c8e010c16780e9026a3392197cadb216104d6181807300a2079cb8081f1026a1a3424c80c710164ac2167c64703c612c496782cf0d1214641e081ad0d8103a60e8830301d2031c19082aba7e6154c63640e98086074418180e90c8e050c108805101ee13e415586f1065d0aae18182ab005207840f5881f055e1a2c8b793b2865f014410482591fbe238472142ab8c8e0cbc0638321055618a435f432f8136014493689fd103d03a6323804303a20c0c07482118ab60cbc12640e983a20c0c02186510d2a0d6c06380e906422b9c5c282110c522e24b8a8b8a86b70c0c20e807300a21e5c01481eb103e1a2c3ad835b15ce2dfc5c08c3b1f791e5e0198ae712e11d1e20397370e770f749d94327a17a10f41934739ae6e1b02394d771041507460e883150636010c2bf872882632df45bf8b91170212bc3ab813087cb0fa41f286c08e5301441269347041600b4112d7ab102603d20e8c051044a083401681e103a108961128143278203e401084c48e3b10f485e44c58a9a1c72197d16d065d10f67248169200d0f0639b91f6864f12bc6328c6318ce0fec6304225844a33dc193806b2e02031c2a181352d0a0472193c0cf00861944573823f971a2df45c48b810e520c8c17d88832416242c4a19159171618a44f68b8f0fca5ee2112c051041600b40f087a283a301443d1404380863fda0e3ce99223e3e4498f90d6834f071c179410182024ca421e8e91271e3a4a080ce75219a3bd481896d9219d010e32386e504ea04040218615064e062402881d101ce03cc0f781f913c20c0c38380730ffe0f04add88490ebe339c0d3832083a304043728275098a0c9c0c48051020209d4414823f082a071c0e8807325620664112423f84ea1b9419381891052014408082f3048a08fc0818073026603ec2a1871d8abe118220dc5132ab50c9e193932f0086180408089572b02390c7128c771fbd0c9e028804302020c9c0f7827503f21c1c414830300e600cc4ab9581265e1c7420d81970f191c76372804302020c9c13a871183f20bca378c07308d2566a35ed35908c11526340859724ba1fec29cc0290409116652b8c511882310a193c6e504ea014416d82a727661f0c66342db80a220a407a849318da04ca021c0430bb20402021c6e504ea1a2c8e9810112ae5604997804303120c9c16d8403188a58d2193c81b05761ce49268a1d048a0bac1438327069a004c3cb8dce869b38b47518e9d272239ea193ccad1b290bde3788dc285b7010c40d81890dca09d434591d30202191c10385ef28121b0416d8c45071e42f2021c6e504ea0404262804304ea5b0402892c309320404414807324da0c8409981a783924ac2021c2750dca1a2c09280430dca0a9c9d987bf245d010e13a96c100a24b0c24c95811052207c93694c10086157c095412580a2506440a4101834e4e4c0d381010c2a04940c38ae7265e1b940f186470e76135438e82a31b861a043788b830ad6175c38841a782020494ac081a90c02061c573932f0dca1cec5ba871d1f5a42d40c8874682030494ac08705030e2b9c372827527d6208c08081a7048a040c2a4834d0b961aec3de842105dd069e13a86e52d861a2a086c6bd08b2172a080c5ad0dca09d43458705014e271c0d38a1d02021524086871d170e2d8c5c48b7d0a720c9c39488e324160bda411c6e504ea1a2c0c38ae703525b0c1228a1d16ea1c7485a83d31d890496ac08705030e2b9c3728275024a20a441382750e0a20a402889c7034e0c7c411482980a2008401680c7020608141818321033248f2413c971103e1e1c18182f306824f02092c0510e0a09d496196c109320494936881f0642208e021810d0abe2d5a092c0c70249207e028926d10311c1613a870490330c8403985432686) (q (ReplayFast.packedGroup 6 0x107c1ee881b0d3d072e0728189039510663de8bb0864f0c9c858434597761f845e441cb81ca041c01c81cb09aa08620e5c04301ca041c01c823703b20d1461481cb080f206c1accb8116ee2e245c88b8f16f21f8448341cb81ca072c01c4345808603940838039046e076410381cb903609643638b811722072c8589761064d08de211869b03162e044b8897b205608645c8837b16fa30a45c787e120c9086633e867b08a2081a0e5c9710c8e0da41bf8b7f16f24a8433f94f68073041c0728043039600e40eb80e5031200e402180e5020e15bc40d8c3b17022e345c781098fca428a01cc0e50312042407281070072292c2e082070d0e206c5b18b7d171e25c493587fb12864aac9058cd7170900e6084804301ca041c0e581b30c8e1a2434584b104b20d1449d85d910362e3401c8609046e08621a2c1cf039504260728189021108de36d83c0835b339c38b86c0807341ac8518dbd212639947ad90990072142a084c04301ca041c0e5864703b20f9411b916f0d8206b402180e5020e072c2ec8345040e4bcc569881b02110d163438163268108de34582590c8e1a24258804301ca041c0e581b30ca20d14614823705be45a440d8796868b194407286470d1212c424a868b04b2010c08381cb03b20f940d981e30fde4d1c17a855f0aa615ac27b823705be45a439c42f58ef218a423086f50aaa0d2a0e5c4230d36062c61d8b8112f6407a083c1070373011ca0e410b80d6011c95740f5987603d48354107820e1b84021864702160d1452f821082171a54328804301ca1f44370810705ea191c1ac81cb080e106449d807302161fb4312410b8d2a19443e886e105ea2c3432385df0cca06e408580768ccb191c34484b10366206ca618b9116fa2dfc1b7860985ee1cf21acc0e50312010c07286e1103630ec7e342f58d36062c5c48b1105ea2e3461d8dbd203e424c8458f5b0dba038449688a10c11041e459810681e303c4332423fa9ce08fa083c5ef020e1e3c37087d101ca010c323869b03162d8c3cc8a5f04220d1c19c833f171e2df45c0923b06c60d645bf47998dc22e344b8879903c6191c5bb881518760b141658a4b0fda0b9c5bd8b79268e339c1ec8687055e0a8c2e248159b7a407c0918f5a820f22cc08348139a0633fc1b78d228e7b42d46e190a7216639c4a878ef083e731b437a4107808603942f786e10d16191c34484b1014e194434d818b16c607cc0838b7683e71f440f881f314be33dc39e813113da2212083c7d10662204c5c1855f0aa615ac5c28b872f72139c083481380f6175c6e78deb1ac636045468df2869b37ac89b834c90030064a0c434fa16242d41a790b28f7f41cc0b48e5c8ef700fc95942f785ee42c23bac0e921611ca600b80290411192685894f920d5186e08a8032895f01c48d986b30d5908de8778dff225611c411b4219a17a086411bcfa721de3abc43f913c84330f040cdd0ef08e237fa07ac4af18c2319c1b48c6281cb08dc0a180e50dc203d49018303061a010c0cd867d0cf648c43af87fb005220842bf91bf12fa2224099419b81ea01440cd80e7043201ac04681e703e231ec0194219846e176411b819b0086075407a80f302aa0394370920306061b1c06786510c92007c03a824d15a6096433f807326821ca430d835d0f461a5435a86b10f86162c27890150eea30446098bd30e360864b8147758fc21dd43bd878117de2fac5f88bed0bea5caa3decba707f62ea23d1cbe518360da45fa46498dc2480c3bc86b10c374054262cc1f0c3619245fa419b8afe010c072823701ea1314181830d00a2078c0cd8021003e01d407b824d15a619fc9a0828110e1066e37081e30c8e066c0ec820b0626149438a44c581ea0c0c02187a3098a01d41268ad2898b1de4314824d098a4bba3d1c0e50dc203d4901830300a219fc3de8021003e01cc07b93410a26162c3e187a28f7b039407a86e124061de435887a3826a1a7a200cbb108022eba34fcb8f17221a7c5c9479796fe2e3c5c883fb17011de6233855308c506863588580833722540d0819b0a4a0c8438a854527e51cee1f485a4841715142c384670d62172a07ac57f01e904ce851825b217903d602180e501ea04cc37088ea8267010c0998a5f01ca014407a820b040e19fc014934106ba055439d4133846e03d40aa804301ca1b841ab8133237e050c39d9435098a38da39dc6c704b219f41138729a1624d2419345258b125c92193c2f709b2233441680a31ce104ce193823701ea014402180e50dc2082c9a3802d03c204cca7688eb0a490e9635883a508cd14962b0834b0ef10c9e11b81c901eb010c028823701ea297c39441cd97fe1f4c60140f581ea010c028823701ca1b840e6820b237e0d6a0e6c051005a0784b1d40f5846e0144021832714be082c01681cd01e90c9eb42804300a208dc07286e106ae5524106820b0cfe19f48df83271482050c1b5c52501f10c9eb4281b30dc21944193836b0362272c2de934086d701c4a1286b31866119c2a680f8846f03943708043030e108c5738b8103a325ec80f8aeb2055068ea1280bf0d66500a072c57f01c903c6078836b29d103c65ea837717bd039607281550086068c18a81d101e6061c3a38d07046e17bc80a82df0ee614842ec8fc720120fc4078452197e62fd43ec8bf881e342c407890b2846f) (ReplayFast.packedGroup 6 0x42f44e586750dc242f426283030ffe01cc1f4835a83472b9c11b8b9117021ee45c7419580a203f424993c118da47341028023251d04763c581c681ab151c08e40cd819a03540ea818681ff039c09840d5819a03540c440f3838e066c3c540d581aa033432380250086065418180e7034603cca6180ff1316263c1b2897c81ff191c06681e3004a18543408187102e23a42f7816281e703cc07380eb0606191c012940b09321ffc0398a8508b6117407f8186834707e4323861720d60bdc11887ff00e62a1422d8bbd17560b2c5fe419581aa191ca6180f1004a065434080d50086033430a861703c6191c83582f703ca205c47487fb04c6068a0f2c98f12fa0b344d341a383c6009430a86470d02061c02881550c2e23a47dc8774832b035432381952986197a0cac0d52d66010c06680250c2e191c17b80f52986055432380250c2e061c2ef877509f2068c02881d301f50356066818703aa0352083c98b130e0dbc4d840d58c8e0094a61868303fe089c32381e3004a185430b8685019a06240c38683040207fc0fa8155008642c483582f704624d04151877509f22d5413187690bde42f436d8bf312ee305a066c647004a185402180cd01aa041c92680e5032a200c2a44195819a03540128615020e4934323804301ca06540d6c1ad07062f741c48bb6835b2df45bc838517210656835881b021504c600c96ec82172de45c682cb16ed041e02180d509aa033432380250c2a078c083830f03f20c540858681102e23a40b18a7b0bde0652085c0d5004a041c0fc8043019a042c40d8236820f010c06a84d5019a00940d6810706ba205a083c107026106b602180d5019a3114098d06b1036320c5bc40d5819a191c012804301aa04c4a6183030c8e194c20e92c900e618540f287f1035a16a20f2c6470ca6502cb5984990606191c039841f0ffe068e0648cbb2ab504c601280d503f2033402181311336042c0b3c16703460df41b88bde83472ee41b38bba82cf2dfc0b38b78832b2b9c3ad810b16fe059e1b28b808263009406a81f9019a010c32394c302162b1c5bf8b8106d22e42085d06b026a30ea06ac0cd0086014432380d501ca081401680230449039652f833f0421035601280cd00860144323861701aa039434094c3188a0bdc085955b15561fea085c0c901fa124c2768993102d039601280cd0086039407a8107870214b45c0837716f903d6858906b217a086436d965517e62f141648bac81cb191c32880e481ab2b9c3ad8b8d17022df41668396819b191c0128617008607d40f681ff04021a1434194c301aa206c26a934101ea0334936803300e206545be8b7f08b60db417b8b82819b191c27a8115019a556c9f98319063a0b9c3b492c90b3d03560f180250c2a191c342804301aa042c8de813126820a8c08383cd00e24b02098c13512e1041e06a80250c2a042c02191bd03ea07fc34181e30c8e1a14a61810726820a8c1e683d9039e5f7a085c0d50c8e0094a618683040207fc021810b004203f49e08569044e0862085c043004a07d40ff86830c8e530c06a81070c8e050c0ec80f90abe0f9417a410788462b9c07a40d5819e191c012865129861a0c0ff81f50fa217bc06a40e5a9861f4409a813081ab2b9c5be8b9116ee2dfc192872505f60dbc3ab80d4807302f4b1681a2804b00e4023810701ca010c01281e502ce0cd408543a5898a42f409987a305c32eec5e483fb1771042e03582e1061e1c3450e8c2909aa011c08581e70066206c066811516f20c742338133083e1ac426241e581ca009401c8047020e010c0f28327066a0e921e8c4c50cc90e9602381a107a21b72193c06b08fe023c2ae947c85271f4c5c941e581ca00e40238335020e00e401280e509aa19fc0d093410cfa01ac0238043052607941d2832707a348cc2114327898a0c9a1d2c4f514824e4c1e84025807201ac072802505c228740b3868a85c3011c124833b0119059e035804703e24aba012c10701ca059c0c482070d162a84323881b29862de45be8b8f004a2dfa0b3c039008e041c0728043052609241708167066b48cc0c542e188461d1c17041678c8e206ca618b8d1702059c3f287e3071e2e3c19a8b9082cf42f40b384468527042c01cc0e503120a4c021803914be039426a850b0cf64d04083867d0ff648c4a1a83a5080e46fc36ec6dd10361c5e5c08b8f0fb62e4a36ed0bd02ce2e045be837716f10a4e07281890525148629086dd0fca1f7460e46f5859a0ddc5ed40a9982a2db45ed80a9180d0a4e01c804314be142c53d82928dbb30543ed8c18852700e4323804301ca297c1088339020e101c8df881b171a2e045c78b7d16fe1f94149450b81ca06242854665a17a1826099852d97765e145e4450b8086041c01c8407237e03943288327098a45a440d852d0f2d0c9e85e8167064e2e045c881f106f62df2228c4c5044e42f2203c9ed27e615646364327a17a059c11bcb8117220dfc5bc4219a16241ac85e86db0397305c60a87e117e500e602180e509aa041c01c81cb04325bac072818901ca08dc1038c29080d08de0e5804301ca041c01c82370366194433f881b0ade25c43cb835d2681072e01c80e503960c9c33e93d8864f03940c481cb0086039408380390d8e206c26a8451040e2df412c867f26820d745bf836d11320c9a228cc29066e)))) (q (q (ReplayFast.packedGroup 6 0x3f1c066c0cd1a6108065c88b8f0fbe2e320f9c4110363103c2f941018c8e339c3b887910641025e323802504fe12e425880430d16180401582ff03f2040404b81b100e61de40d0c6bb034106c61f381a19f8e0666adc8d31057a0b2c5e8409799ce1b040cc85f3101a15ac04b83df03060eea0ccc1991a0e20320ccd203023b0b7c07481c71c72366c2cc900e8203009413f868b0e2200aa073c11d1c7233cc724931f1e8100ae012827f0d1618043238043096212e401580e701ca297c10883bf076e0d1c0aa80e913e617bc0c140e9901a0662073c4b90086009413f868b0c02191c25884950262039c0d08653036207cc20687bb0de2556c29e8cf509ee1aec27c942523d603a408040cd819a2eb415e8bd082172d8c085881483e727cc0c183bc8363191c0d086530972039c012827f0262010c345849506c2339c2f987d1081a0c8440480970a86157c27b955b0ee20e548f581a396fa48ec5c741a18972039c012827f008622d2073c02504fe04c4015864701ce0ffc2058413034227cc0ea83bc834301cc6738321039e0f149584149982a30643e98c1681cf17bc25880e708d2009413f83bf02aa0edc3458601008612e44f9814881cf17bc636802504fe0edc015864713e6039c360419985be03ca073c27f076e0f7c1df9555055d00ae012827f0d16191c02184b90932039c12281990e0a1e1c08180730196044c0c1955b017a0ef41df876b005506660738245004a09fc34581e903f618043238043096212e424c840f2d6a055409286c1022211a42f781498ad60b7c08e4125881e0edc1f1876b01fd0446153819900e6046c23040ff881e599a073c02504fe039c17984110be5039ebb58024812f01cc35e4043804a010c0b780970dc217ca04bc025092a09fc0f180970f421e543409653005a1c5429e80c98a2613da04bc647004a010c1838051093209fc04b81110192194c07280ff2aca49b49a1855f2a090326012804302de044413f809708d21a2c30a8155092a0c1c32383b701ce156c52f821103560c5c0a480c90c8e0c1c02880fb109200843b582ce81cf0094183827f076e010c0b780510d16185424a849903c603fcab2926d00460494a3b80e6824b0c1ca82884906aa4d0a088c09708d2009413f868b0086055424c830700a21c14414926d0f0e4d0cab29505019313e430084b10972390c074843a812f009413f868b0c8e0c1c63680970192194c0729565004611840929505068204441904125804a09fc323849500861a2c04b80c901ca5594011846308c20e5418383610a9e106c3b886bb1f8e34c497580cd85960b045d240c9804a010c0b7827f0d16025c6368615060e078c1db80cd13da473409280c923ca20342f941258c2a014425c81e316ae039e2f9880d0a264792066c025060e09fc1db804302de1a2c63680ff2aca008c2308557060e014425c8b570a9e106c1a5835526b1025e636849904fe1c1441487872aca008c23082f3081207cc19081112561010e012830704fe025c1de83bf07ae010c372867702f2594c2ad833f26b5010e012827f060e025c1de849900a2078c323868b00861854673926d0192479204bc025060e09fc34081248087191c012830704fe0efc02180e50329010e012827f060e0efc1de83d705b620a4204811703522062012d1c30086009404b804703420c9c0738ccf0cea19e437084231166167406640e7812e010c32381a30ca601ac66780e68347025c0238327199e068404b80250d36062c459859d00d6011c23f809103ea2e045bc8b7d171e0ddc55641a18afe025a073c047083a29b4b3f40cd8dc206841e84097804a185402180cd0dc219e433b867501ce062440d8097113646fc92684d526820d7422c906b217a077c5c88b8f0d6a0a4a04bc0e7004a033433a86770cf21b8430a820118520c3c0f782030b3a0c6418a809709aa068c0ec93410b7a06c204bc09b00e2025c402420181ce206c01280cd0cea19dc33c86e10086194426a934106ba197c83590bd17022de41fa82c90f2e59545bb40e78086033437080e7004a19d433c88eb040108964be8fc712f20af44c04201a37e065418183132e6e07b4835813503bd07b656394ce832b04c40ca40e78086009406681ed02aa033c33a86790dc2061c100830301ce480c112898f12fa26c44d687e10265089602180cd0dc2480c01281b30cee19d433c86c70c2e1804053865126821ffc2ba835d00e60e943e187c50f661ac4aad84e509e2117c23482250f460b841738bf706ca2f9a173c37306fe2f7a112d0b1216a0d3c3ba864d28221c8c4eb88e314d2143499485991aad080601280cd0cee010c33a86790dc2089401380c92682556c3b48200844b009406686770cea19e432382250cbe14b41ae94f723c6263a112c025019a014433a86790dc242f41128029250a081411bd6551359089602181ed030e06cc01280cd00a219d433b86790dc218540f1865126820894011820514be59541ae83a507162caa112c025019a19dc9a081ed030e06cc02186750cf21b8430a865106ba08943a7947714c908961d286b10ef107b601280cd0cea19dc33c86e1008619440f6802701924d04aad876f0ed2080490181a303660e92100c1312caa0f420f6c025019a19d433c86e10086065490181a303da059c11b9169098a10f20f6c6750dc2) (q (ReplayFast.packedGroup 6 0x1f9433a89a6815300cc0158647097219dc0548653019617642eb84248197191c012803301ca00ac13f840b0682032c17f81312aca299401187ea815319dc34084950c2a00ac054853f0bae009401986470056065c9f9824d04fe1d3c0b990a3032a06620cbc3e50f8a172a0cad3f3064233d49d686bb0c4902a601585d7097200cc09580250d0209fc17f83bf076e0c5418b86470cee185401585ad03c6029c29f819523ca18940c1807129ea4d0c3f5856b02e6428c0cb81a1059a305460b8719015106865b28bc71782282c5db419797da2fd45eb8a0b16d1065629d818282e7072c0b987e30fca306a0b9cbf50fbe2fda095c5d90055044e30a827f03c6191c072868f05460e9c2cb85388223161c6a0410d867e115a085d203080e081a065d1eb0306042a019c02b004a078c32380cb0e064b0caad86150a8a161c1518027003e00ca065c02b0dca009413f81e3092a04343458a090f421e5438a854527e61c1403983210fd6032c27b410d893200ac08880250c2a1a042ec870502e610442048c3900e65e3429f87eb0ada4fcc190810d0f82170caad80cb2561043620486470dca4fcc19080730d02125424c811106c2043408987ff09ee556c2928395025647ac10081a282e71c14372827f05e607cc0fc88291169044604c84b926820a046a192c281931e340e3402b804a09fc323802b295a032408885f3039e0ffc205893b2f1e154c9f9824d02e60e9cb3182070cea18920b9c1110192009413f802b295a17cc20583ff23865e3c2a993f3049a226437881cf03aa075c323869128161804363889b02e608740ca85a518b233ac02089bd1fed010601d8041007e353a0cac027003e065c3bc92b122d905ce183819482230324012827f005652b40d840c9804a09fc01594ad0c8e03242f991c31132044434686910d8e12bc3b9879502e615d42c584f127e606842f481f727e606842f487730d8e06cc17f83b1049a2b4c3bc84610d6611a42b681d9031a074c67581df03ce1364466882d115259e46a893d32a6238542818e0483bf08f468d8f5527a63ada0e9c1df03a507dea1a8207076a1184117815508d209c410d8fd9007607dc6a2427189b223344168a390b360d320e9c1d31cc242248438db720e2543c77141d389b223344168a390582166ca228e6283430e841cd820714be156c8e6889682e7191c13f869129ee04bc1064111804a09fc01594ad113217cc8e18601022209c410e81430bd20a643b782628223185401280c904fe00aca5691c31132078c32381110f2a165c33a812f26821c542ba974309ea13c4276812f0c0217cc0d081730ad615b422d85210fee1ffc4f986bb076a06640aa80fb055505ce2308bfd17d2008c3f281d302e62ffc90183b4834317cc23484610046074c0b983b503f2480c0d0852082e70e6c4f9820515421482088c6150c02009413f802b295a22642f991c303660324328940b046e4d042ba81110b1613c40b981f924060a4c26286b50d6227cc22f83bb08d20554165830705560b2415e8bcc859710645d742ab9f7e4ca41558e628583397489b8db285574ca4a2b8e2082e70edc4f98173098908de0cb9285046d0836323827f0d2252b4a7b801700520264652820d03de0ec44b84271804a09fc01594ad0c2e025c30080c92146191ca7b880500520264073898f12fa559413882be854f598c3124173a4061d3c1db83150ede0d7a088c7690ede131490183b68193009413f802b295a4cbc38192c32996556c30085970be605cc29e8111004e128409780c9043b025c07341118c8e1b9496187032ab6532c13f94ad26825d0c27a84ed0222116c3fb82f28223191c372955b0a7a165c13f84610046074c10e86c1054e04441af82ff0769074e1d881d3040a2a842b9421d84fe50244f9884f0e0d07ce372827f0e0a203a021d65505e500ae012827f00561e7433d804328120f9c38281f2843737246f18de1272235ea0fbd35f006e3c2cb4692b283e7297c10841e7866638f2021c647005619ec01286810f2a1e8424a827f03c6339c02187150a7a066c2ad8a5f14c650d4230855f100213da0cdc49525e62b4c01940d5a40629041034097833644aa021c647005619ec3608ce7004a1a043ca87a1092a078c50482a700e60c8438a8547019600ce230855f09ed00ae0218499004a09fc0f1802b0cee00cc18482ff03e6025c35a86b107ba087467a807303ce07dc30d40978c8e00ac3728025006607cc1c886e105fe0c2433b849504fe078c04b877125e62b4c38a85f303ae0ffc0e7877901aa56620f9c02b0066009417f83090cee1b94021827f03c607cc35a86b1043a07dc52f824d043633d2149c345178d0876569884708ce150c29e83210f861c520f9c02b0dc200cc901802505fe19dc3728043097209fc323809725e62b4c2f98779098a18a435981f303de0d620f9c39903a6072495883eb064107be7248cb31e8100ce01586770dca009413f820700660cfc155824c806700ac33b802504fe081c37083bf076e27cc01941018a624e6a04bca5f0ab609348b6821d0d8900ce0aa802b0dc21b94203822f0d8e12c425c84c51ffa066c26c88cd0066000480784bd1b3655cc7244033905a027c724402b892a1264012827f0c8e1a2c01582ff03f207bc10180970722194c0398033020207cc3bc86bb0423) (ReplayFast.packedGroup 6 0x185c300865101520c543a780ff02e6039a07fc16f027e5e82054c27f28a203a406480290d16185c30080170ca21f3405482df029a2204073c10d00ce071a054c27f019200a4023868b0c2a1d3cad08023257d00a6345801707ee185430b93dd091206846008bfd00522fa461c886701522fec006912880531f8c01440c984fe1a2c00b94510c2a185c3009789081e55749ee811d0f9a032452080e681931f34207955d2f1203fc16f80c881ff103c43480f3aede1d3a074d45104fe1a2c30a801701d212d4ad88177142e2f0c251930f0c9613bc2b080f3056603fc20583ff00e60d7c3ff83bc81ff0efc16f81f90332428a079c27f02ee56c42518a170d16005cb5a855f0406322cb0640e984fe1a2c30a8611002e03cc251930f01fe0acc074840b07fe01cc08d81e881d303fc074411ba2b632443fb40ff81e6192c13f868b0c2a4c3c25186110c2e005cbc4840f2aba047408180ff10d2080c17f943d057201cc23384f324d903ce00b827f0d16046c07983ff0566102c039861103d2456c3bc41e984fe0842079c11b01d309fc34586150c22185c00b80e906360c54316874f056603cc2c08a5e81e7180409287cf2bde0edc2f48155040601dc0b980f281d309fc34586150c22185c30080170f9a0acc092915b148207e41df815502de16040744125819a428c16f874f062e15542b59380823709fc34586150c2e5e24207955d02360476207868b0c020c543a781e905d607e4092811c83d30c5418e840f23e6047208dc27f0d1e126434586150c22185c3008017020607cc434410383d209148ad810303f6046c67a41f38f9a0ae4a1e831700ea118c3a7846901cf0b7c0734127897e325a03fc71f024d006600c807e83df11c463741e7897613420f2c099095a1abc37386b5051603020f1c4c90539077e0288b5683b3183c9714127824e24520e9c17d043d0746196884c839b134487b84cb1dfd072e2b094ec836b206c0c4838e836344248628e892202068e2bb803f02d24aca0d0c0e509122ef20cdc27f08a5065e385870f0f550656089810a814f38ec6598f7e8073029c01c408d808e480c8fd9347069202320bcc1792ab506068f58c5882f3011c12481e908d65c0200bc01709fd04e602383c88227044c835825d1cd904c65e38bc90fa62f2a095c3f11025044e12d82611cbd04368838e8f21964c7c7c2407f89e601fa085d1151d12440488490c5269e42ba084c565259d041e6008bd918062fa43a987d70935039623491f127b9032e0e68c00815330045ff8bfd0fbe4452021cc39008501fe08d854a80733a2400990c48057480c61c865e802f06e400b85cd002e042c01c807f096a078c32380a90fa21b841e588572bf61e6c329802b0c2a07fc2c18357083a16d41a189ad020e48ec4c340a9802e042c01c807f0c8e108c13f95b10152191c03f84230c8a185413f95b103c6160c07285b504720892054c94514be0cfc8b691ce80ff12d432386e504ea314c96186532bf61854210824501c900e6054801703c6191c01c86e110ae57ec3cd861504fe07d40ff80ca807302a40858017096a078c323807f0072044c59d4039802e01fc0f1810b0152191c086812b0b06161425a86890a3a04240988071007104c600b810b015201fc08681e30c8e1cfc09585830b0a147408481a902620c34614818102722cac18e81531f6e25ec5cd8b81036a2da209cc181098a07bc34f4131802e042c054807f021a078c323812b0b06161428e81090c320d742ba84b50d121d041138407216242d485e82f7268e12f432488cb11da04c409c87b30d62561c2d9413987d61acc3bc41318ad65e3a095c5b5022707444c7410d83c618542c185b51362263c4bd8fad06f60dfc4c381ff12f901fe05480170b1a078c323865106c209fc32287a50c2a160c2da807f1362263c11b81f9130e1c9419186fc8153005c25a80a92585042e2f2801682131d34182874081cb078c19b8583248e16d2065d4c30b0616d4083823120d502a630a84b503c6191ca6587931676160caad851d004e4bea044c04700ef01ac23f91ee80673f741e98ec6805709fc32382a70d1d005e0dc801680530b348514025827201dcab09178802f009413f81e30c8e00ac01980171146042c01486910f421e54054810d011102a638a85450b0e4fcca7b824d0e510226323827f0d221e543d0868d03c60bfc38a94350b0e082ca7b820d0b862222014c025002e228c019802b0052043409584250a7e0222014c025006612e413f80171146042c01581e30c8e00a405480cb0cf604ac29f93f3049a081c0bc83090e2a14941cc91eb06b1032e34587a1187d02a613f854527e609340cd40298972009400b8033005609fc18b845705fe4734a1a80290cf604ac3f5826f116900a600b802504fe0bfca1a8033062e115c8e684b90056078c328868b0f421e5438a854508c2157c13785d923d6060c11f4017806600ac012827f015252b400b8113005217644cf842507b614fc08885ca805309fca56864708160cfc08894f7136a089200bc025005600cc054827f295a18540f18647002e1d3c01486750a7e4fcc126807f02224d0203fc97d131e25e411b82c9214500a615181e5134e263c08489ac802f01fc13f94ad0c8e0c5c18a82ff022253dc00b802912fa263c1578205057e27b485189ad250a))) (q (ReplayFast.packedGroup 6 0x5c7a021c50f1951010630288cc807357bc60c402b802e44a2014c6cf2cc1006e3e8801a804b022c020908a803f0b7c39780428037470c00d80250056011c2e392330051006e0158047003600e409f801f0f2605c428b955b026e168c168401f805600e400d808d004a005c0238a890126007c2d08067113248cc04480a903e203345e2800d0225019e2d0812f00cd007e01c802b0036025c0fc830724622c7c3b1801f102d025e00d8683007200ac05787d50a91019e03380970ce61a1c0b184a4812f04fc71b94350abe296a01cc0390036038c015808d004a005c54480931496578c2c681b3002e168c2d392cf019202a460a8bdb181e301c2d5871b0652037417c40398036038c01280170566185c34180390152025a071c02b0036009400b85c70152024c52581d501c6206c5c640e38056006c046836125d50226097813903360222057c09300361a04015812f00ce1fec1ff81788127006c015808d002e2a24290408d81262a840464093808e1a0cb2a91fb2406024a054c08b21a244a47868e95289e422a033c6810ff64972020c6d1225100ae2f2802500360104033825904fe1a0c46d8017151200ac05481d5026a3f4c5c6808b078102a62908aa123f6480c0a781ca80cf010400d80670c2e12c496787370a324c32033c041004a005c159801b151200ac03380a905c646fc10840a9802e2a2403395e30b8207540eb80a9019a18543088795060e0a6407c84ef0e2902a60458097978a2f441288be280cf148455091fb2406066418a809720d629ec0784041804a005c00d804104b209fc44c8a89005606d42e08a4b2bc602a435f4041815e009400b801b1512010430080670056148452595e301523fda015c2b3214600ac89540678e5a0352020c2b31c6601042e08a4b2bc6019c054c1b3011607540e781d70b5630545ed8b8d17422db40828b2680830acc02080678056428a020c2b3151214840458aa123f62f445d68199029e34ec0338b6d0082594403d8dbc814f09846764073814e4acc2458072814f00dc01f8dc12d5e1d0c6e9407392b21a5cb3740258bca009201cc7a523a5009600d8025259e09d467087612575009601c8275003601cc01283510151009613a85970152100c20a802480e709d4aae80a8807309d400b801b15121dcc03995e3081e170406681d5014e00349d4803918aa06c2066c1d5065e03265c78b8d0fb22e4a053cbc518322e345f1837116621ed47ea4073802e006c544827500e6148204bc143110101ce550923523f5019e24596872d5a5eb457240398d9e3ab48768c771bf900ae01597110da600ae75991491e5244fc87982331c0500a68519115001a3a647878f6321ad006e2f291c31132006c01580290072019c0394093959e052a039c195002e219c006809303aa0cbc62c40679872032430a868b04b2019a01cc0170052219c01582750d16185461c8038804b091c012927a8073024c13a868b0c2e01cc123928108d200e2039c0e50912032a014d1c30056006c00b802900e6025c30b84b10d125ecc16f80938126445204bc259021605cc049c00d225501ce12c807281171b6c36790a08113011c9a392be80e70324033c10b0d8600341e040298056006c345861700e602240148173002e194488a813300ce44bc7878e9922aa435a044c68b0c2e55749ee803880e71a2c30a80172caa1d3c18b8315029e01cc3459655240600a40238205004615ac049407385720baa015d1c3199e005c00d802b011201cc12c827510ce0fb404590a3228a44ac8a78f251bfe12f4369805901c5022e0ea813518b101ce34586110056006c00b8073237e56ec201810280e7005c00d802b00e646f4b2380cd20d607540f68313035901ce0158415080601cc3458611002e0bb4a1e87788113480c61c870b0c2a1a2c13a8089237a46fc3169347014d00ae667802a81130224520847f0e16456cabd402b805609d400d808b03e2297c04b821906ae089a04bc27513da088403a8778811700ac13a80170566022c04b8173214644ac8a78f250da60a545e84097a4064d1c04b40c9821247c204bc5550ad61182045c02b04ea005c12c801b0ca2180430b81ff019208640b98227012e4e1c083835707c256140aa8e43011643ba064c02b03fe185430b801b002e19443a783150f9a0c541ab82270ad60bdc083402b81921a2c30a801b01ea00ac52081f902e61822015c68b0036032407a86150c22005c074817300564e1c07340e98192005c85182b30199039e3a78125062e0ada064c68b0c2a184430b801b002e56ecaae80c9045e091452081f902060c7407382df23e60bba073c68b0c0242f404b83811ffa3f949948d6703de386a064d55d0d16185430b801705d6574c06483150e9e0b7c05440c9802e1a2c17595d32aba185407982df0c2e02a63c68ffc814f119c2ac8462803709fc3458611014e56c40bb801b142d029e074945104fe1a2c30b8601019200a405483ff004a039cb8080ff014e44548518241038d03fe0638298814f02a413f945101d20324014868b0c2a30e400b88670ca207540988c59014e019c71e8cb31a25039e054840b04fe03a4064802907fe0094023927a815309fca2880e9019200a434586150c2e180400b80a9148207e41db83bf270e05bc16f865101cd02a613f945101d20324014868b0c2a) (q (ReplayFast.packedGroup 6 0x5c7ea815d288a20b446694f11bf9030e44880172d4e18042cc8dfc814f150423880a929e2096446680d50cd9023603984b5097a006c3e88017011a030c3da80a709ae233441694b904b20372073c279007e135cb3788cd02aa22a407340a7803601cc04680c30f6a1f4400b80a71dbe4064078c19126c9029e3da84b5097a006c3e880f1014e135c46a886101e63bb40ae80332d8903ce32c8fcc814f005c8128275014d03c63da84b50fa2005c13c80dc818712f400b80c3007e03c477590232cde21ac0ae815704b241ac0e98f5e81e300fc25e801720c603a626b966f119a05540ae882d115252e412c8fd501cf5a9cae08ca881ab1e94066c2612059030e25e903b1dfa135cbbe8191232e00040ae815710d642ac7ba809784b2074a046c6cf0051022e367808a80e7006c033c7d10be500a600b9012803700a489080730052006c00b808d012e030c06690b50db60fc40338a751c81019e8068d93216a11c403394ee819b470c73c40c380523f140148073011a4f7c7514097a8a24d845728e791d4e1b3c0618d61001a025c74340c3807611c4b28860111b90236014801b0fa2005c04690b5019a1b6c1f88267001a035401f94b9106621e416a82d3045e0a1c07484bf024e31242348df301862fcc976809481ab1b6c07340cda16a3f7480680cd01aa364a066c4bf0d9e0332074d4252219039e006955121ce430c317860500e211a44939732819b0984624407380523fd400b801b0052033403991c31c8101ce85a809d166201cc13380a3105a23345ca914280e7027459890b500e6403436784bf007e10a41308643014a3124415888f01ce42444488de881cf5abc06ac8911f8901ce04e8b31216a41d486c88910f0201ca066c02928a23a8c046c029002e02347ee803f2a8620b4466951322850236014808d1f89032636884c90c6500e6302892680533fdc2f28028805701c436784c90f6a234c4659557125623b430e920908ce123c3104029819200e401586cf00361f4400b80290f9a5ecc54495d301c606744a380cd001a544c1cf8dd6819b251c264803b08e20034a78965111961804bfa868b04b202a4bd78e84819300e401586cf00361f4400b80c9096a00a43e687cf2f66219c54495d3178606743448947001a09fc0ff812b2149032601c802b09921ed400d87d1002e00a43e695d3033a251c367800d218215ec46688d311f6569485294510c0a39ca04bc47f22d500a6014802a8127555c30e86ac8073024c01c802b0d9e1ed400d87d1002e470c04b8d5501c6306204bd1c32881024e04980390056470c04b8e5d08e203242f28e6281931b3cb9d88cd147241acbf891fe812f470c13a85e5003601e401586cf0f6a1f4400b8e7b007611c4b9d88cd11a622a447d84410c021a2c3b98a89032e1f9c69683ed09120bbca1e86ac812700e4015801b002e025ca2886cf0f6a1f440498d5500ca3064b1687cc812f00e4a28802b0d9e023472e803b08e25cec46688a90882180446e8e632a9a0b8c710408d8126006a01cc5e5012e00e400b802b0f6a132436780c9011a41ac015801b0fa2005c06687cd2ba606740618dbc819b1b3c3da80cd01aa28dc0a6856b0abe154c6118d471a6e085469f40cd8d9e1ed46dc850102d2469464e88d12aaa0b5c9fc408d80561b3c3da87d1002e09d40464097802e006c01587b509921b3c01c80c90fa2025c25a80cd1f7d038e3e695d3033a030a06ecbc31831033644882751b82029e5e180a681931f4401b84d72cde2334469882d11f6028412c808d20d60e241be87e6812f00e400b87d1003600ac3da84c90d9e025c06680c91b650336264889104ea37046e5864304c215dc2808a7326f9025e04e803709ae59bc466882d0142096404687bf20d5023660c88672ba60bba01cc5e504fe023401586cf0f6a006c3e88017012e024c066816f0071033621480cd01aa28dc7ab846927f2064c46540cd819a35d206aca3708d2553484940cd951a36e204bc27f007e1b3c26487b50fa2005c238973b2ca2511cb3788d3119e1804393815512560e4c97c95ef1a5a154c8d98d3f050e139c31f86aa811b09fc01586cf09921ed400d87d1002e023404b80c9912241da04bc0931b65023601b966f02aa00e2015c02b011a006c00b8097097a032425e86db015e470c75640c98db642ac1f891c31cfe099c26b88cd11a620b443c8a29277a0b546e985931ee9025e2f280170036023425e86db012e51440578e9f01923594a288a37029a11a4b9d88cd11524b4c3fa8e2e819312f401d84710b32511c300850305c638ba057c03f2ce6135a04bd4511cfe09fc26b88cd105a025c86f81d31eea00f4aa14097a8a239fc26b88cd105a0034864807104fe55647ba83072606374c0a58a312ac227f2046c08d0055024e34e82a505424dc2046c01b002e02340498fe3012e4282054c471132d025e25e801727be3ab400d8891002e37f401f84b50fa211c4a788997119a233c12c88a9072619b45e186410f3e180406a92f912721482049c01721da024c84b906b012e470c73440978f02068a049c0931d5a12e446c4093912212f40498def1b8a5aec9a74093a9e223344168f4b226d023600b808d26c24282046c01b002e022c850801711221944a0990291bfa44ec12791128117005c876408985662f42033c8d310f2) (ReplayFast.packedGroup 6 0x554c4658011026a383a008c6d91cee554c46588ed119a12f44368577274200449cb828708fe04fa002c1390262402406984bd000a24243068ef6827304c436c9009027204ec0c98194832f11c442c4195aaa6232c8bd87090c26358a0c9c4bd007e32f209cc1310db2402425e80d3032639dc2bb9553027223320c9d0090262034c86d80058db212f42bb9553197a233400293a08263034c80490d1027604c474a417f8aee09aca5c8831234a20ac2148f0d0de6042c0b2931f0a06195a0bcc4cb02d505c6006911082d700dc2e940d381a640420acc00d0db218f4be0864f1e01034e7fb900902b2034a0b1c0050c9d056636c84bd291623340db874b0e65052e1e981a917410496ba78b5f04f9044e259812481a73fdc08980d30287003474440d381a60476024941c82273fdc006826b0226034c36c9009097a04747db95532c4232f4466803d105a028c21b843923f211547bd411d84d63fdc06986d900d611e499c928f0239044e8048ff701a6050c08992c5001a5f0470841438226050a0a4d7c11c2d050e25e948b28ba4ee42f78e1a822709ac0d986d9097a522c65e88cd000a00f4416816b0145034e7fb900901a6050c757800d0db226a425e81132aa623342f18f671d09044e36c89a9097a11dc0a48d532aa6233446585e311da357c2bb811328f656246b286351a9a064430541498bc611dc25e948b119645ec4768e5714ee3a74be68e1682873fdc069800d201212f40a5814320123fdc069814b0db209ac25e81491b62588465e8df1006a4dd20a5c26b001a1b6425e814b1f6e588465e80370bc6375a0a5c47704d612f482881492916233441685cf0145034e2f78eaf1fee17bc804800d097a034c0a1c1431bbd034e02a86d9097a4dd40a48df1291655644668d83105a034cace90bc829312f40a1c037197904fea7a8f61128d04e64d493a0824b11dc02a8125089104de12e9594826704cc6f241358aee18f4697800b0de504ce88d97991e1904c60168f0c8257018c7488d2f1c2504360868e90824f042c71341258a9a53d208ec04908f211348e881f51789046e03197c8822b018c68f41138d9a18dc4d495f8821b1834785410b9d7a00b6265860c803300b400c410980d6154408a87f72ead041e3498f1a820b3c6c081c4c10c1903fe14a8a1481e720cc416848b091a248c466948f0621030e13586cd0c6e0a542668c9f1a564674125893f2732567c35482172a9601841ea888c80e70fbc1348b15124a21ec537404384d618f4b9c828d2e26286a019c4b1148e58e4b01401f9132007c7fa87d1003602340198073018603cc3678043121903ce06180330fa2006c0468073008625ec211801f002e427436d8bf2811b00cc00f801b002e023489290491d26422436883f5051e09743028a42811b007c01980c300361f4400b900d0d9e0234486409782ba03d2046c017003e403403987a501e62e54466882d1152025c7214033803e3fd40198073003e005c061827b264e519404690b507e605648068b9511aa21840e28b051b2503ce00f90e28067007c019912081cf00ec0794033803e006c00b905b01ce42d4019900d1632390407ac03f070d00ce1f98e7921ce3ebc1c38b95006e23546e68861112200ccb6340e7802e007c0398fdd22861b3c25f80e71c8103ce238965081e3057ca3491a70861007e00f8ff681d314c430e846480835ebc6bb401f803e030c1fa80410db60aec00d87d10be62d6c48240d5af661f1c3b484a48187006c7db40af91a6232c49588ed03c5022e00b90628083007c36d84bd0082554c469892b01161ed43db4097896a00fca5c944504b2055434596b32b85022e36d84bd002e02bc72340418036007c15d86db00e6005c7db83f5011600347f180970db60104aa9408b8fa2005c5f989450846219c0d787a5029230645d085550b62303200fc01b0fa2005c0458073096a007c06180e91f6e035400b90a081ab2d6c3da906b084625ec69287cf2f662a245e1868903fe0352074c7d1002e39a43da80e9097a003426b80cd1cbd03a672580f11c15030e03984b511b2030a06ed1950a6d030e00f80730116005c7238275018503561f98812818712d43e887b5002e0372021c40502fe0a0c0214097897a0354739408d84f610140bf8042803f01cc045801b002e1b3c7f180250d9e12d43e88017011a025c13d8bc316b64e0c05680150b4e1a2c05e94fb003d025e00b8e46811b005c3678fb7011a51946fe84bd29e2232c8bd8a771da5024e1f98a9c811b005c3678eac811712f400d801700e602340458093007e030c0748fb7070e003426b815d02ae2334066906b105a025c7a940e9807e408c26b966f119a05740ab882d20d63d7c04bc0972971030e01f84bd002e2244061819f1f6e0e1c26b80e702ba03347e740d589ae033603887b5097a03d2061c03f097a03a46d780a901ce0332049c08b011a01cc25e8017012641ec3da800d09ae41bc465807101e5024e25e801b002e224406187b5033e3edc26b88cd119620b447689ff012603fc038802b01aa555a07fd0a51b8e057489b4093833e09e404981d31ed103d646580f38056555c47680d5850e18744a3838d08cd030e81d8dd3006e59bc0ae815721563dd4053c27903a5022e04680730036005c04580250d9e12f43e880171122029c0618891097a))))) (q (q (q (ReplayFast.packedGroup 6 0x5604267814c80fb3f7c7679013026601f40dd80370bde099434c9014826758c4721412b962a39c203ed631035a04ac09b81bb098200340e7807d02d64f9c2348133222e4d2c7c14133a29612c409941cf80b200347468eb109624d2471781232e0e04ca0ddc4cf02dd06c600b8eaa835b58c47678e431f6e00dc02c84c102be4cc414f90150bae5e720bfc3d320b501d69468075235d05de23b951b22c212cc04c928d05024ae20b7c0172021053600b911082773c2400b8f06826f418c267801720c104ce8a581d9228504ae2678f23002e3c82094c0710a8614fc2e240ad84f612e49c180ad00960612093c059053652da086c5772ee5042e00b90ea820b5604a1284732e5a109c8d8820880fb048c55883ed289620b4466882f072620ac8bd803d00b21304a40807d09ae0a1c94c407780ee3c02081d3a5105656b207bc58b04c613b407b40c381863bca071c4bd0361036e00b9112818b1304aa985770c62232a061c135219101de8819525105645ec419892b10f2030c881401b803617bc37d80170df1010e3008442804b038c419401b8036010c96b80248037009402181ad2726006a012c02502963f04012c025258a0312012c04300ee005c0d6802501b501de03b80c5258a3c3203bc0b10086005c0d682b300ed03160218017035a006c98c80c50db6036e00682b317a20a341478f08818b010c0d6801b2632005c1598ecb00ef3fec14a86d117a1010e0218077213d010e02192d50189036612e828d0916123c49b40c5808647e40d680c50db601dc02180d9035a031403b80430db64b140068e8b1e0e440c260955910863e0206cc71301b503167fc807780860fe402191f900ee010c02481ad258a0314919800d0daa397c83f8ee1098255644218f52818b422c03bc04300ee06b4024923304be003424292c50dae17640f384eb09ae4ee47804077835a010c02492c5090a48cc421810d0bb2097c03b8e131d0604ac749407780ee042c7c440778dae031493084f91066553c4918601252d010e06c909f008606b406c807714ea1f4491687ad035a1b5491697a320d5036e3e887ad2172003454d8c1681b30364021813300ed036603b8a75035a48b4021948701b1022669d808881b3003436d87d10f5a074c60b877f215901de03b909f00ee3efc03b8e6500860dd401f81ad0daa0994435407781b2010c0d686db008e036c73e800d218e4e4c23f807721ca28dc11784bd1df6135c46980e390f204da06dc0d91d56036402181ad13121b6c12e803f10d5036606d80d91cf5036e021800d01b206b436d80db01c611fc51b8ec681c71f4477993192eb2430c07196612191036e0818042815f02bc26b40d981b24fec0a4804281b3010c9fd803f197e03649c9810481b300340e740c582ca1df493083a91062123c2994043a116449c021922d008606b436b8a750fa242c43d697a28087010c786813b1fb1010e8938043018a38f2043c577010d03169c9802d2241021e9d2891b2e71010e2ec808700863a5c7c6803d05e243ea021c087018a06b436b804301b238f46598b8d02ee3fca021d0b10efe38f436b804281b302c40938f88810f03140d685e5223a1b5c06285e5219a3a4401f90f5019e05340d9807904d654940438b6d106620ac148812910f245ec42593a303a2105c19882d4818b06b40b781d50dae05bc058814d035a03140aa817e818b06b43be816f0b1a05343e88b6d182e03643d683b1018a3cd45ed80db180d05be0d6816f0dae06ea0b7c16f03773a5c8698f6321f505be067858d029a06b43e881b300f21df40b78155065e2b6c0e38b6d182e04a43d3884b0ebe1d940dd8c1928562f8a0b7c77d0b1a1f445c68c1702de1eb20eace9721a6448c5468f8c81b303647c48e271ed615dc3bd417f83aa1df40bf80d902ca3a5206cc58d0fa2308464d80c51902140c06c90cf12b239d2062d2430e6e03120bfcf891c4e05fc7b541d59d2e434c89195110a363e320e9c6d92e4e305a0e7c1031d9106b62bc81ac8187030c88241cb88c255f430d410da23a421c87a8f0b098e04320e3c30b06d506b606991c3035906d62bb8fe88363130449841af8da643b209ac295099a190c12e8605126e20e409a41ad81a6171c2f784ff1d5e11fc06990a3002e45ac00b90ef229e513c79241a3801a3faa0d0cd8f0145065e671819709f5067e298819a833b064431e92fe833701ac2c74199ac3223340db8a390aee166c24b815509f227dc22782592325065e12c9780832718f40b1946e8297003484140d39f8e00160698fdf202204ec002814b0bc63c920a5cff70296065c6ca414b8276052c79285e30009052e804800502763fdc36c819314ea052a0c9c193032b04ec76741939fee390c01f869282b349dc9e89512827317f4a89413580024672002c005202104cea43817080230b14043400581a604cc86d9009000a1b642bb89a9002104ce002813b02665f047894133800a402436c85770852004625e91752aa5001606990d12012001409d8132800b034c868911b002204ec0029009290e3c3426585772096064409a4011a236004487c4135a5125a42008c13b20120b1c78640059fee00140698011026300347eb40119fee4024002813b08520562002c011000a04ec0a481308023001409881932011001609c81310db2402406980051cee) (q (ReplayFast.packedGroup 6 0x1e94a22815d1fa90176238805d035a025c5ca90b5119a09e4ae8405d807611c4095882d1152511421f844102aa057427c8601271642f202dc4cf002e016c25f81d2803f173426780170bc63ab4267801715ca53c400f8ea3019a3aba02dc79b08e253c465c80a88097404400e8d7d1c8500ae004801d08e2049c25b802b011a016c13d932700ba56349ff81551d6a048c02585992c32180446a8ec529522184b508ed48097133c00b8f1d216a178c0258f1e80bb4f7c76e405b824e09cc00e8009024e00ac0468093096e00ec2388429264e4ffc0aa8eb502463c6c25e85992c32233446788d51da222a42be839310c2180c21f9269010607140df82a900ba016c19583c71021024e13994df1db90236015801d011a0164238977f2011023609382730012049ca6f8fb68097024c5ca402b8b9a00260468137026604dc0068009011a007423884cf015a04140a7802b1f6e22ac16184d3119602d49c1804b03d25ebc7be40b5801a05b488b402b815a00ac08280ad08e207440d380b501c1069e05680990096079a05ac0b50586134c1cf8f9c829f0074004808d026e0414056814f039200340da81a7222d072600681b508e205b40d3d45926420554006847128ae3cca0b6c00d075a442a0a7c009011a007409b8105015a00ec238902912764a9c13991c32eca09140e881a70d8e511c2818f3c820b00348808105015a44e4015c4b9005504160068fe71276400c0e49320815b0034238814f0bb204140b680ad1fd905b67db82c3001a1d5479940e19f520384833414f801a053c8804105809a09cc082414f829e44eca1282a1050e026421484bf227212e4b9686430c3a46bc2fd917f094a5aac576414f801a053c0569138829f54842939103002a4e0a09bc08d026e00240468099003a053c0b681e3039e1d54026800d08e23edc16181e71e65073e00e8009011a053c0b681e30132013413981cf001a3fbc0f3c071127604a42e28467084e202a0e7c03b08e212fc365960f01ce2334467860114720e4c97c80bd001a3edc2e28119039e06d44948fce83c700348028fe700e224ec0e781190b8905b60a78009011a00740f18277009a05b40f341e9801a3edc1618f8283c701349538273030a078c0f3c00d020a444a0b6c03b08e212fc365960f01ce233c3008393141205b20f1c03b08e212fc365960f01ce233c30083932d8205b697c93ae829f0024916801d0bb240042388429295e42d480686cb0f96583a046c08d1d9d02d67a7816d20b9023600e803b08e202d4a724009803a00247218471026e004a004c1270012007472190012022404c0468471097e4f9c7db408d807612fc2388429011a17640a788cd105a22a45629444829f0034b0c9108811b12fc23892e90076133ca9085ef03c60234363944709f2053c79d408d8872023480a41e3897e00ec23881e3172a1b3c06685072169078e38e9445105a04ae4668662824f00742389228801300740048d7d0285002600e8127001235f475640099afa00ec23884cf097e1b2c004960f2ca2233430081b71c7e395c8148a090255049e00e8d7d1d5a00746be84712c1e232c8bd812683b3190c43741d7ac6e02da00ecfdf003a075680088bf0345074e25e900c83a312fc9ce41cfa9ea11a44a6852e803f1b1c267801f1d5d06ee1e995be824f3ab40938e16835b2e5436780cc832705847db40678dee019c069418988ee45aa0b3c017213d007600e8fc680a745ec029401d803a36520a6c6550219035eaa988cd105a064a029c19100a6043203ed17b053656bc9b44053abea528a00ecfdf2c620072015c93b00e2026c015401d9fbe01f40dd81a3003a014c0b384cf0012035c23b94f50a62584449d818d152a3954aa3881d0299059e06b86950b1a47ac0c48e45226e20ac476858d0d2a062423b94f50a6258440b3818d029a41840e88f9c82cf11dca7a8543297e251c152816719d1062623b94f50a8652fcb08809b03b224ea0b3c6952362282206bc47729ea14c4a5f861d2c221a542c69425050e059c06b8a151256234caa340d79276063472280d7226e07a441588ed035a12420b3d425013650f435b81d680a7148c0a78477297e1a54029844d29ea150cb0881d2829f40a40a783008057073c2e2401d899e00ac004893b031a3edc23b94bf2c2201c404d86950b1a40a4b58942503aa10541ab8b3102ce42d40c4801c83ab1b2caa988d3119624ac476852f0a620532015c6950056075449d818d03c6079a0f4c8cd119620b44769137029a3a920f3ceab1f46074483041e388ee53d42a194bf2c22026c2c681d983560c6c31685fb03af32d497e41d588ee53d42a194bf2c221a540298523089a074e2fb81d303560c6c31641d388ee52fc34a80530a4611342fb943d128d07460919236839f0c7c08c84670c5a17ec12a402b80e2026c34a858d2a4240a4b589425082a0d5c1438477297e059c40d81890bde007485e90b500562e520b3c47700a6148c8d8844c803b2e045bf831902ce0d8c1b48b7d17220c1400e827508de1eba03ac47700ea28820ddd6310376068c23b86cb152a073a0ddc1bb0345073e70b8643097e049c14d883f22f624ac46586a92aa618749468ea2837711dc8f8901080fb06ec03e4171802e05c20ddc137202506b625e85770b21053625e9644826f56040d14133801a) (ReplayFast.packedGroup 6 0x233446988cb125623b409f8287142a3ab4359863d01c101d6234905100ba002400e8075006e584403f961100ba002400e8955105a233401b80710db22894aa985ef228901fe65f913080eb11a4a5f861d00e6002400e805d0db20aec32884cf1d3a584475184bd2aa6233446988cb036e24ac476813f050e285475686b301a6097c31e929080e301549ba807100fe01cc004801d00ba01d4466882d12aa216470b407f80e6002400e9425050e24ec0c6807100ba1b6403f8e5720a6035cb08905a80ff0154004801d00ba1b6404184d900fe234c1178879273d020e0398009003a017436c8e9d04d600dcb5184bd2c2244c203fc0730012007402e86d909b2233446a882d147206dc436886127ca496c8c38e711c5a097c31e918f04a60c1c457407180aa01cc004801d00ba1b6432884cf00e201cc004801d00ba01fc01b814880ff01fc004801d2f82017203fc0730012007402e86d91e26385c76e826b014258840af80f280e311a415d807112765094a7a94bf2c5a08a408c96652b160a1c15d8083175a298c8e689ed067e2f6c5b68c1517e62ab403f83790dea55bc72b408380f62db41a0834906762fcc60a8bdb05922ab41bc8bc529a20e745c64073801a3fac0048fdf009e4dd404180730152002400e8089018a024c02e86d910b23c4c3c281990bb23c6a062c009003a344402e40a980e6020c004801d00ba1b6423491610c020314054800b00b23c4c2ec863d0c9e3c6a054c08308d245843008073018a002400e805d0db2463c49188d301521764aa98f1a81530174004801d0db202a2062c009003a017436c8edd00b202a626085c880e7020c044807300ea23340db809300ba002400e86d910b22c547894093801200741e1805c80eb002400e805d0db21362039c009003a0224041805d0db211a48b0860100ea5b2478d913100e642d203ac17700e902262599590810700240898fde80eb068c267805d0ca2002400e82bb0dee1b6404180891b1a01d2041c075099e01743288009003a0aec37b80ff0b9a034c082808321c501d6004809300ea041486d8009003a017436c8ef900b20a54062940d0152438a044c2bb011102a623480a880eb024c02784b308ee112c9b9807501c6033438980e70192002400e81591e25032607280c92169039e89d80c92175033607380cc812703fc082800900ba007436c9275119a234c0db886d1256017425f8009003a1b640068092820b002487640e7aa3613e48b086010012007402e86d9237249e412c815509f6338c7cb90571e2e048c02c933e81cb546c27c91610c020174004801d0db2065a066c0e32a3613e48b0860100ba46e493c825902aa338c02e8009003a1b642ff91348127463cb9c8721122e5b340ee809281930174004801d0db2522c4668a39036e049205ac07b16c5024e42a8622810712fc36c80cd2915017600680831bb6003404191112386133c00b800d0106444c04991f108d2002400e800d0106017474440938106002400e800d099e39cc00b90c9097e1b4c15d80e5235a196a041c0b52386024c04197610012007426780171ada356409a8dd28127024c05ac0831bf5024e04984cf002e039c04180091b9d024e0418dfb099e005c004801d020a133c00b8009003a35646e980398072024a041c0830266013c9ba80830266049c05a8009003a3c8426080c902ee02b49da917b11965d12064c009003a020c05a812702663c8423b91610576133c15986f72dde01d4002828d227245048a58a8f0aee0322099c009003a02d40938f2109824ed40998838824f5d8404140b58106044c05a40ff809e01c404d8477236a072a05ac08300aa4dd40418009003a03fc26782bb026e509409380b50be61f4432e8004826f020c45f8083016a03fc004801d015a3aac8a09139026e00dc25e850702a104de755914122723e8c25e955882673aac095c82d2605049e15d916b08d2452c755803724b1039e02780e6820b0aec0c440ff8012007415d8083099e005c0c440e788ee4d24038809b039502d6b088083810600248754083a386002400e82bb010602d473e82351df60a343508a28816b002400e8083099e005c05a82bb0da6022469d82b31cf612fc4c1898104ba23245da85750cde19fc25240b5857634ec77e8e7f00b252dc01b896e8107002404190ea812712fc36980930c5d020e00484cf002e43b40418009003a039c25f8469297e02d473d40e78012007425f862f1cf503864d4947a816b187401b8c5a8107133c00b8009035e0072004cd950012020c2388059098252cc01d8471016a0b14a4b8393241d02d602c84c1016e45ec46594e48107020c267800905760652056c2bb099e1b1c36d80048153471494680570c3a46749bb80fe812f055c07a409388d252f4a5f408d8c3a5d1c46940839b2a020c26780288107002401d84710ca210a425f86d329de039ca2388cd11a624ac3938643010613a44604083851e18fc46086ab0d521d642fa88c280bb12fc317405b832234ccaa9404b80a6232a015cd910326229c6cf400980123f1a00fc1692a1d002600494f30056002400e803b08e2133c02580170b9a32c4006801f115653c4466882d115210fc22084f90c02050ca22815502ba4e2c7e7401f996217342678017003e016c02e81d3099e005c23880a929e20964466866d105a))) (q (ReplayFast.packedGroup 6 0x3a54004c009099e00a40294009801200bc019803903450026017800f007e00cc00684cf00120aec00d86d3097e008c76e8f050afe16fc760400f806600bc011800f1df200e400e40338012259c0118ece805f133c004802f1c86585400480330da6012c01784bf00463c4c26b800d11963c149c997af1e3500ce0298009006651947e3403380122644019404b8012012c02d96f50345016e02d86d30012012c25f800d1d124e4c23f8ea3297e0234aa9405b8012012c448805b2dea052a02dc0091322012e011805300660034991817b00963b22019c0231c2d00be004802f00665bd400e402f80e2008e004802f0afe0024267802f00d6021423f9339023e4e4c02d802300fe014a02dc4cf0012016c15d801b004601d202dc05300b600bc004806b099e021423f9339028e047c9c9802300ff005c8a185351f49016e011800900fe01ac23f9189099e014c00b805b001101fe042800d0046002402384c1099e014c00b800f219242146c28fb7007e091c13a92bf088a2b4a02dc01b2045012e004806b08fe014c04c8047099e005c0e5402f80a6003426780db0047020c0068009004604e4baa8fea80473f1c025805304ea002412380b1099e016c009846900fe33948f080232aca38ac017407f80b602c4025801308d201fc02982750012519404181b323d603d4a22882b106245ec8d2808b00d64e4c99c811f01121bb46398191226210c47cd408b801a014cb548f7f222a1bb4078407f80b6012c029800928ca091c041800d0bc601fcba58ce5118a03d488a407f80b602c4025801308d2178c0048083001a01fc03593932672047c04480f50d9e2e540ab88d31f3624ac0ec40899f4e14d48a2407f9efe025c88a405b809600241238083001a003c02d90c521b64e4c67290e31ee200f42b8405b801e178c8fa8083001a178c0258009048e130400784d7119a234c465882d125623b44ff805b19ca3f5a02dc083001a130400780091ed23ddc035939308fe016c7b7407382be3f6a025c07f085200240299465010601cc0a18e9d27263a8c219804a80e7014c00494650982178c0a18eaf272611fc0398ea28107020c7db4073853601ca041c053099e002400d8275048e020c00680472f2648cc23492bf1996528402b91ab11961b7c174408581a2014a041c6ed27a901fe004807f00a5012e7518e9d0096554a02dc1910f6a2dac02d407fa8ca00ca03ac08b00a501ce00486cf015d014e029901080e3003c77c405d80ae462202dc6a701d216e2029c009099e014c9fd8ecf031e002462a81a280a7003c7ef4033801e39ea00ec131001f0074267800f002e014c019807103aa016c056805c803b133c007801700a60074805405d897a5a2a02dc05d003a133c0414033801200cca2e807e80670034019405380124e4c267800f002e003400e91108067007403a84cf0012003c00b86951c32019c09d401d8012014ca2e800900a601ac23c8075267247e403986d9010a09ac02d801d0c7a4e4c0198f1080b701cc04286d90012014c267805d003647e403a8ed901ae016a042c00900a6019c03a8e0680e7017403a8ee680a7002403f84cf00ba006c7db8073003a014a03fc0090286317c0068f0500eb133c0078017001201fc0428075272602b203ac00900fe003c03391d1045e02248fc8071010a01d42678017001215fc146825d130a55ba033c06b08f2019c2304089801e133c03a81b0810b017426780750107059c007407f80ea133c0b8800e80eb01d408e800880eb5f04039c00d00ba420a038c4cf0012017400d8fb680cf02648b0951b236a042202ec009048e47440d1405ba7263b6a029c00d001247e4880403380e61804a99400f801247e4007401d8db209ac00e400f8346003c0198008801f017402d806700ea014c02d800f2271014e02e805b001e01c402990630012224496b815f00d611e4793914702021182029c00925ae014c02d800f20c1014e00492d700a501d696b800880a701c4004889100ba016c0078f2102be002403584792672047c8a080530322356a038c00900fe3ab4004807f00b6395c02e800900fe016c448800f1d56385c00484792c0613e49a58ea323d64dfa02dd2d50011003e02e865100ce0174038800900fe003c02d91351d3e3c5c82b97dd2aa65df4466800128e1016e007800900fe0174038847900d64ce4039860100b61b2c31b807504ca54ca03ac7891e21016e3658e9b1ca6016c70a400f80e20174007906300ea09940af95a3003a20ac41891a5228605347914075801201fc756400f801e099403a400f8012017423c806b00e201fc99c80730c02047c12386cb0c6e038caa388cd119606dc330800f1caa01f4704400f8eee1e0c31b86cb2a8e235443088cd010a232c00491e11d46014c0b18e0526d2056c217800f085a071406f893310fa30c203fc47922c258e4a8d40758012338c30092a500e701ac23c9768803b568c41688cd09ae122c246801c80cf133c0334071a8ba002202ed3930011007600480492b46057ca4440099b2a00247ef81a3117e01d4039805d001200744aa882d119a00dc03886d92aa61764083407380ea01c40398009003a017474e8e1700b217646978ea280eb22fc03a8009003a017436c807f2ace255203fc07500e60174004801d0db23a74b0884771d4652fc25e973b0c3a) (q (ReplayFast.packedGroup 6 0x4364870810920e5044e0128087011a1a540898f73218e121c2f685d500c65de481c90e51a3e0662089c025010e02340898149013a02342f085ed0baa17ac8198f47207a40d4a0f857703de46a20a4c113090e17b4bbc8e4e8227044c2f085d5218a06cc463806302923dbc0dac19104ca06820a4cd1f21c5044e4b185e1036639cc73b8b490856131c2ea85eb1cf23a042bb97c7274a23ba043c025010e024c0898149036a3dfa0f6c4cb032215dc64c93ba836b07dc7b18f5c835b09949884149829217b47a641498162004c234960b095205247c08f7b28d2057c2f585d510623e140ff8f7c829302c40098469007e131c031960b095217547c984351f35044e0498087004a044c0a485ed03cd044e0128087012605240d6911113fe20cc43c81b50bd627fc41891a502ae044c880967b2229044e83f8113214506d62f381b48373140cb6c41b584ca4454841828d2c9106b60438025012605243a485d500c6347c04e81af213106760d69098829302c4009846902924614059960b0952175482d90530aee0994a4141498162004c234960b095227fc41891a50292067488196d10baa442a0cec9ff106246940ab84692c1612a42f585d5033a443c08990fe833b27fc41891a52da244020a4c0631a3e05242ea9140829302c4009846902ae27fc41880631a3e4694b0584a90bd6175489891450227140c9c64087804a024c2f081130292021c7d184ad2a1a45cc7c984870bda17542f584e305ca3d6c7a691732a1a569c5a081b71f41021e04980250292044c2f08087227254340aa85ed0baa17ac8308503213e06748859119032206d4b68419d80c6256a043c093004a052408985e1033a393425684870bda17542f584e30d8e407c0f68429098e416ca0d8086833b0674281917304b254340aa84ad090e17542f584e30d8e06e40db8243228906e6851877d271a23dc49191d6833b1754880950d02aa12b484991312b222a4c85941499d56178408985ed1d3a175410a41138226258c2f68e568227258c71685e10baa3aac7448e9d02263a8a095c5ed1c95044e31e96da82130fd4294410583225b7a074c14901d1034e26580f5033a047a012c1b9040a00940698dfb0baa07e46de40d3840a06e406990eb1f7e4e4c09540d3804a08140dc80d31f9217b49c985e1007e0a34aa1882b22f645049dd81f281a74e4c7e380d30c1a132c7cd40d38bda4e4c23e80d30bc207cc106967b0bd64512069d3930bc218342659130804b08140dc8075004a038c0809393005a037a012c02500364e4c0848107020a044c4ff84cb03224eda012c04700d611fc048822f272601fc06980250a550816102820b1b2908567328ea3042306dc72b420baa6e390a102c1b900ea006c102847f2726082c06b80e3020206dc06f420b841604240838113041b581493f420b80fe016c0db8070840b02249c9801b0106003403f805b00e25634069828d04be132c0c896bd026506e60dc85ed037259346e7820b040a06e4b268d812c9a140c6d596d92955082e0dc964d0bc237aa0dcc1b900e90816102964d041354e46b1420598aa01d2034c8f500d21692101c76d06ba1292069c6c70dae034a100c4c70856223c31a930683ff4694be341fb9e8a428a0d8c1b120e504ae01690e2810300ec02c8081025620920fcc02d1be507de7a28f5a83e7414c830901f04ba59e4306863d1066132c491905b25222bc20f7c2651c9d07b6a9b904283d336a4265860d1b39079e83090431e8a407a0f1c0170956059c323817107661a220ebc1670c8e075c0eec27f004d076638084a483af23d4034940883ab132c6ee816b2209074e88696d922090746968909c8173132c0b3917b11da02e42db82870f664eca0e7d3a32209072e27c8594839311f495141c5830e2b9c5c041b7851a0644265857701724a2441c41b590ba5b7a0d8cf45218106be88481ad9e8a3a8a0d3d3a3005d068e1fa877d2dc5066673e95dd1d61065e0c78f5c832b08bc439419382be00320c7c4cd05365ca413280030002075a09cc15702710636715813283134cf44b040058d8e2bec002417b823a049203ec4cd00f9001615d8004829b127cba14027829a502a00cc027003105de635801682e331c400b416d829a20120b4d181002d059e371801682c71fec3d3415980260232074c3d301d1047608e80b301c9054604680b30111053e13680a4829b12ac00b414b85662e5a0a4c19100e1050e0c88e4080130024197413f801218aa09dc0091a1d04e600486c8826f00245004133801242c2098c0091d2d049e004904e824b00246ae411f8012394208ec0091bcd046600490fa82270024891410980124132083c0091f190416004908c8203002483840ff8012423a07ac0091d2103ce004911c81e3002474940e980124122073c0091bc503960048dc881c7002486940e1801242fa06fc009219d036e00490d681af002481840d180123daa066c0091f1103260048f8e818b00247c340af801235ea056c0091e9102a60048f54812f002486a409380123fda046c0091fb1022e0048f34811300247fc408580123fea041c0091fe501fe004908a80eb00246f240718012448202dc0092095014e00490fc8097002487b403980123de2019c0091ba900be00490f8805300247414023801243d200ec0091b49003e0048db6801b) (ReplayFast.packedGroup 6 0x3fac04e812b0a5620ac8bd88b90baa4e8c8e0820128be16bc0d7412b9b7a11b4b4e83ce824b426c84a8dbf02d64082040d07f203636d40bc9080802300ac24493dd17fa00bc044807500fe020413580108063004c01881038bda006a018c02b0026009400c80311fd5038e476917b1942038631a81ec806317540188063098e00fc025d00b0a120f4c99840318baa00fc01181e700c6131c04e84350339008e84991310062414a00cc013005600bc0448f4500fd004e01580130bda0542009c0b3005600640118013025e131c0a4802b025e40dc871802b04ca064403981a0802702c4009803f0852012c095863d04ca51bc092882b19424422025c06308da37ec6d581ad1be5008e00780190056084c046811d016210a401f80132a2203847db804b0046057c2bb810281c300fc031807100b610d404140198056006404e85e1026603a409b814501c6038413681a0828b03a4058803f002654440a7882b01b745ec0d340198056003c05885e30032178424493dd00262ff485480da8033178c0be851f0162051c2f0889f028a071c00c874f0ae611a40ac417780e63eda0bad02f20de4304b3d90ca829340e487290dd02d63742097d02f218643040bc8dc682571424a22882b22f6365c0dd846d22150496a5c882b22f604940dd8c04824b37a46d389191bad048628f858d00a2033c0588361060e05f40d480e901fa2e745cc80190e562e7c1a982fc823b02c426381cc805700ac0498ccd001d00ae7ef80b3005503de7219539012500ae07b91c301ee005c2558167005602c40d485eb2cb6395c00b84ab02ce191c0a18975094a053430e8ea3099629dc41d88bd14e23a2207bc0f71f6d044e02c8d2f203d03de721802b2012404408985e114ee20e426580f72001044e0078aa500e2003c8dd8a77107228e40448133202e020a07bc5772ea103be2149270805703bc07b8fb7002e003c8dd81670ba25be40158d93002e026400796f92a7217ac3238017095612942ba897b017103de0778d631f6e005c24396250bc2003c2f580b101ee108c4bd81a902862b9c0c38c248173064405c8fb281ef39040a1801702ce17840a380450bd612ac32381130aee02e447781dd0ee6501c0aa80f71c91044e00b85e11c7d03de097879501ee1292077c0ef022604740908dab0242365c09081251b2206dc6f94125aa72361a090d5392a1a45cc2f595a70162003c0d484ad238e54e47db897b2f3a2e6a08ec11301de0474090812b1cb239541088e52824339147518e3f036e38d208ec1131ac6084c007411381de044c08e80891f6e01c404181b700fd047603a800f0afe3edc0448071001e1d54099802f010618f4b6e411381de049407a80f10aee132c08f8131085204269d08191099620e447e93a32c8a067c01440ef8bc2003c01dd1bb0019003e7ef800f0226003c00b85ed01de3e6c0778109001e059c00b84ab2cb634f479984cb00760f4ca6481bb107622f441c88a90ca21a54a3a82170ea103be00780170bda3edc00780170242042409180ef02d200ec234847b0f62239c87f40ef82ce191c07741098212003c089c5d5002d042608981088237315c9838259115a1cc40b8410982120474090800f1f6e2a5ca22882b013a046c79c412181ce003a08ec109023a04246c0411d801e059c00b848728d638b2084c1090227003c2f680168213003c00b85d5001e005c25581670c8e04242f0811320a60274007815713fe20ac898811ba2f6005c255864703224eec05c82870aea05dc252924b137d044e281931f2896059430086071061042600780170212039c0b48469090e11ec6ec8da32c52375a084c00f01ce005c0b3864702d211a42439307115a4b4c8e18d5e81cf178400b400f9fbe404400780b38baa024a007c1091f3604240498025001e00ec02c84cb01ce3e4c21a811301663d32073cf9301ce0164089cd2f1eb5039e2f684292a7215dc26580e71c3d0426084900881df5cfc0774109804a003c02c84cb0212347c66c81130c1a424a089c0b320a504260498025001e042408995390bda016469786e9203d044e08985ed2126414c04385eb2279044e01d977908d2239c72641098126003c0128e9d0bda1ba472b40e79f7629da043c123032229dc99d81c2804b1784049400f810e373c0438dfb02121754089808703f2003a00ed67b1bf1003e0898087004a003c00e8d791b6a37640598da30bc206e46eb401d9b7a018c263803f016600746bf8d730bc206440909330803b02cc03184c7007e10a42f0801d1b52369c2bb81650205007668f8df2801f00cc05780e7001e018c68f811d0039044e08985d50211044e04380251bb6044c0438d808227042408980870292046c03184c7251637cc2bb8dea823736ec6dc811b0bda367208dc503023505260a481130212021c6de81991b5605d457a4199a59a37cc41e81912b1a217cb7d8dc28293021c6b141138212021c104410980ea021e04390eb004a021c089810919a60232084c109011a17840a4906f218259ec2f590ca829317840a490770bb606c4b3d81fa8293018c7a28f511a3e41d2084c08d0bc2121c0d98e7b095a54348b985d509c617acad382e50d8e042483790cb16824302084d17304b206cca8695a702aa131c2158109029241d45a090e8829318f40db85771942428c47797668213)))) (q (q (ReplayFast.packedGroup 6 0x29da005c00b002717b4049400d8e8a006a005c0b3001a0274007800b2dca004c7db800f0016003400b96e5003a00a479c944b005620c427c885f0b2a008c6c9402b807a521406c8fc480530074007800b280a44c200ec00d002e003c00585eb0902132c00e81792db213e42ca8b53006a10d49f18063105620c4b02885f293204146ef401d801e002c0068017280a17acb728f3713fe20c442f8fc3020a401a00bcfb70016003c24095dd001a5b9400e80171b264f94418885f1e72008ebce9186803b17847ff800f0bc2577426581912536364200bc00f0dd65b6400b84f910562d4c01a93e2801b3edc007800b0bd65b94240800d02aa0074011973d009e546c8b0802913ee13e430082590056056c0b08f391e5a3d04797892102823cf2015cd911ffe3cdc80380871f85008eb728012803b5de4009c5e123d50036007800b0bd65b9424084a7001a163400980232a3600a427c8511003a364c7e2900f24f20614015900b160a068a00ec00f00165b942c680290bd60072015c0990c8e059c14181d9004d0076240801c8047002c00796e5001a163405881a9028625a2009c00f2bba5de47208d510dd23872006c00f001617acb728023001a5cf40148fff1b22004c8034029894e1fcca86400d801a178474d400dadca00a42f0800c805347e471f4023801e5b9424095dd2ef217840068e9a803b546c27c8191256e4dec47788f900b2018cb0288611bbe5b7ca4c4017a2f623b4070810c802729dc41e885f0322132c082818902463d5a006c191099638a46af81230311002e02d8071001a002c04e800f0322005c00e8013026e020c90e8120803b05e403a40138996004a00bc00b001a027400791f902de005c0c98082802f003c8fc80790322033c21c80832db200a406d882b10b623bc14b81bf0382501c000832d0f06008a005c05b00e200340058017003a02bc01b8a77107220b409d80a0803b0644265815700274a6c03a400b9f6e003400791f90272004c03880170052002c08381150231002e00e800a8053003c24296270335002eb6c85770322132c01c803d2896347c28284fd256620ac00580610eee23b465096450c72037200ec191013a005c03181a11a3e04fa009c00f23f2020a006c00f00260074291800d09664a4c9b98fb7001e1bfc04180710266005c044901711de45ec53b89490065008e0969578803b004c00e805b00e2020c374808a803b007403a800f00ce066c2988013002e03c4098811f01ea55e400580d2803b01d4009800f003a4a4c27c8fb7010601c401197c90115008e031802e803b00a4215811d01e2004c07a8577002e04c4084811e802700ec007801308ee57f40064013801e47e408e800d2bfa11a4074807512c220ec1c9808b04463eda008c84101dd003e05980130bda005c0448071001e004400985e501060164697807e802300ac00b81510025003e00b8013002200ac04e800f003a006c03a401da47205ea009c013003a1754046401d8026438c01580310022004c00e802308f6542c81b40318056004c00e80230bc240cc86c802d8322132c039929a8047035c06f810b14ee5a7441c401d8056008c0098011001e033c0728da11b9a11ec0c885e11b96057cb6c95d92c0a216c47781c1037e501c19687230259004e01180110056024c23d85d5002600742f08169228200b4265812504ba0a34478402d9b7e37b46d68df513aa59e200ec02b0126175405c40138126004401580e30bc2007400990530226416a009c05908f617ac2f0802d28d220ac8bd8031002500b602c8265262244c200ec093004600ac07185eb0bc207a4008847b005600b4a34882b2c0a00746dd402d805636e40168de881c7024c01580b9804600447db85e108f602e4800950b201102e62f086eb0852173ca22882b1b22038c6f94023802215fc0074013a03e581484c40118026431401580130022059c87580231e8a1bac83b4023811a004e7f580930bda0044049802b0baa17840b386eb0dce018c263803f0096004ca928023105645ec9d1817f006359ec99a9144802300447ef401f822205c200cd03721b64f946e740118022005c2f68011002e175405c80110056006400b800f01ce05a42f584690ada157c08d801f0062442208dc0170956191c0eb81710d12078c144401f9b4640fc820801f204d00c621480310322132c6eb90ad02ba4a6a05cc011005602e423481688173191c08d40198022005c24385d52c4a17842f685eb00560064095906f218240bc86590c302be0fd42bb80b88257005c2f68fb70056005c2f085d5025e2474095412f8256018c00b85ed0bd600ac86c903321c2064499a883d10be05dcb6f412b802e121cb128fbe8033005c24385d52c4a17842f68429003204ac7f3967910563edc00b85d501c63fa2095c0170bda178424396250baa3d8c00cc4290032406c840907f0063038c6bb4019807e004e03184c7203e424c21a90988023004486280130056004400c80311ba200dc178403180563d14009c013002241da00cc01302060044009802b003217840189039218e437448e9078806300ac00980190bc2004401885eb02e900c60188011003200ac2f0826b005640dc86d815f034206442ea90e28063004c00c80110baa00ac80c85e120e6057c0da90748023004c0158031002204ac3a491108257) (q (ReplayFast.packedGroup 6 0x45540014011a97220ac8bd8439001e24649dd828d210900160028003007e10e4007911305e24282002c57f000610e40078007000a513c21c800f005d00160cb8f5e8007001c0018005002217b401696e5282a1654288801b1eb200a407683fd032d00b683b801b826a0012008c08d0006001c0088843019900468fc801b000a001c9c98843015a02a409c8039127e20e441680a304d6171c08340058016001c0028035012d001600580070062002c00185d521cd000e2d680070016000c00d8011005a035c056825d024e4ab49128485028e12c402b8095000a0652016c0110006002c003802d01920344bde91f91072031441696d92b4613e413592cf020d00b600188430119004600180070152210c0804003800e17b400885ed000600f42f696e5026a00ca001c5ad04ba0024001800b000e00b47c996d92b4613e44158595009e3dd2016c003000e47e47b8400380165b947f182952f7a20e4416886d0c8609741299527000614540524011802200a67a196e52031004600880071ea216548fc84f92db23d5a008d6e51f7d0026014818f202200246428011005900f60038f4c802300246ca8029099a00442f6803d1c5642d201ec09d07a64a6c2f08ae6802300f40048d950052012c7e280590bca00447e140599f6e05e42f08fc2809700246ca80370052001c377804b1e72029c2f68fff27ae0a5a025c0090bda36547db817900121784800402d807a00246ca80370052001c7ee8fbf1e621bbc02585ed014e00b47db404b899a3b5c7e6403d826a00a2004c007011601c46ca8029013a00f4025852311b601640bc95b71f6e57fc0044059831e03ca025c0830022023201ec0290a3e063c04488db007a0634046403d896a05f43ae87a5198100ee2bb9462802313343218011244100a600580292276002c2f080848053002c04280290076002c02c84cb006e10d42f69062806b0214018d6e51e7d00be0038fa4801b4f8c027882a800f00bc005805d0bc21754030804b001600c4017805d000e11ec2ea85e1006a003401e8dcb0c763732030c02f00ba001c23d85d50bc200d4005800d007a37bc31d8df6806b021c00580350016450c00580591a3e003202ec05d000e00bc2ab93aa80bb001c01780470391012e01a802f000e11ec0068df3041a37aa01ac061001900c6017800708ea1534003802f08f600c2006c04b001a00d4831404b805e00340258c85206d012e21c805d005d00ae0059044800f002c00680070056418a019c00f207500ae0158007001a02c48218033206e2b2c0254033805e00340038033280a414a019c0330057001c015800d1b4600bc00680670bc2369a033c00d001636bc11d944a805700ac033404ba03e410c025903680cf00bca0a800700bb00342ea85e1206e416c546905280970974055402b805e00ac300800700ba321401785d523f217ac005800d00ce0594a258831234a012c834905f2f8e419a025d44b1066248c03184c7001a00f4025931720c9019e0069057031e415202ec00b000e0034831802f005610ac003800d0baa178402e9033206a512c9b4882a80bb00bc2f08601000e003498f9052806b063c830402b8c02001c017800d005640bc98f85e1207d00ae0068007005e00ac2ea90408057003400391f9207e512c415800b00fa4112003c02f00565014003403180aa2d4a003c02f0baa008c266802b005e055c01e803100ba4f8c415882f22f6211402796430902015c0038059006a3762027c8ed22f61334027405d806243fc0c8802f0056120401184cd02ae00f44ff8d1f253620bc02b80071bae211401ac59500924aa40474031807a00c49f1882b22f64e24011403180460454018818f226500c60158c85005d00ae01a8031007a00ac031803500ba021c0408d1f21b100ae01a802f00561784860406185360182015c035005600bc01e93e3105645ec00790c9099a0a6c91080b7037a371a015c0350162002c033802b00ce01cc02e803502ae01dc968907280ef00f40404067805e175403b807300ba00f4040806300ce347c848408184764f8a03bc07300ba003401e808700ee4f8c04c882b010245ec93b97bd1bb101de02e800b005e00f4058907f190a01da04cc02f0b2a13e403980872db204d484040878baa00ba039c00b00ba00d401780732192175488681d303960752039c073001600f42638063086a055c01785d503a101ce005805d02ae425c968910480cf0a540ed4035806a01762f0802e806b019c4ff882b22f64e240398067099a00d44ff882b22f600bc04392e908d2175484092210536376402e80b6810f175487f407380ce27fc415917b05364eea033c9ff10624694415917b0872003c03381912da2073a033c439001e00bc2ea9142806b0a34a2789ff105645ec8c18439001e444a017c00b010a00bc006805a805f00bc4ff882b22f600d414d93bb00ea4e4c038402f93fe20ac8bd9389005d0186266936b129d00d6006803500b5013e2bb8191021a1a8c9dd4035a6d6002c9108084801b17b40058085053600342f6800b0109003600684cd129e20e4416803d006900ee0059142806b32cc04f4033a7ae512a018c00b21d900ae061906e8047002c809400d8bda01d40068023011900a60058dfc804717b403a81030162091c51e9280803b1b34ada88772e61005e265819119be) (ReplayFast.packedGroup 6 0xfe0178bcb0026024c3e8805900420d041a18061178e1f642708bc4805f1f440178027804e0032017c093005e137c5e2402f804a024c255802f17761f943f18bc7007e2f22017c01301261f4401780590682136c030cb6517462ef403d8060804f009c003407986c201641a183a307562dbc5b385f116e1013e035804b286a2b4c19c804e80b3021402c4021810a008203bc5eb2029007e00f807e80eb00dc027406d812617b425680090061015e036808904be015a036cc7f04b2472a018c04b00da015402380310085017e18b831500bd01b60258040806300c4619803280cf01e40a9404f80f2013a019c0331b2900c60188d9480c302546ca4055890e3652026c1471b2901160228d94808f011c6ca404b8096365201dc1b30075001e0038096803319c400c403f8fd24c12019c04b011d00c60258090805f0f74010c33f00b1002e01080c70115001e003800a804f16ec2e1807700910076a6b95d30091003e0b3802680130074018808d23962bd42f5807300de01e48e19591001e46ec0178099001207c403684508013003c8dd85d5006213848e58af50bd601cc8e1804d2b2200bc04c8075000600fc019856f001100ce03c8032807f01cc03c80eb006700fca0d890f180100c68e58af50bd601cc8e19591001e46ec017946b0baa15ac00682df202900768e19591001e46ec0328fb72022404c800801d1fa500be2f587ac801f178400740198bf23522007c7f315e9002600684508007129c018802f1b2a003c0d98003237249e40fa84810bd6546c2b180732b2200fa001ce432dca501404e800f036647ac00485d5000500260188617001e01847c98fa32cf60022001c4a700aa120422484f90062185c007802f1b2a048c800800f005e365404e81b30006019c8a081a30bd600ca004c5eb1f4d000600c80090001002e00580008047006448980008037006c00040078046001a04cc0230405025e01180d4811b0794000408b8b8a0002043c023102d021668680008107008c3fe40818046201a03fc16d000101f6bea800080ef008c35c407585b20002039c0192b4d01c601187fa80df02fc000406d803227b2035c06f000101a6036800080cf006484c406580323f1a031c0230949018600c8f5a80bf0064158405d855a000202dc0190845016600c842480af006403f405380320a12027c0190499012e0328000809303040004043817a0002020d1b3000100fe00c897b007b2da45f4807b1751003e2f68481094e003c93c95912bfa5b940c2400f801e395a017c483005d003e00c85ed203e32142f6825d001e1b1c2f585d50bc25b9404e80310c0247ac829906520c219a482d40058046001201dc019084623940e24039800200649288ad3122500de000806f041d00d600c831706361092006c02300021cec00680c080673abc8a29065000644f2018c481166d00be000804900ca16542b1808e8033004c0498023000203dc04e88911b2a00c40598019094e003c24085eb280a5b94b0580d50dde08ac8f5818317162e4c01786a516f60b74016810f0ac633ec2e2402fa29600044488d9501ee02748f58037013e20ac89d863d222658248a140198bc200cc05980310bd603dc04e89b9003220c48d2802f21c643ac87797c721b500be07b8035228200bc884403581ee00d40179010806b444488097c7222900ce00080b3006203dc4488d95022e17848048033222644048628a0d208500ce00081172026589480484691f6e000426188911b2a017c2158019105620bc45c8393116254a4b4b92690c3e3f7c07b952d0c8208b439380412e55006600080f7013a26e44489445003100c600081290939000e01b8002805f000444889f51b2900b65c180b516ed00ae2b58520802f12b452a8017027900a600b8fb68047026c000401b813601a40a686272cda127200bc5dd0125004639687a680171f240d2800a801f129cbd3400d87ce1692005c3e701810026489806d03562272002c73702c5000eb65969880033b3c01290010002024ca9c80930baa402400280090046064414a85ad001606cc05880028013024c000800922e60964002819100461334321829b0bd6428c01d88fd120221b442080ba801336f400285770046024c00b87b50bd6428a003c5890ece1292002c0131f6d000e0d4814a8003390c00180010baa0022001c00100121734041800100ea008c002800300b5001600085d90011000e9eb93e48003024c2f080230002000c00382131f25000600285d5000e00047cd8001001a438c24387a900ae1334a34882b22f6590a006c5ed20b5000600d85eb0bda001c0078029001a000400840299e9a15fc821401b800617ac2f6800700c6003c00882131e9900462668191266a56ac01d400fa1de419401f800c800b17b400396e51e9a5b942ea859509f2001c7cd96d91f25000e002806b08fe1ea40014005800a000e0018439001e001c7d2944f1eb5001600d810300060014a27825d0872003c7b1802b002217548864005800a000c21c800f1f9641ac7158002803700140018439001e04cc00d8e2b01fd006e01f8439001e513c1788052800b051c08180050006027413f8307148a006c27c826f03be03e4300929502aa540200dc01b08d22384b19825d0acd006e99c9295286a4f040aa8042800b006c1328fc9000a513c001401b800a))) (q (ReplayFast.packedGroup 5 0x1d3c049807d0956009c00080352dee0b7c088866b00c5000600282590126015c000806b00de00dc00381e1000600e2003c7d100020c5c8fd8013006a024c01b831f000a015c2558027000e09648e5804700a20194033852109c200ec72b4003895601c42cb955b04ae021a000c0250126001402b84ab00e21f4412c800b1586000c00c8735004e004caad800901060004042802a801705c40278022801312ac0b8816700fe007c323801a800f001412e8064800b004c01780930fa200142558027000e002433e802a80130024003c7d1000a00bc13f805a800b001c0028011005e1f440058073010a00d49a1855f01f1002e012800701260014008802f0fa200243d683b300a2124c2ea800a801300142b5800c800f001401787d1240600240038021001b024c3e88173098a137401340078fa200bc00380098746016a003c093001212ac3e89203005e00341d78173098a059c003400d804a024c25587d1030e2b9c014800d0e2d002604984ab0022002400b400580da00142b7801c80430094ae7401d800a1f44059856124060044005805101f500160498011005e1f4400280210166002c006801d095601bc024934300a60c1c9e08073008900862ea8060800b00940498011005e1f44010802d0a42175417282b50cfa137c005800500a203f2016c3ab00b500860498011002e00bc3e880cb098a021402d803500424d0c01e8400802f0154019401181660044017801301261f4400b8043001a00c4016804589be05ca016c06d00e60164010834109b600b2021c025002e0044017806d00261f442628073030100f603d807916e5005e012801100da004c3e8803d0112005c0c1804c802f0094044805d0fa2004c01e80b3002200bc00b806d003a01bc0248321030601a40228041008607f40f5808081130094036801323d50176012801300da47ac012833d0fa2004c01e80b30022005c0368183008b1f441dc89f3009900f61a180588023024c2ea8017005e0ecc1d5806d00261f440308011007a01141c7403d89be024a016c0450059004601280710fa200bc009801707560184015867d00220ecc38b802500da47aa015c02b0125005e0128013005e024c3e8805b002e2cb43d685d509560184015c02b09c5005e01280930fa200f402e84ad002e003202ec03d0fa200bc04980b3001a12ac029403d804a1f44009805b00da1a6c0c5804c80770fd401e4029804a1f44032803b005101261f4805d00910186ae28667009101365c98b810fae2e42022c02523d500ce0268045006500fe1a38075006100be049802f179600fc5dd87dd0fae1f6c5e28bc9178e1fe42b784e100c1) (q (ReplayFast.packedGroup 2 0x15c0078039006e002a003c003000a096404987d1007e480c1034003800a015c30a80030fa2024c00280570956009c0008259001e00dc5208023009601d419f84c48007024c000800504b2015c00784ab0fa2000c0118ad72406001c19b801300b1001e3e8802700021312001c00500ae004c30a87d1062e) (ReplayFast.packedGroup 1 0x24c03b8013000e000c00a80410002001412c80930fa2015c255800f004e017c02c84c48007000c000800504b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41111 : (runProg 6 (evenMask 217) (s41111,get4 s41111 0) p41111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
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
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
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
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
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
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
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
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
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
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h38 h52 h72 h77 h82 h85 h103 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6277 u13 13) u52 52) u77 77) u116 116)
  have u89 := (R (R (R (R Z6278 u13 13) u52 52) u77 77) u116 116)
  have u59 := (R (R (R (R Z6279 u13 13) u52 52) u77 77) u116 116)
  have u123 := (R (R (R (R Z6280 u13 13) u52 52) u77 77) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s41111 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3305,(R (R (R (R Z7384 u13 13) u52 52) u77 77) u116 116),(R u1 Z3 1)⟩,⟨(R u82 Z928 82),Z4154,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨Z1636,(R (R Z4866 u8 8) u72 72),Z1636,Z1636⟩,⟨Z2541,Z6881,Z2541,Z2541⟩⟩,⟨⟨(R Z164 u8 8),Z3566,Z7655,(R Z164 u8 8)⟩,⟨(R u82 Z1140 82),Z4386,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u108 Z1855 108),Z5161,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2796,Z7000,Z2796,Z2796⟩⟩,⟨⟨Z512,Z3757,(R (R Z7783 u52 52) u116 116),Z512⟩,⟨Z1345,Z4580,Z1345,Z1345⟩,⟨Z2134,Z5606,Z2134,Z2134⟩,⟨(R u57 Z2917 57),Z7139,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z718 u77 77),(R (R Z3994 u8 8) u72 72),(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1516,(R (R Z4757 u8 8) u72 72),Z1516,Z1516⟩,⟨(R u101 Z2304 101),(R (R Z6760 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3174,Z7262,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3341,Z7431,(R u65 Z25 65)⟩,⟨(R u91 Z971 91),Z4214,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1655,Z4917,Z1655,Z1655⟩,⟨(R (R Z2616 u52 52) u59 59),Z6905,(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3613,(R (R Z7683 u52 52) u116 116),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1180,Z4434,Z1180,Z1180⟩,⟨(R u101 Z1902 101),Z5191,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2815,Z7026,Z2815,Z2815⟩⟩,⟨⟨Z570,Z3814,(R (R Z7808 u52 52) u116 116),Z570⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4620,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2157 108),Z5747,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2951 57),(R (R Z7167 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z760,(R (R Z4028 u8 8) u72 72),Z760,Z760⟩,⟨Z1536,(R (R Z4780 u8 8) u72 72),Z1536,Z1536⟩,⟨(R u112 Z2358 112),Z6783,(R u112 Z2358 112),(R u112 Z2358 112)⟩,⟨Z3202,Z7286,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3390,Z7456,(R u1 Z44 1)⟩,⟨(R u82 Z1018 82),Z4262,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1735 u38 38),Z5089,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 Z2714 37),(R (R Z6927 u13 13) u77 77),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3661,Z7735,(R (R Z350 u72 72) u103 103)⟩,⟨Z1205,Z4478,Z1205,Z1205⟩,⟨(R u37 Z1962 37),Z5359,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2856 u103 103),(R (R Z7049 u52 52) u116 116),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z603,Z3858,(R (R Z7843 u52 52) u116 116),Z603⟩,⟨(R u91 Z1426 91),Z4690,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2203 108),Z5866,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2998,(R (R Z7187 u13 13) u77 77),Z2998,Z2998⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z4064,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨Z1553,(R (R Z4805 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u112 Z2415 112),Z6829,(R u112 Z2415 112),(R u112 Z2415 112)⟩,⟨Z3251,(R (R Z7335 u13 13) u77 77),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3475,(R (R Z7483 u52 52) u116 116),(R u1 Z99 1)⟩,⟨(R u21 Z1103 21),Z4312,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z1813 u103 103),Z5115,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2774 u38 38),Z6974,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z481,Z3716,Z7758,Z481⟩,⟨Z1238,Z4534,Z1238,Z1238⟩,⟨(R u112 Z2054 112),Z5452,(R u112 Z2054 112),(R u112 Z2054 112)⟩,⟨Z2887,Z7109,Z2887,Z2887⟩⟩,⟨⟨Z687,Z3881,Z687,Z687⟩,⟨Z1500,Z4732,Z1500,Z1500⟩,⟨(R u112 (R u108 Z2261 108) 112),Z6726,(R u112 (R u108 Z2261 108) 112),(R u112 (R u108 Z2261 108) 112)⟩,⟨(R u121 Z3136 121),Z7237,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4110,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u91 Z1591 91),(R (R Z4839 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u112 (R u108 Z2472 108) 112),Z6857,(R u112 (R u108 Z2472 108) 112),(R u112 (R u108 Z2472 108) 112)⟩,⟨Z3277,(R (R Z7359 u13 13) u77 77),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u112 Z3309 112),(R (R (R (R Z7388 u13 13) u52 52) u77 77) u116 116),(R u1 Z10 1)⟩,⟨(R u82 Z932 82),Z4166,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1643,(R (R Z4873 u8 8) u72 72),Z1643,Z1643⟩,⟨(R (R Z2564 u18 18) u52 52),Z6886,(R (R Z2564 u18 18) u52 52),(R (R Z2564 u18 18) u52 52)⟩⟩,⟨⟨Z176,Z3572,Z7662,Z176⟩,⟨(R u21 Z1149 21),Z4402,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z1867 u116 116),Z5170,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2800,(R (R Z7005 u52 52) u116 116),Z2800,Z2800⟩⟩,⟨⟨(R u27 Z531 27),Z3778,(R (R Z7787 u52 52) u116 116),(R u27 Z531 27)⟩,⟨(R u82 Z1351 82),Z4590,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2138 u44 44),Z5676,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2931 121),Z7143,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z722 u77 77),(R (R Z4000 u8 8) u72 72),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1520,(R (R Z4762 u8 8) u72 72),Z1520,Z1520⟩,⟨(R u101 Z2316 101),(R (R Z6768 u13 13) u77 77),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3181,Z7267,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3359,Z7438,(R u65 Z29 65)⟩,⟨(R u91 Z980 91),Z4222,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5071,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2639,Z6911,Z2639,Z2639⟩⟩,⟨⟨(R Z295 u72 72),Z3619,Z7694,(R Z295 u72 72)⟩,⟨Z1184,Z4448,Z1184,Z1184⟩,⟨(R u101 Z1933 101),Z5281,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2829,Z7030,Z2829,Z2829⟩⟩,⟨⟨(R Z587 u44 44),Z3823,(R (R Z7813 u52 52) u116 116),(R Z587 u44 44)⟩,⟨(R u27 Z1398 27),Z4636,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2161,Z5751,Z2161,Z2161⟩,⟨(R u57 Z2955 57),Z7172,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z772 u77 77),(R (R Z4035 u8 8) u72 72),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1540,(R (R Z4788 u8 8) u72 72),Z1540,Z1540⟩,⟨Z2374,Z6788,Z2374,Z2374⟩,⟨Z3206,Z7290,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3420,Z7463,(R u65 Z65 65)⟩,⟨(R u82 Z1029 82),Z4276,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1760,Z5096,Z1760,Z1760⟩,⟨(R u101 Z2732 101),(R (R Z6931 u13 13) u77 77),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u65 Z441 65),Z3670,Z7739,(R u65 Z441 65)⟩,⟨Z1212,Z4500,Z1212,Z1212⟩,⟨(R u37 Z1972 37),Z5386,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2861,(R (R Z7059 u13 13) u77 77),Z2861,Z2861⟩⟩,⟨⟨(R u108 Z607 108),Z3862,Z7848,(R u108 Z607 108)⟩,⟨(R u91 Z1430 91),Z4698,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2214,Z5871,Z2214,Z2214⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),Z7194,(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R u112 Z807 112),Z4072,(R u112 Z807 112),(R u112 Z807 112)⟩,⟨(R u27 Z1560 27),(R (R Z4811 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2427,Z6840,Z2427,Z2427⟩,⟨(R Z3259 u123 123),(R (R Z7340 u13 13) u77 77),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3515,Z7488,(R u65 Z117 65)⟩,⟨Z1110,Z4334,Z1110,Z1110⟩,⟨Z1818,Z5127,Z1818,Z1818⟩,⟨(R Z2779 u38 38),Z6980,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z495,Z3722,Z7762,Z495⟩,⟨(R Z1248 u72 72),Z4548,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u57 Z2070 57),Z5478,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2894,Z7115,Z2894,Z2894⟩⟩,⟨⟨Z691,Z3886,Z691,Z691⟩,⟨Z1504,(R (R Z4740 u8 8) u72 72),Z1504,Z1504⟩,⟨(R u108 Z2265 108),(R (R Z6732 u13 13) u77 77),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3143 121),Z7248,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u82 Z913 82),Z4118,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u91 Z1598 91),(R (R Z4849 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u112 Z2476 112),Z6869,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3291,(R (R Z7365 u13 13) u77 77),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3319,(R (R (R (R Z7392 u13 13) u52 52) u77 77) u116 116),(R u1 Z17 1)⟩,⟨Z936,Z4180,Z936,Z936⟩,⟨Z1647,(R (R Z4892 u8 8) u72 72),Z1647,Z1647⟩,⟨(R u82 Z2574 82),Z6892,(R u82 Z2574 82),(R u82 Z2574 82)⟩⟩,⟨⟨(R Z190 u72 72),Z3578,Z7673,(R Z190 u72 72)⟩,⟨Z1154,Z4408,Z1154,Z1154⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5182,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2804,Z7010,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z548 91),Z3786,(R (R Z7791 u52 52) u116 116),(R u91 Z548 91)⟩,⟨(R u27 Z1365 27),Z4602,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2145 108),Z5699,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2940 121),Z7158,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z733,(R (R Z4008 u8 8) u72 72),Z733,Z733⟩,⟨Z1527,(R (R Z4766 u8 8) u72 72),Z1527,Z1527⟩,⟨Z2336,(R (R Z6773 u13 13) u77 77),Z2336,Z2336⟩,⟨Z3187,Z7271,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3376,Z7445,(R u65 Z33 65)⟩,⟨Z995,Z4238,Z995,Z995⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5078,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2645 u116 116) u123 123),Z6916,(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨Z300,Z3635,(R (R Z7708 u52 52) u116 116),Z300⟩,⟨(R Z1196 u85 85),Z4458,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1937 101),Z5307,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2837,Z7034,Z2837,Z2837⟩⟩,⟨⟨(R Z591 u44 44),Z3830,(R (R Z7833 u52 52) u116 116),(R Z591 u44 44)⟩,⟨(R u27 Z1402 27),Z4646,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2170,Z5808,Z2170,Z2170⟩,⟨(R u121 Z2975 121),(R (R Z7178 u13 13) u77 77),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4042 u8 8) u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1545,(R (R Z4797 u8 8) u72 72),Z1545,Z1545⟩,⟨Z2401,Z6792,Z2401,Z2401⟩,⟨Z3210,(R (R Z7298 u13 13) u77 77),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3439,Z7474,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u21 Z1044 21),Z4290,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1765,Z5100,Z1765,Z1765⟩,⟨Z2753,Z6938,Z2753,Z2753⟩⟩,⟨⟨Z463,Z3692,(R (R Z7744 u52 52) u116 116),Z463⟩,⟨(R Z1224 u8 8),Z4512,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2032 u38 38) u48 48),Z5415,(R (R Z2032 u38 38) u48 48),(R (R Z2032 u38 38) u48 48)⟩,⟨Z2868,(R (R Z7065 u13 13) u77 77),Z2868,Z2868⟩⟩,⟨⟨(R u108 Z611 108),Z3868,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u21 Z1456 21),Z4716,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u108 Z2253 108),(R (R Z6715 u13 13) u77 77),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3105,Z7228,Z3105,Z3105⟩⟩,⟨⟨Z815,Z4086,Z815,Z815⟩,⟨(R u27 Z1570 27),(R (R Z4822 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u112 Z2464 112),Z6845,(R u112 Z2464 112),(R u112 Z2464 112)⟩,⟨Z3264,(R (R Z7347 u13 13) u77 77),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,Z7644,(R u65 Z127 65)⟩,⟨(R u82 Z1132 82),Z4354,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1831,Z5135,Z1831,Z1831⟩,⟨Z2784,(R (R Z6988 u52 52) u116 116),Z2784,Z2784⟩⟩,⟨⟨Z501,Z3743,Z7766,Z501⟩,⟨(R Z1252 u72 72),Z4558,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u121 Z2102 121),Z5528,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2905,(R (R Z7124 u52 52) u116 116),Z2905,Z2905⟩⟩,⟨⟨Z710,(R (R Z3978 u8 8) u72 72),Z710,Z710⟩,⟨Z1508,(R (R Z4749 u8 8) u72 72),Z1508,Z1508⟩,⟨(R u108 Z2269 108),(R (R Z6748 u13 13) u77 77),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3155,(R (R Z7253 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R u82 Z920 82),Z4126,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1621,(R (R Z4854 u8 8) u72 72),Z1621,Z1621⟩,⟨(R u112 Z2481 112),Z6873,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3297,(R (R Z7369 u13 13) u77 77),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3333,Z7424,(R u65 Z21 65)⟩,⟨(R u27 Z954 27),Z4198,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1651,(R (R Z4900 u8 8) u72 72),Z1651,Z1651⟩,⟨(R u82 Z2587 82),Z6898,(R u82 Z2587 82),(R u82 Z2587 82)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3593,(R (R Z7678 u52 52) u116 116),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1162 21),Z4420,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1893 101),Z5187,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2808,Z7015,Z2808,Z2808⟩⟩,⟨⟨(R u91 Z557 91),Z3792,Z7795,(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),Z4610,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2152,Z5704,Z2152,Z2152⟩,⟨(R u57 Z2947 57),Z7162,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z755,(R (R Z4016 u8 8) u72 72),Z755,Z755⟩,⟨Z1532,(R (R Z4771 u8 8) u72 72),Z1532,Z1532⟩,⟨(R (R Z2351 u38 38) u48 48),(R (R Z6777 u13 13) u77 77),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨Z3195,Z7282,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3384,Z7450,(R u1 Z37 1)⟩,⟨(R (R Z1012 u18 18) u52 52),Z4250,(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨Z1712,Z5085,Z1712,Z1712⟩,⟨(R u37 Z2706 37),(R (R Z6922 u13 13) u77 77),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3642,(R (R Z7727 u52 52) u116 116),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1200 u85 85),Z4466,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1941 101),Z5318,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2847,Z7042,Z2847,Z2847⟩⟩,⟨⟨Z596,Z3839,(R (R Z7837 u52 52) u116 116),Z596⟩,⟨(R u91 Z1422 91),Z4680,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2195 u44 44) u59 59),Z5814,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u121 Z2979 121),(R (R Z7183 u13 13) u77 77),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z783,Z4050,Z783,Z783⟩,⟨Z1549,(R (R Z4801 u8 8) u72 72),Z1549,Z1549⟩,⟨(R Z2407 u48 48),Z6823,(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨(R Z3234 u59 59),(R (R Z7304 u13 13) u77 77),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,Z7478,(R u1 Z89 1)⟩,⟨Z1095,Z4300,Z1095,Z1095⟩,⟨Z1799,Z5109,Z1799,Z1799⟩,⟨Z2764,Z6943,Z2764,Z2764⟩⟩,⟨⟨Z474,Z3708,Z7754,Z474⟩,⟨Z1231,Z4520,Z1231,Z1231⟩,⟨(R (R (R Z2037 u8 8) u38 38) u48 48),Z5432,(R (R (R Z2037 u8 8) u38 38) u48 48),(R (R (R Z2037 u8 8) u38 38) u48 48)⟩,⟨Z2875,Z7076,Z2875,Z2875⟩⟩,⟨⟨Z683,Z3876,Z683,Z683⟩,⟨(R (R Z1495 u85 85) u89 89),Z4724,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u108 Z2257 108),Z6721,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3117 57),Z7233,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z824 u72 72),Z4100,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1584 91),(R (R Z4828 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u112 (R u108 Z2468 108) 112),Z6851,(R u112 (R u108 Z2468 108) 112),(R u112 (R u108 Z2468 108) 112)⟩,⟨Z3269,(R (R Z7354 u13 13) u77 77),Z3269,Z3269⟩⟩⟩,⟨⟨⟨Z141,Z3550,Z7649,Z141⟩,⟨Z1136,Z4372,Z1136,Z1136⟩,⟨Z1848,Z5153,Z1848,Z1848⟩,⟨Z2792,Z6996,Z2792,Z2792⟩⟩,⟨⟨Z508,Z3749,(R (R Z7772 u52 52) u116 116),Z508⟩,⟨(R Z1330 u25 25),Z4572,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2117,Z5586,Z2117,Z2117⟩,⟨(R Z2910 u116 116),(R (R Z7133 u52 52) u116 116),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z714,(R (R Z3986 u8 8) u72 72),Z714,Z714⟩,⟨Z1512,(R (R Z4753 u8 8) u72 72),Z1512,Z1512⟩,⟨(R u37 Z2281 37),Z6755,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3167,Z7257,Z3167,Z3167⟩⟩,⟨⟨(R u82 Z924 82),Z4140,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1628,(R (R Z4858 u8 8) u72 72),Z1628,Z1628⟩,⟨(R u121 Z2519 121),Z6877,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3301,(R (R Z7374 u13 13) u77 77),Z3301,Z3301⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u112 Z3306 112),(R (R Z7385 u13 13) u77 77),(R u1 Z6 1)⟩,⟨(R u82 Z929 82),Z4156,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1640,(R (R Z4867 u8 8) u72 72),Z1640,Z1640⟩,⟨Z2547,Z6883,Z2547,Z2547⟩⟩,⟨⟨(R Z166 u8 8),Z3568,(R (R Z7656 u52 52) u116 116),(R Z166 u8 8)⟩,⟨Z1141,Z4388,Z1141,Z1141⟩,⟨Z1857,Z5162,Z1857,Z1857⟩,⟨Z2797,Z7001,Z2797,Z2797⟩⟩,⟨⟨(R u27 Z515 27),Z3763,Z7784,(R u27 Z515 27)⟩,⟨(R u82 Z1347 82),Z4584,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2135,Z5659,Z2135,Z2135⟩,⟨(R u57 Z2923 57),Z7140,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z719 u77 77),(R (R Z3995 u8 8) u72 72),(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1517,(R (R Z4758 u8 8) u72 72),Z1517,Z1517⟩,⟨(R u101 Z2307 101),Z6763,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3175,Z7263,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3351,Z7432,(R u65 Z26 65)⟩,⟨(R u91 Z973 91),Z4216,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1656,Z5053,Z1656,Z1656⟩,⟨(R (R Z2618 u52 52) u59 59),Z6906,(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3614,(R (R Z7684 u52 52) u116 116),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1181,Z4436,Z1181,Z1181⟩,⟨(R u101 Z1903 101),Z5192,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2821,(R (R Z7027 u52 52) u116 116),Z2821,Z2821⟩⟩,⟨⟨Z576,Z3816,Z7809,Z576⟩,⟨(R u27 Z1395 27),Z4626,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2158 108),Z5748,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2952 57),(R (R Z7168 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z768,(R (R Z4030 u8 8) u72 72),Z768,Z768⟩,⟨Z1537,(R (R Z4784 u8 8) u72 72),Z1537,Z1537⟩,⟨(R u112 Z2367 112),Z6784,(R u112 Z2367 112),(R u112 Z2367 112)⟩,⟨Z3203,(R (R Z7287 u52 52) u116 116),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3413,(R (R Z7457 u52 52) u116 116),(R u65 Z62 65)⟩,⟨Z1021,Z4266,Z1021,Z1021⟩,⟨(R Z1737 u38 38),Z5090,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R (R (R Z6928 u13 13) u52 52) u77 77) u116 116),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z352 u103 103),Z3663,Z7736,(R Z352 u103 103)⟩,⟨Z1206,Z4482,Z1206,Z1206⟩,⟨(R u37 Z1969 37),Z5360,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2857 u103 103),(R (R Z7056 u13 13) u77 77),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u108 Z604 108),Z3859,(R (R Z7844 u52 52) u116 116),(R u108 Z604 108)⟩,⟨(R u91 Z1427 91),Z4692,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2205 108),Z5868,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3052,Z7190,Z3052,Z3052⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),Z4066,(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R u27 Z1554 27),(R (R Z4807 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u112 Z2418 112),(R (R Z6835 u52 52) u116 116),(R u112 Z2418 112),(R u112 Z2418 112)⟩,⟨Z3252,(R (R Z7337 u13 13) u77 77),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3508,(R (R Z7484 u52 52) u116 116),(R u1 Z101 1)⟩,⟨(R u21 Z1104 21),Z4314,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1814 u103 103),Z5116,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2776 u38 38),Z6976,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z484,Z3718,(R (R Z7759 u52 52) u116 116),Z484⟩,⟨Z1240,Z4540,Z1240,Z1240⟩,⟨(R (R Z2060 u72 72) u103 103),Z5462,(R (R Z2060 u72 72) u103 103),(R (R Z2060 u72 72) u103 103)⟩,⟨Z2888,Z7110,Z2888,Z2888⟩⟩,⟨⟨Z688,Z3882,Z688,Z688⟩,⟨Z1501,(R (R Z4733 u8 8) u72 72),Z1501,Z1501⟩,⟨(R u112 (R u108 Z2262 108) 112),(R (R Z6727 u52 52) u116 116),(R u112 (R u108 Z2262 108) 112),(R u112 (R u108 Z2262 108) 112)⟩,⟨(R u121 Z3137 121),Z7242,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4112,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u91 Z1592 91),(R (R Z4845 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u112 (R u108 Z2473 108) 112),Z6858,(R u112 (R u108 Z2473 108) 112),(R u112 (R u108 Z2473 108) 112)⟩,⟨Z3279,(R (R Z7360 u13 13) u77 77),Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u112 Z3310 112),(R (R Z7389 u13 13) u77 77),(R u1 Z11 1)⟩,⟨(R u82 Z933 82),Z4170,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1644,(R (R Z4874 u8 8) u72 72),Z1644,Z1644⟩,⟨(R (R Z2565 u18 18) u52 52),Z6889,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩⟩,⟨⟨Z187,Z3574,(R (R Z7663 u52 52) u116 116),Z187⟩,⟨(R u21 Z1150 21),Z4404,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1879 37),Z5179,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2801,Z7006,Z2801,Z2801⟩⟩,⟨⟨(R u91 Z541 91),Z3780,Z7788,(R u91 Z541 91)⟩,⟨Z1352,Z4592,Z1352,Z1352⟩,⟨(R Z2140 u44 44),Z5677,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2932 121),Z7146,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z723,(R (R Z4002 u8 8) u72 72),Z723,Z723⟩,⟨Z1524,(R (R Z4763 u8 8) u72 72),Z1524,Z1524⟩,⟨(R Z2325 u77 77),(R (R Z6769 u13 13) u77 77),(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨Z3182,(R (R Z7268 u52 52) u116 116),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3372,(R (R Z7440 u52 52) u116 116),(R u65 Z30 65)⟩,⟨(R u91 Z982 91),Z4230,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5073,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2641 u116 116) u123 123),Z6912,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨(R Z296 u72 72),Z3620,Z7695,(R Z296 u72 72)⟩,⟨Z1193,Z4450,Z1193,Z1193⟩,⟨(R u101 Z1934 101),Z5282,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2830,(R (R Z7031 u52 52) u116 116),Z2830,Z2830⟩⟩,⟨⟨(R Z588 u44 44),Z3824,(R (R Z7814 u52 52) u116 116),(R Z588 u44 44)⟩,⟨(R u27 Z1399 27),Z4638,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2162,Z5752,Z2162,Z2162⟩,⟨(R u57 Z2956 57),(R (R Z7173 u13 13) u77 77),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z773 u77 77),(R (R Z4036 u8 8) u72 72),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1541,(R (R Z4789 u8 8) u72 72),Z1541,Z1541⟩,⟨Z2380,(R (R Z6789 u52 52) u116 116),Z2380,Z2380⟩,⟨Z3207,Z7292,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3432,(R (R Z7464 u52 52) u116 116),(R u65 Z66 65)⟩,⟨Z1032,Z4278,Z1032,Z1032⟩,⟨Z1761,Z5097,Z1761,Z1761⟩,⟨(R u101 Z2734 101),Z6934,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3689,Z7740,(R u65 Z447 65)⟩,⟨Z1214,Z4502,Z1214,Z1214⟩,⟨(R u37 Z1973 37),Z5387,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2862,(R (R Z7060 u13 13) u77 77),Z2862,Z2862⟩⟩,⟨⟨Z608,Z3863,(R (R Z7849 u52 52) u116 116),Z608⟩,⟨Z1446,Z4702,Z1446,Z1446⟩,⟨(R Z2222 u123 123),Z5872,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u59 59),Z7196,(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R (R Z3077 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z809,Z4074,Z809,Z809⟩,⟨(R u27 Z1564 27),(R (R Z4812 u8 8) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2434 u103 103),Z6842,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R Z3260 u123 123),(R (R Z7341 u13 13) u77 77),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3517,(R (R Z7639 u52 52) u116 116),(R u65 Z118 65)⟩,⟨Z1111,Z4340,Z1111,Z1111⟩,⟨Z1819,Z5129,Z1819,Z1819⟩,⟨Z2780,Z6982,Z2780,Z2780⟩⟩,⟨⟨Z497,Z3724,(R (R Z7763 u52 52) u116 116),Z497⟩,⟨Z1249,Z4550,Z1249,Z1249⟩,⟨(R u57 Z2076 57),Z5480,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2895,Z7116,Z2895,Z2895⟩⟩,⟨⟨(R Z694 u13 13),Z3891,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1505,(R (R Z4741 u8 8) u72 72),Z1505,Z1505⟩,⟨(R u112 (R u108 Z2266 108) 112),Z6736,(R u112 (R u108 Z2266 108) 112),(R u112 (R u108 Z2266 108) 112)⟩,⟨(R u121 Z3144 121),Z7249,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u82 Z914 82),Z4120,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1603,(R (R Z4850 u8 8) u72 72),Z1603,Z1603⟩,⟨(R u112 (R u108 Z2478 108) 112),(R (R Z6870 u52 52) u116 116),(R u112 (R u108 Z2478 108) 112),(R u112 (R u108 Z2478 108) 112)⟩,⟨(R u112 Z3293 112),(R (R (R (R Z7366 u13 13) u52 52) u77 77) u116 116),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3322,(R (R (R (R Z7393 u13 13) u52 52) u77 77) u116 116),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z938 27),Z4182,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1648,(R (R Z4896 u8 8) u72 72),Z1648,Z1648⟩,⟨Z2584,Z6893,Z2584,Z2584⟩⟩,⟨⟨Z191,Z3579,(R (R Z7674 u52 52) u116 116),Z191⟩,⟨Z1156,Z4410,Z1156,Z1156⟩,⟨(R u101 Z1890 101),Z5183,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2805,Z7011,Z2805,Z2805⟩⟩,⟨⟨(R u91 Z550 91),Z3787,(R (R Z7792 u52 52) u116 116),(R u91 Z550 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4604,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2147 108),Z5700,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2942 121),(R (R Z7159 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z742,(R (R Z4010 u8 8) u72 72),Z742,Z742⟩,⟨Z1528,(R (R Z4767 u8 8) u72 72),Z1528,Z1528⟩,⟨Z2339,(R (R Z6774 u13 13) u77 77),Z2339,Z2339⟩,⟨Z3192,(R (R Z7279 u52 52) u116 116),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3378,Z7447,(R u65 Z34 65)⟩,⟨Z1006,Z4240,Z1006,Z1006⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5079,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2646 u123 123),(R (R Z6917 u13 13) u77 77),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3637,(R (R Z7719 u52 52) u116 116),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1197 u85 85),Z4460,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1938 101),Z5308,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2839,Z7036,Z2839,Z2839⟩⟩,⟨⟨Z592,Z3833,Z7834,Z592⟩,⟨(R u27 Z1403 27),Z4648,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2191 u44 44) u59 59),Z5811,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,⟨(R u121 Z2976 121),(R (R Z7179 u13 13) u77 77),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z777,(R (R Z4044 u8 8) u72 72),Z777,Z777⟩,⟨Z1546,(R (R Z4798 u8 8) u72 72),Z1546,Z1546⟩,⟨(R Z2403 u48 48),Z6819,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3211,(R (R Z7299 u13 13) u77 77),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,(R (R Z7475 u52 52) u116 116),(R u65 Z70 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4292,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1773,Z5101,Z1773,Z1773⟩,⟨Z2754,Z6940,Z2754,Z2754⟩⟩,⟨⟨Z466,Z3694,Z7745,Z466⟩,⟨(R Z1225 u8 8),Z4514,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u48 48),Z5416,(R (R (R Z2033 u8 8) u38 38) u48 48),(R (R (R Z2033 u8 8) u38 38) u48 48)⟩,⟨Z2869,(R (R Z7066 u13 13) u77 77),Z2869,Z2869⟩⟩,⟨⟨Z612,Z3873,Z612,Z612⟩,⟨(R (R Z1470 u13 13) u25 25),Z4718,(R (R Z1470 u13 13) u25 25),(R (R Z1470 u13 13) u25 25)⟩,⟨(R u112 (R u108 Z2254 108) 112),Z6716,(R u112 (R u108 Z2254 108) 112),(R u112 (R u108 Z2254 108) 112)⟩,⟨(R u57 Z3106 57),Z7229,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u112 Z816 112),Z4088,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨(R u27 Z1571 27),(R (R Z4824 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u112 Z2465 112),Z6846,(R u112 Z2465 112),(R u112 Z2465 112)⟩,⟨Z3265,(R (R (R (R Z7349 u13 13) u52 52) u77 77) u116 116),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3531,Z7646,(R u65 Z129 65)⟩,⟨(R u82 Z1133 82),Z4355,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5136,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2788,Z6992,Z2788,Z2788⟩⟩,⟨⟨Z504,Z3745,Z7768,Z504⟩,⟨(R Z1253 u72 72),Z4560,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u121 Z2106 121),Z5530,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2906 u116 116),Z7128,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z711,(R (R Z3980 u8 8) u72 72),Z711,Z711⟩,⟨Z1509,(R (R Z4750 u8 8) u72 72),Z1509,Z1509⟩,⟨(R u108 Z2273 108),Z6749,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3158,Z7254,Z3158,Z3158⟩⟩,⟨⟨(R u82 Z921 82),Z4130,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1622,(R (R Z4855 u8 8) u72 72),Z1622,Z1622⟩,⟨(R u112 Z2485 112),(R (R Z6874 u52 52) u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨(R u112 Z3298 112),(R (R Z7371 u13 13) u77 77),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3335,Z7425,(R u65 Z22 65)⟩,⟨(R u91 Z964 91),Z4202,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1652,(R (R Z4901 u8 8) u72 72),Z1652,Z1652⟩,⟨(R Z2588 u116 116),Z6900,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3595,Z7679,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1164 21),Z4426,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1898 101),Z5188,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2810,Z7022,Z2810,Z2810⟩⟩,⟨⟨(R u91 Z558 91),Z3810,(R (R Z7804 u52 52) u116 116),(R u91 Z558 91)⟩,⟨(R u91 Z1387 91),Z4612,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2154 108),Z5705,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2948 57),(R (R Z7163 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z757,(R (R Z4018 u8 8) u72 72),Z757,Z757⟩,⟨Z1533,(R (R Z4773 u8 8) u72 72),Z1533,Z1533⟩,⟨(R (R Z2353 u38 38) u48 48),(R (R Z6778 u13 13) u77 77),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨Z3198,(R (R Z7283 u52 52) u116 116),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3385,Z7451,(R u1 Z39 1)⟩,⟨(R (R Z1013 u18 18) u52 52),Z4252,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨Z1726,Z5086,Z1726,Z1726⟩,⟨(R u37 Z2708 37),(R (R Z6923 u13 13) u77 77),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z326 u5 5),Z3644,(R (R Z7728 u52 52) u116 116),(R Z326 u5 5)⟩,⟨Z1201,Z4468,Z1201,Z1201⟩,⟨(R u37 Z1959 37),Z5331,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2850,Z7043,Z2850,Z2850⟩⟩,⟨⟨(R u108 Z598 108),Z3840,(R (R Z7838 u52 52) u116 116),(R u108 Z598 108)⟩,⟨(R u91 Z1423 91),Z4682,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2197 108),Z5815,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2980 121),(R (R (R (R Z7184 u13 13) u52 52) u77 77) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z789,Z4052,Z789,Z789⟩,⟨Z1550,(R (R Z4802 u8 8) u72 72),Z1550,Z1550⟩,⟨(R u112 Z2411 112),Z6824,(R u112 Z2411 112),(R u112 Z2411 112)⟩,⟨Z3239,(R (R Z7306 u13 13) u77 77),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3469,(R (R Z7479 u52 52) u116 116),(R u1 Z90 1)⟩,⟨(R u21 Z1097 21),Z4306,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1801,Z5112,Z1801,Z1801⟩,⟨Z2766,Z6945,Z2766,Z2766⟩⟩,⟨⟨Z475,Z3712,(R (R Z7755 u52 52) u116 116),Z475⟩,⟨Z1232,Z4522,Z1232,Z1232⟩,⟨(R u112 Z2048 112),Z5441,(R u112 Z2048 112),(R u112 Z2048 112)⟩,⟨Z2879,Z7077,Z2879,Z2879⟩⟩,⟨⟨Z684,Z3877,Z684,Z684⟩,⟨(R (R Z1496 u77 77) u89 89),Z4726,(R (R Z1496 u77 77) u89 89),(R (R Z1496 u77 77) u89 89)⟩,⟨(R u108 Z2258 108),Z6722,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3118 57),(R (R Z7234 u52 52) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z830,Z4102,Z830,Z830⟩,⟨(R u91 Z1585 91),(R (R Z4834 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u112 Z2469 112),(R (R Z6852 u52 52) u116 116),(R u112 Z2469 112),(R u112 Z2469 112)⟩,⟨Z3271,(R (R Z7356 u13 13) u77 77),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z161,Z3551,Z7650,Z161⟩,⟨Z1137,Z4374,Z1137,Z1137⟩,⟨(R u108 Z1849 108),Z5154,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2793,(R (R Z6997 u52 52) u116 116),Z2793,Z2793⟩⟩,⟨⟨Z509,Z3750,Z7773,Z509⟩,⟨(R (R Z1331 u18 18) u25 25),Z4574,(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨Z2122,Z5587,Z2122,Z2122⟩,⟨(R Z2911 u116 116),Z7134,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z715,(R (R Z3988 u8 8) u72 72),Z715,Z715⟩,⟨Z1513,(R (R Z4754 u8 8) u72 72),Z1513,Z1513⟩,⟨(R u37 Z2284 37),Z6756,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3171,Z7259,Z3171,Z3171⟩⟩,⟨⟨(R u82 Z925 82),Z4142,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1629,(R (R Z4863 u8 8) u72 72),Z1629,Z1629⟩,⟨(R u121 Z2525 121),(R (R Z6878 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u112 Z3302 112),(R (R Z7375 u13 13) u77 77),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u112 Z3307 112),(R (R Z7386 u13 13) u77 77),(R u1 Z7 1)⟩,⟨(R u82 Z930 82),Z4158,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1641,(R (R Z4870 u8 8) u72 72),Z1641,Z1641⟩,⟨Z2558,Z6884,Z2558,Z2558⟩⟩,⟨⟨(R Z167 u8 8),Z3569,Z7658,(R Z167 u8 8)⟩,⟨(R Z1145 u85 85),Z4390,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u108 Z1859 108),Z5163,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2798,Z7003,Z2798,Z2798⟩⟩,⟨⟨(R u27 Z518 27),Z3775,Z7785,(R u27 Z518 27)⟩,⟨(R u82 Z1348 82),Z4586,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2136,Z5661,Z2136,Z2136⟩,⟨(R u57 Z2926 57),(R (R Z7141 u52 52) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z720 u77 77),(R (R Z3996 u8 8) u72 72),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1518,(R (R Z4759 u8 8) u72 72),Z1518,Z1518⟩,⟨(R u101 Z2310 101),(R (R Z6764 u13 13) u77 77),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3178,Z7264,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3352,Z7434,(R u65 Z27 65)⟩,⟨(R u91 Z977 91),Z4218,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1657,Z5062,Z1657,Z1657⟩,⟨(R (R Z2619 u52 52) u59 59),Z6907,(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3615,Z7688,(R (R Z272 u5 5) u38 38)⟩,⟨Z1182,Z4438,Z1182,Z1182⟩,⟨(R (R u101 Z1904 101) u103 103),Z5213,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2824,Z7028,Z2824,Z2824⟩⟩,⟨⟨Z579,Z3817,Z7810,Z579⟩,⟨(R u27 Z1396 27),Z4628,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2159 108),Z5749,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2953 57),(R (R Z7169 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z770,(R (R Z4032 u8 8) u72 72),Z770,Z770⟩,⟨Z1538,(R (R Z4785 u8 8) u72 72),Z1538,Z1538⟩,⟨(R u112 Z2369 112),Z6785,(R u112 Z2369 112),(R u112 Z2369 112)⟩,⟨Z3204,(R (R Z7288 u52 52) u116 116),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3415,Z7459,(R u65 Z63 65)⟩,⟨(R u82 Z1026 82),Z4270,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1752,Z5091,Z1752,Z1752⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z6929 u13 13) u77 77),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z406,Z3666,(R (R Z7737 u52 52) u116 116),Z406⟩,⟨Z1208,Z4494,Z1208,Z1208⟩,⟨(R u37 Z1970 37),Z5361,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2858 u103 103),(R (R Z7057 u13 13) u77 77),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z605,Z3860,(R (R Z7845 u52 52) u116 116),Z605⟩,⟨(R u91 Z1428 91),Z4694,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2207,Z5869,Z2207,Z2207⟩,⟨(R (R (R Z3073 u44 44) u52 52) u59 59),Z7191,(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R (R Z3073 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R (R Z803 u8 8) u48 48),Z4068,(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R u27 Z1558 27),(R (R Z4809 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2420,Z6837,Z2420,Z2420⟩,⟨Z3257,(R (R Z7338 u13 13) u77 77),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3509,(R (R Z7485 u52 52) u116 116),(R u65 Z115 65)⟩,⟨(R u21 Z1105 21),Z4326,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1815,Z5124,Z1815,Z1815⟩,⟨(R Z2777 u38 38),(R (R Z6978 u52 52) u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z488,Z3719,Z7760,Z488⟩,⟨Z1242,Z4542,Z1242,Z1242⟩,⟨Z2064,Z5470,Z2064,Z2064⟩,⟨Z2889,Z7112,Z2889,Z2889⟩⟩,⟨⟨Z689,Z3883,Z689,Z689⟩,⟨Z1502,(R (R Z4736 u8 8) u72 72),Z1502,Z1502⟩,⟨(R u108 Z2263 108),Z6729,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3138 121),(R (R Z7244 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u82 Z910 82),Z4114,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u91 Z1596 91),(R (R Z4846 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u112 (R u108 Z2474 108) 112),(R (R Z6859 u52 52) u116 116),(R u112 (R u108 Z2474 108) 112),(R u112 (R u108 Z2474 108) 112)⟩,⟨Z3282,(R (R Z7361 u13 13) u77 77),Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3312,(R (R Z7390 u13 13) u77 77),(R u1 Z15 1)⟩,⟨(R u82 Z934 82),Z4174,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1645,(R (R Z4879 u8 8) u72 72),Z1645,Z1645⟩,⟨(R (R Z2567 u18 18) u52 52),Z6890,(R (R Z2567 u18 18) u52 52),(R (R Z2567 u18 18) u52 52)⟩⟩,⟨⟨(R Z188 u72 72),Z3575,Z7664,(R Z188 u72 72)⟩,⟨(R u21 Z1151 21),Z4406,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1880 37),Z5180,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2802,Z7007,Z2802,Z2802⟩⟩,⟨⟨(R u91 Z544 91),Z3783,Z7789,(R u91 Z544 91)⟩,⟨(R u82 Z1353 82),Z4598,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R Z2141 u44 44),Z5678,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2933 121),(R (R Z7148 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z724,(R (R Z4004 u8 8) u72 72),Z724,Z724⟩,⟨Z1525,(R (R Z4764 u8 8) u72 72),Z1525,Z1525⟩,⟨Z2329,(R (R Z6770 u13 13) u77 77),Z2329,Z2329⟩,⟨Z3184,Z7269,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,Z7442,(R u65 Z31 65)⟩,⟨Z985,Z4232,Z985,Z985⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5074,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z6913 u52 52) u116 116),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨(R Z297 u72 72),Z3632,Z7699,(R Z297 u72 72)⟩,⟨Z1194,Z4454,Z1194,Z1194⟩,⟨(R u101 Z1935 101),Z5283,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2831,(R (R Z7032 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R Z589 u44 44),Z3828,Z7815,(R Z589 u44 44)⟩,⟨(R u27 Z1400 27),Z4642,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2163,Z5785,Z2163,Z2163⟩,⟨(R u121 Z2973 121),(R (R Z7176 u13 13) u77 77),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z774 u77 77),(R (R Z4038 u8 8) u72 72),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1542,(R (R Z4795 u8 8) u72 72),Z1542,Z1542⟩,⟨Z2382,Z6790,Z2382,Z2382⟩,⟨Z3208,(R (R Z7296 u13 13) u77 77),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3433,Z7465,(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1040 u116 116),Z4280,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1762,Z5098,Z1762,Z1762⟩,⟨(R u101 Z2738 101),Z6935,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z3690,Z7742,(R (R Z455 u77 77) u89 89)⟩,⟨Z1216,Z4506,Z1216,Z1216⟩,⟨(R u37 Z1974 37),Z5388,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2863,(R (R Z7062 u13 13) u77 77),Z2863,Z2863⟩⟩,⟨⟨(R u108 Z609 108),Z3864,(R (R Z7850 u52 52) u116 116),(R u108 Z609 108)⟩,⟨Z1447,Z4704,Z1447,Z1447⟩,⟨(R u112 (R u108 Z2250 108) 112),Z6713,(R u112 (R u108 Z2250 108) 112),(R u112 (R u108 Z2250 108) 112)⟩,⟨(R u108 Z3094 108),(R (R Z7198 u52 52) u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u112 Z810 112),Z4078,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R u27 Z1565 27),(R (R Z4815 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u112 (R u108 Z2462 108) 112),Z6843,(R u112 (R u108 Z2462 108) 112),(R u112 (R u108 Z2462 108) 112)⟩,⟨(R Z3262 u123 123),(R (R Z7343 u13 13) u77 77),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3519,Z7640,(R u65 Z125 65)⟩,⟨Z1115,Z4346,Z1115,Z1115⟩,⟨Z1822,Z5132,Z1822,Z1822⟩,⟨Z2781,Z6983,Z2781,Z2781⟩⟩,⟨⟨Z498,Z3733,(R (R Z7764 u52 52) u116 116),Z498⟩,⟨(R Z1250 u72 72),Z4554,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u121 Z2096 121),Z5505,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2900,Z7118,Z2900,Z2900⟩⟩,⟨⟨Z708,(R (R Z3974 u8 8) u72 72),Z708,Z708⟩,⟨Z1506,(R (R Z4747 u8 8) u72 72),Z1506,Z1506⟩,⟨(R u112 (R u108 Z2267 108) 112),Z6738,(R u112 (R u108 Z2267 108) 112),(R u112 (R u108 Z2267 108) 112)⟩,⟨(R u121 Z3149 121),Z7251,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u82 Z916 82),Z4122,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1606,(R (R Z4851 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u112 (R u108 Z2479 108) 112),Z6871,(R u112 (R u108 Z2479 108) 112),(R u112 (R u108 Z2479 108) 112)⟩,⟨Z3294,(R (R Z7367 u13 13) u77 77),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,(R (R (R (R Z7394 u13 13) u52 52) u77 77) u116 116),(R u65 Z19 65)⟩,⟨(R u27 Z941 27),Z4186,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1649,(R (R Z4898 u8 8) u72 72),Z1649,Z1649⟩,⟨(R u82 Z2585 82),Z6895,(R u82 Z2585 82),(R u82 Z2585 82)⟩⟩,⟨⟨(R Z192 u72 72),Z3589,Z7675,(R Z192 u72 72)⟩,⟨Z1158,Z4414,Z1158,Z1158⟩,⟨(R u101 Z1891 101),Z5184,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2806,(R (R Z7012 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z554 91),Z3789,(R (R Z7793 u52 52) u116 116),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),Z4606,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2148,Z5702,Z2148,Z2148⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7160,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R Z747 u13 13),(R (R Z4012 u8 8) u72 72),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1529,(R (R Z4769 u8 8) u72 72),Z1529,Z1529⟩,⟨Z2348,(R (R (R (R Z6775 u13 13) u52 52) u77 77) u116 116),Z2348,Z2348⟩,⟨Z3193,Z7280,Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z35,Z3380,Z7448,Z35⟩,⟨(R Z1010 u18 18),Z4242,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5083,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2700,(R (R Z6920 u13 13) u77 77),Z2700,Z2700⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3639,(R (R Z7723 u52 52) u116 116),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1198 u85 85),Z4462,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1939 101),Z5312,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2841,(R (R Z7037 u13 13) u77 77),Z2841,Z2841⟩⟩,⟨⟨Z593,Z3835,Z7835,Z593⟩,⟨(R u27 Z1404 27),Z4676,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2193 u44 44) u59 59),Z5812,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u121 Z2977 121),(R (R Z7180 u13 13) u77 77),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z778,(R (R Z4046 u8 8) u72 72),Z778,Z778⟩,⟨Z1547,(R (R Z4799 u8 8) u72 72),Z1547,Z1547⟩,⟨(R Z2404 u48 48),Z6820,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3219,(R (R Z7301 u13 13) u77 77),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3460,Z7476,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4294,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1787,Z5103,Z1787,Z1787⟩,⟨Z2755,Z6941,Z2755,Z2755⟩⟩,⟨⟨Z471,Z3696,Z7746,Z471⟩,⟨(R Z1227 u8 8),Z4516,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2034 u8 8) u38 38),Z5417,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2873,(R (R Z7067 u13 13) u77 77),Z2873,Z2873⟩⟩,⟨⟨Z671,Z3874,Z671,Z671⟩,⟨Z1477,Z4720,Z1477,Z1477⟩,⟨(R u112 (R u108 Z2255 108) 112),Z6719,(R u112 (R u108 Z2255 108) 112),(R u112 (R u108 Z2255 108) 112)⟩,⟨(R u57 Z3111 57),Z7230,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u112 Z819 112),Z4090,(R u112 Z819 112),(R u112 Z819 112)⟩,⟨(R u27 Z1572 27),(R (R Z4826 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u112 (R u108 Z2466 108) 112),Z6848,(R u112 (R u108 Z2466 108) 112),(R u112 (R u108 Z2466 108) 112)⟩,⟨Z3266,(R (R Z7351 u13 13) u77 77),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3545,Z7647,(R u65 Z130 65)⟩,⟨(R u82 Z1134 82),Z4358,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1845,Z5137,Z1845,Z1845⟩,⟨Z2790,Z6993,Z2790,Z2790⟩⟩,⟨⟨Z506,Z3746,Z7770,Z506⟩,⟨Z1307,Z4566,Z1307,Z1307⟩,⟨(R u121 Z2109 121),Z5556,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2907 u116 116),Z7129,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z712,(R (R Z3982 u8 8) u72 72),Z712,Z712⟩,⟨Z1510,(R (R Z4751 u8 8) u72 72),Z1510,Z1510⟩,⟨Z2276,Z6752,Z2276,Z2276⟩,⟨Z3162,Z7255,Z3162,Z3162⟩⟩,⟨⟨(R u82 Z922 82),Z4134,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1626,(R (R Z4856 u8 8) u72 72),Z1626,Z1626⟩,⟨(R u57 Z2490 57),Z6875,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3299,(R (R Z7372 u13 13) u77 77),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,Z7428,(R u65 Z23 65)⟩,⟨(R u91 Z967 91),Z4206,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1653,(R (R Z4902 u8 8) u72 72),Z1653,Z1653⟩,⟨Z2594,(R (R Z6901 u13 13) u77 77),Z2594,Z2594⟩⟩,⟨⟨Z247,Z3596,Z7680,Z247⟩,⟨Z1167,Z4430,Z1167,Z1167⟩,⟨(R u101 Z1899 101),Z5189,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2811,(R (R Z7023 u52 52) u116 116),Z2811,Z2811⟩⟩,⟨⟨Z560,Z3811,Z7805,Z560⟩,⟨(R u91 Z1388 91),Z4616,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2155 108),Z5706,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2949 57),Z7165,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z758,(R (R Z4020 u8 8) u72 72),Z758,Z758⟩,⟨Z1534,(R (R Z4775 u8 8) u72 72),Z1534,Z1534⟩,⟨(R Z2354 u38 38),Z6781,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3199,Z7284,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3386,Z7452,(R u1 Z40 1)⟩,⟨(R Z1014 u52 52),Z4254,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1733 u38 38),Z5087,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6924 u13 13) u77 77),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3645,(R (R Z7729 u52 52) u116 116),(R (R Z348 u72 72) u103 103)⟩,⟨Z1202,Z4470,Z1202,Z1202⟩,⟨(R u37 Z1960 37),Z5338,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2853 u103 103),Z7045,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u108 Z600 108),Z3841,(R (R Z7839 u52 52) u116 116),(R u108 Z600 108)⟩,⟨(R u91 Z1424 91),Z4684,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2198 108),Z5816,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2981 121),(R (R Z7185 u13 13) u77 77),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4054,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1551,(R (R Z4803 u8 8) u72 72),Z1551,Z1551⟩,⟨(R u112 Z2412 112),(R (R Z6825 u52 52) u116 116),(R u112 Z2412 112),(R u112 Z2412 112)⟩,⟨Z3245,(R (R Z7332 u13 13) u77 77),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3470,Z7480,(R u1 Z91 1)⟩,⟨(R u21 Z1098 21),Z4308,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1811,Z5113,Z1811,Z1811⟩,⟨Z2768,Z6972,Z2768,Z2768⟩⟩,⟨⟨Z478,Z3713,Z7756,Z478⟩,⟨Z1234,Z4530,Z1234,Z1234⟩,⟨Z2049,Z5443,Z2049,Z2049⟩,⟨(R Z2881 u52 52),(R (R Z7078 u52 52) u116 116),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z685,Z3879,Z685,Z685⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),Z4728,(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,⟨(R u108 Z2259 108),Z6723,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3124 57),Z7235,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4106,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1586 91),(R (R Z4836 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u112 Z2470 112),Z6854,(R u112 Z2470 112),(R u112 Z2470 112)⟩,⟨Z3273,(R (R Z7357 u13 13) u77 77),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3563,Z7652,(R Z162 u8 8)⟩,⟨(R u82 Z1138 82),Z4378,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1851,Z5156,Z1851,Z1851⟩,⟨Z2794,Z6998,Z2794,Z2794⟩⟩,⟨⟨Z510,Z3752,Z7774,Z510⟩,⟨(R (R Z1332 u18 18) u25 25),Z4576,(R (R Z1332 u18 18) u25 25),(R (R Z1332 u18 18) u25 25)⟩,⟨Z2124,Z5596,Z2124,Z2124⟩,⟨(R u57 Z2915 57),Z7135,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z716,(R (R Z3990 u8 8) u72 72),Z716,Z716⟩,⟨Z1514,(R (R Z4755 u8 8) u72 72),Z1514,Z1514⟩,⟨(R u37 Z2290 37),Z6758,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3172,Z7260,Z3172,Z3172⟩⟩,⟨⟨(R u82 Z926 82),Z4146,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1634,(R (R Z4864 u8 8) u72 72),Z1634,Z1634⟩,⟨(R u121 Z2529 121),(R (R Z6879 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3303,(R (R Z7376 u13 13) u77 77),Z3303,Z3303⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3308,(R (R Z7387 u13 13) u77 77),(R u1 Z9 1)⟩,⟨(R u82 Z931 82),Z4160,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1642,(R (R Z4872 u8 8) u72 72),Z1642,Z1642⟩,⟨(R (R Z2563 u18 18) u52 52),(R (R Z6885 u13 13) u77 77),(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩⟩,⟨⟨Z175,Z3570,Z7661,Z175⟩,⟨Z1148,Z4400,Z1148,Z1148⟩,⟨(R u108 Z1862 108),Z5168,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2799,Z7004,Z2799,Z2799⟩⟩,⟨⟨(R u27 Z522 27),Z3776,Z7786,(R u27 Z522 27)⟩,⟨(R u82 Z1350 82),Z4588,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2137,Z5670,Z2137,Z2137⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7142,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R Z721 u77 77),(R (R Z3998 u8 8) u72 72),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1519,(R (R Z4760 u8 8) u72 72),Z1519,Z1519⟩,⟨(R u101 Z2313 101),(R (R Z6767 u13 13) u77 77),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3180,Z7266,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3353,Z7435,(R u65 Z28 65)⟩,⟨(R u91 Z979 91),Z4220,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1658,Z5069,Z1658,Z1658⟩,⟨Z2632,Z6909,Z2632,Z2632⟩⟩,⟨⟨(R Z294 u72 72),Z3616,(R (R Z7693 u52 52) u116 116),(R Z294 u72 72)⟩,⟨Z1183,Z4446,Z1183,Z1183⟩,⟨(R u101 Z1932 101),Z5233,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2827,Z7029,Z2827,Z2827⟩⟩,⟨⟨Z582,Z3820,(R (R Z7812 u52 52) u116 116),Z582⟩,⟨(R u27 Z1397 27),Z4634,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2160,Z5750,Z2160,Z2160⟩,⟨(R u57 Z2954 57),Z7170,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z771 u77 77),(R (R Z4034 u8 8) u72 72),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1539,(R (R Z4787 u8 8) u72 72),Z1539,Z1539⟩,⟨(R u112 Z2371 112),Z6787,(R u112 Z2371 112),(R u112 Z2371 112)⟩,⟨Z3205,(R (R Z7289 u52 52) u116 116),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3417,Z7462,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1027 82),Z4274,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1759,Z5093,Z1759,Z1759⟩,⟨(R u101 Z2729 101),(R (R Z6930 u13 13) u77 77),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z434 65),Z3668,Z7738,(R u65 Z434 65)⟩,⟨Z1210,Z4498,Z1210,Z1210⟩,⟨(R u37 Z1971 37),Z5385,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2859,(R (R Z7058 u13 13) u77 77),Z2859,Z2859⟩⟩,⟨⟨(R u108 Z606 108),Z3861,Z7846,(R u108 Z606 108)⟩,⟨(R u91 Z1429 91),Z4696,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2211,Z5870,Z2211,Z2211⟩,⟨(R (R Z3074 u52 52) u59 59),Z7192,(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨Z806,Z4070,Z806,Z806⟩,⟨(R u27 Z1559 27),(R (R Z4810 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2424,Z6839,Z2424,Z2424⟩,⟨(R Z3258 u123 123),(R (R (R (R Z7339 u13 13) u52 52) u77 77) u116 116),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,Z7486,(R u65 Z116 65)⟩,⟨Z1109,Z4332,Z1109,Z1109⟩,⟨(R Z1817 u103 103),Z5125,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2778 u38 38),Z6979,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z491,Z3721,Z7761,Z491⟩,⟨Z1245,Z4546,Z1245,Z1245⟩,⟨(R u57 Z2067 57),Z5473,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2893,(R (R Z7114 u52 52) u116 116),Z2893,Z2893⟩⟩,⟨⟨Z690,Z3884,Z690,Z690⟩,⟨Z1503,(R (R Z4738 u8 8) u72 72),Z1503,Z1503⟩,⟨(R u108 Z2264 108),Z6730,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3142 121),Z7246,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u82 Z911 82),Z4116,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u91 Z1597 91),(R (R Z4847 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u112 Z2475 112),Z6860,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨(R Z3288 u48 48),(R (R Z7364 u13 13) u77 77),(R Z3288 u48 48),(R Z3288 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3317,(R (R Z7391 u13 13) u77 77),(R u1 Z16 1)⟩,⟨(R u82 Z935 82),Z4178,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1646,(R (R Z4890 u8 8) u72 72),Z1646,Z1646⟩,⟨Z2573,Z6891,Z2573,Z2573⟩⟩,⟨⟨(R Z189 u72 72),Z3577,Z7665,(R Z189 u72 72)⟩,⟨(R u21 Z1152 21),Z4407,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1885 37),Z5181,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2803,Z7008,Z2803,Z2803⟩⟩,⟨⟨(R u91 Z546 91),Z3784,Z7790,(R u91 Z546 91)⟩,⟨(R Z1356 u89 89),Z4600,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u108 Z2144 108),Z5679,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2939 121),Z7151,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z729,(R (R Z4006 u8 8) u72 72),Z729,Z729⟩,⟨Z1526,(R (R Z4765 u8 8) u72 72),Z1526,Z1526⟩,⟨Z2335,(R (R Z6771 u13 13) u77 77),Z2335,Z2335⟩,⟨Z3186,Z7270,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,Z7444,(R u65 Z32 65)⟩,⟨Z989,Z4234,Z989,Z989⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5076,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2644 u116 116) u123 123),Z6915,(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨Z298,Z3633,(R (R Z7701 u52 52) u116 116),Z298⟩,⟨(R Z1195 u85 85),Z4456,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1936 101),Z5305,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2834,(R (R Z7033 u52 52) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R Z590 u44 44),Z3829,Z7817,(R Z590 u44 44)⟩,⟨(R u27 Z1401 27),Z4644,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2168,Z5803,Z2168,Z2168⟩,⟨(R u121 Z2974 121),(R (R Z7177 u13 13) u77 77),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z775,(R (R Z4040 u8 8) u72 72),Z775,Z775⟩,⟨Z1544,(R (R Z4796 u8 8) u72 72),Z1544,Z1544⟩,⟨Z2395,Z6791,Z2395,Z2395⟩,⟨Z3209,(R (R Z7297 u13 13) u77 77),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3437,Z7466,(R u65 Z68 65)⟩,⟨(R u21 Z1043 21),Z4282,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z1763,Z5099,Z1763,Z1763⟩,⟨(R u101 Z2740 101),Z6936,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z459,Z3691,Z7743,Z459⟩,⟨Z1219,Z4510,Z1219,Z1219⟩,⟨Z2011,Z5389,Z2011,Z2011⟩,⟨Z2867,(R (R (R (R Z7064 u13 13) u52 52) u77 77) u116 116),Z2867,Z2867⟩⟩,⟨⟨(R u108 Z610 108),Z3866,(R (R Z7851 u52 52) u116 116),(R u108 Z610 108)⟩,⟨(R u21 Z1449 21),Z4708,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 Z2252 108),Z6714,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R Z3100 u116 116) u123 123),Z7199,(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨(R u112 Z813 112),Z4084,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨(R u27 Z1566 27),(R (R Z4816 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u112 Z2463 112),(R (R Z6844 u52 52) u116 116),(R u112 Z2463 112),(R u112 Z2463 112)⟩,⟨(R Z3263 u123 123),(R (R Z7344 u13 13) u77 77),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,Z7643,(R u65 Z126 65)⟩,⟨(R Z1121 u18 18),Z4350,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1825,Z5134,Z1825,Z1825⟩,⟨Z2783,Z6986,Z2783,Z2783⟩⟩,⟨⟨Z499,Z3742,(R (R Z7765 u52 52) u116 116),Z499⟩,⟨(R Z1251 u72 72),Z4556,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u121 Z2100 121),Z5508,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2901,Z7122,Z2901,Z2901⟩⟩,⟨⟨Z709,(R (R Z3976 u8 8) u72 72),Z709,Z709⟩,⟨Z1507,(R (R Z4748 u8 8) u72 72),Z1507,Z1507⟩,⟨(R u112 (R u108 Z2268 108) 112),(R (R Z6744 u52 52) u116 116),(R u112 (R u108 Z2268 108) 112),(R u112 (R u108 Z2268 108) 112)⟩,⟨(R u121 Z3150 121),Z7252,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u82 Z918 82),Z4124,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1620,(R (R Z4853 u8 8) u72 72),Z1620,Z1620⟩,⟨(R u112 (R u108 Z2480 108) 112),Z6872,(R u112 (R u108 Z2480 108) 112),(R u112 (R u108 Z2480 108) 112)⟩,⟨(R u112 Z3296 112),(R (R Z7368 u13 13) u77 77),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3331,(R (R Z7396 u13 13) u77 77),(R u65 Z20 65)⟩,⟨(R u27 Z945 27),Z4190,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1650,(R (R Z4899 u8 8) u72 72),Z1650,Z1650⟩,⟨(R u82 Z2586 82),(R (R Z6897 u52 52) u116 116),(R u82 Z2586 82),(R u82 Z2586 82)⟩⟩,⟨⟨(R Z193 u72 72),Z3591,Z7676,(R Z193 u72 72)⟩,⟨(R u21 Z1160 21),Z4418,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1892 101),Z5185,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2807,Z7013,Z2807,Z2807⟩⟩,⟨⟨(R u91 Z555 91),Z3791,Z7794,(R u91 Z555 91)⟩,⟨(R u91 Z1380 91),Z4608,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2150,Z5703,Z2150,Z2150⟩,⟨Z2946,Z7161,Z2946,Z2946⟩⟩,⟨⟨Z749,(R (R Z4014 u8 8) u72 72),Z749,Z749⟩,⟨Z1530,(R (R Z4770 u8 8) u72 72),Z1530,Z1530⟩,⟨(R (R Z2350 u38 38) u48 48),(R (R Z6776 u13 13) u77 77),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨Z3194,Z7281,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3382,(R (R Z7449 u52 52) u116 116),(R u1 Z36 1)⟩,⟨(R (R Z1011 u18 18) u52 52),Z4246,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5084,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2703 37),(R (R Z6921 u13 13) u77 77),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3641,Z7725,(R (R Z323 u5 5) u8 8)⟩,⟨Z1199,Z4464,Z1199,Z1199⟩,⟨(R u101 Z1940 101),Z5317,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2845,Z7041,Z2845,Z2845⟩⟩,⟨⟨(R u108 Z595 108),Z3837,Z7836,(R u108 Z595 108)⟩,⟨(R u91 Z1421 91),Z4678,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2194 u44 44) u59 59),Z5813,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u121 Z2978 121),(R (R Z7182 u13 13) u77 77),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z780,(R (R Z4048 u8 8) u72 72),Z780,Z780⟩,⟨Z1548,(R (R Z4800 u8 8) u72 72),Z1548,Z1548⟩,⟨(R Z2406 u48 48),Z6821,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨(R Z3233 u59 59),(R (R (R (R Z7303 u13 13) u52 52) u77 77) u116 116),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨Z88,Z3463,Z7477,Z88⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4298,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1788,Z5105,Z1788,Z1788⟩,⟨Z2758,(R (R Z6942 u52 52) u116 116),Z2758,Z2758⟩⟩,⟨⟨Z472,Z3707,Z7747,Z472⟩,⟨Z1229,Z4518,Z1229,Z1229⟩,⟨(R (R (R Z2035 u8 8) u38 38) u48 48),Z5431,(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R (R Z2035 u8 8) u38 38) u48 48)⟩,⟨Z2874,Z7071,Z2874,Z2874⟩⟩,⟨⟨Z682,Z3875,Z682,Z682⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),Z4722,(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,⟨(R u112 (R u108 Z2256 108) 112),Z6720,(R u112 (R u108 Z2256 108) 112),(R u112 (R u108 Z2256 108) 112)⟩,⟨(R u57 Z3112 57),Z7232,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u112 Z822 112),Z4098,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R u91 Z1580 91),(R (R Z4827 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u112 (R u108 Z2467 108) 112),Z6850,(R u112 (R u108 Z2467 108) 112),(R u112 (R u108 Z2467 108) 112)⟩,⟨Z3268,(R (R Z7353 u13 13) u77 77),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z139,Z3546,(R (R Z7648 u52 52) u116 116),Z139⟩,⟨Z1135,Z4366,Z1135,Z1135⟩,⟨(R u108 Z1846 108),Z5146,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2791,Z6995,Z2791,Z2791⟩⟩,⟨⟨Z507,Z3747,Z7771,Z507⟩,⟨(R (R Z1329 u18 18) u25 25),Z4568,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨Z2112,Z5584,Z2112,Z2112⟩,⟨(R Z2908 u116 116),Z7131,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z713,(R (R Z3984 u8 8) u72 72),Z713,Z713⟩,⟨Z1511,(R (R Z4752 u8 8) u72 72),Z1511,Z1511⟩,⟨(R u37 Z2278 37),Z6754,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3166,Z7256,Z3166,Z3166⟩⟩,⟨⟨(R u82 Z923 82),Z4138,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1627,(R (R Z4857 u8 8) u72 72),Z1627,Z1627⟩,⟨(R u121 Z2516 121),Z6876,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u112 Z3300 112),(R (R (R (R Z7373 u13 13) u52 52) u77 77) u116 116),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,(R (R Z7430 u52 52) u116 116),(R u65 Z24 65)⟩,⟨(R u91 Z970 91),Z4210,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1654,(R (R Z4903 u8 8) u72 72),Z1654,Z1654⟩,⟨Z2606,Z6902,Z2606,Z2606⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3603,(R (R Z7682 u52 52) u116 116),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1168,Z4432,Z1168,Z1168⟩,⟨(R u101 Z1901 101),Z5190,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2813,Z7025,Z2813,Z2813⟩⟩,⟨⟨Z565,Z3813,Z7807,Z565⟩,⟨(R u91 Z1390 91),Z4618,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2156 108),Z5707,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2950 57),Z7166,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z759,(R (R Z4026 u8 8) u72 72),Z759,Z759⟩,⟨Z1535,(R (R Z4776 u8 8) u72 72),Z1535,Z1535⟩,⟨(R (R Z2355 u38 38) u48 48),Z6782,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨Z3201,Z7285,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3388,Z7455,(R u1 Z42 1)⟩,⟨(R u82 Z1016 82),Z4258,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1734 u38 38),Z5088,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u37 Z2712 37),(R (R Z6926 u13 13) u77 77),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3652,Z7733,(R (R Z349 u72 72) u103 103)⟩,⟨Z1203,Z4476,Z1203,Z1203⟩,⟨(R u37 Z1961 37),Z5354,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2855 u103 103),Z7047,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z602,Z3854,Z7842,Z602⟩,⟨(R u91 Z1425 91),Z4688,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2201 108),Z5834,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2982 121),(R (R Z7186 u13 13) u77 77),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),Z4058,(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨Z1552,(R (R Z4804 u8 8) u72 72),Z1552,Z1552⟩,⟨(R u112 Z2414 112),Z6826,(R u112 Z2414 112),(R u112 Z2414 112)⟩,⟨Z3246,(R (R Z7333 u13 13) u77 77),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3472,Z7481,(R u1 Z92 1)⟩,⟨(R u21 Z1099 21),Z4310,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1812 u103 103),Z5114,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2771,Z6973,Z2771,Z2771⟩⟩,⟨⟨Z480,Z3715,Z7757,Z480⟩,⟨Z1236,Z4532,Z1236,Z1236⟩,⟨(R u112 Z2051 112),Z5445,(R u112 Z2051 112),(R u112 Z2051 112)⟩,⟨(R Z2884 u52 52),Z7108,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z686,Z3880,Z686,Z686⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),Z4730,(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,⟨(R u112 (R u108 Z2260 108) 112),Z6725,(R u112 (R u108 Z2260 108) 112),(R u112 (R u108 Z2260 108) 112)⟩,⟨(R u121 Z3132 121),Z7236,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4108,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1590 91),(R (R Z4838 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 Z2471 112),Z6855,(R u112 Z2471 112),(R u112 Z2471 112)⟩,⟨Z3275,(R (R (R (R Z7358 u13 13) u52 52) u77 77) u116 116),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3564,Z7654,(R Z163 u8 8)⟩,⟨(R u82 Z1139 82),Z4384,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u108 Z1853 108),Z5159,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2795,Z6999,Z2795,Z2795⟩⟩,⟨⟨Z511,Z3756,Z7782,Z511⟩,⟨(R u82 Z1344 82),Z4578,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2126,Z5604,Z2126,Z2126⟩,⟨(R u57 Z2916 57),Z7137,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z717,(R (R Z3992 u8 8) u72 72),Z717,Z717⟩,⟨Z1515,(R (R Z4756 u8 8) u72 72),Z1515,Z1515⟩,⟨(R Z2299 u13 13),Z6759,(R Z2299 u13 13),(R Z2299 u13 13)⟩,⟨Z3173,(R (R Z7261 u52 52) u116 116),Z3173,Z3173⟩⟩,⟨⟨(R u82 Z927 82),Z4150,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1635,(R (R Z4865 u8 8) u72 72),Z1635,Z1635⟩,⟨Z2537,(R (R Z6880 u52 52) u116 116),Z2537,Z2537⟩,⟨(R u112 Z3304 112),(R (R Z7383 u13 13) u77 77),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41111 ok41111)
