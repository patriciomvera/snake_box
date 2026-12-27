import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s29036 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440955) (lf 57349) (lf 57349)) (node (lf 35736342749209) (lf 1026927929504596020) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228341807) (lf 9150666010240467468316) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418382426180) (lf 103364428267546) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 22541666164743) (lf 3506547) (lf 22541666164743) (lf 22541666164743)) (node (lf 15503532199) (lf 1080980471888609364) (lf 15503532199) (lf 15503532199)) (node (lf 8486466154191170060422) (lf 7231754255613330292744) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298240007368016167116) (lf 8707800041680603316260) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117108525670547) (lf 864774700667502616) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015240155279) (lf 138548666662936) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966972559) (lf 81373255860236) (lf 14966972559) (lf 14966972559)) (node (lf 16846250171) (lf 129756331606096) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618172539877081226) (lf 1144001176099864606) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639529) (lf 123157785346106) (lf 8120639529) (lf 8120639529)) (node (lf 16711950549) (lf 107761669537806) (lf 16711950549) (lf 16711950549)) (lf 3162383))) (node (node (node (lf 1597575) (lf 3162439) (lf 1597575) (lf 1597575)) (node (lf 106113677893785) (lf 1026922978950807610) (lf 106113677893785) (lf 106113677893785)) (node (lf 9371810785588751483038) (lf 9298167911833444024360) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 196819494387750) (lf 1261594) (lf 196819494387750) (lf 196819494387750))) (node (node (lf 1269899) (lf 3211649) (lf 1269899) (lf 1269899)) (node (lf 10920724719606218145800) (lf 1135024766928781398) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027399365) (lf 5903651732698609958920) (lf 14027399365) (lf 14027399365)) (node (lf 958547) (lf 108863462883376) (lf 958547) (lf 958547))) (node (node (lf 10268893331) (lf 1143997877564981272) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849709) (lf 117658348077086) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080978823360118984) (lf 7305703363693911605260) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1720444884831944766)) (node (node (lf 86322065875085) (lf 1026913083346157608) (lf 86322065875085) (lf 86322065875085)) (node (lf 67624059232283) (lf 123159530176596) (lf 67624059232283) (lf 67624059232283)) (node (lf 8255168603) (lf 7305604288900155785236) (lf 8255168603) (lf 8255168603)) (lf 3195163))) (node (node (node (lf 2483200005) (lf 3473749) (lf 2483200005) (lf 2483200005)) (node (lf 124255955353763) (lf 1035933476740448320) (lf 124255955353763) (lf 124255955353763)) (node (lf 869299194305118384) (lf 8855301942174068244526) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16175112393) (lf 107762877497376) (lf 16175112393) (lf 16175112393))) (node (node (lf 9961593105864873598982) (lf 12483387450) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12416524425) (lf 1080989264223535204) (lf 12416524425) (lf 12416524425)) (node (lf 1794253) (lf 7305703361494888349704) (lf 1794253) (lf 1794253)) (node (lf 8389566549) (lf 8191246184813662093372) (lf 8389566549) (lf 8389566549))) (node (node (lf 10330428900450345598996) (lf 954848892238331932) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33538661720085) (lf 12081004596) (lf 33538661720085) (lf 33538661720085)) (node (lf 46734814781461) (lf 114358605185036) (lf 46734814781461) (lf 46734814781461)) (lf 8389599329)) (node (node (lf 18144022421519) (lf 117660831809622) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738221977629) (lf 138553901154406) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664121374) (lf 96766955749396) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260709))) (node (node (node (lf 1543577607) (lf 3359079) (lf 1543577607) (lf 1543577607)) (node (lf 125905692565637) (lf 1035937878545055816) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940565910645915652) (lf 9371954905720602493000) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 893035) (lf 122056528871456) (lf 893035) (lf 893035))) (node (node (lf 14161207443) (lf 16107266160) (lf 14161207443) (lf 14161207443)) (node (lf 846773498580074636) (lf 1144046256076603504) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15906480325) (lf 114358336749576) (lf 15906480325) (lf 15906480325)) (node (lf 2039929) (lf 129755526299716) (lf 2039929) (lf 2039929))) (node (node (lf 12416393353) (lf 810734803673841694) (lf 12416393353) (lf 12416393353)) (node (lf 1564857) (lf 123156980039726) (lf 1564857) (lf 1564857)) (node (lf 14430134471) (lf 8191075022739054264334) (lf 14430134471) (lf 14430134471)) (lf 3326211)) (node (node (lf 122608365609119) (lf 1035935128356700206) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472885) (lf 1116987276057837596) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101321377) (lf 1212436) (lf 15101321377) (lf 15101321377)) (lf 3244337)))) (node (node (node (node (lf 286727) (lf 3277117) (lf 286727) (lf 286727)) (node (lf 10625612834976808796184) (lf 1080971125033140276) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523341871) (lf 9372062967922403770396) (lf 8523341871) (lf 8523341871)) (node (lf 15369789605) (lf 8191237158922709663770) (lf 15369789605) (lf 15369789605))) (node (node (lf 9740205152082650513412) (lf 3408249) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15503581351) (lf 1135023667417153620) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 76974940848136) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298226494919463764140) (lf 1343524) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136316053) (lf 954870333587488792) (lf 117110136316053) (lf 117110136316053)) (node (lf 855780697969049742) (lf 95667980976156) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 62128917192777) (lf 84671790792716) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727732019261) (lf 129756331606096) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 33537319477275) (lf 878297596123529256) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416622745) (lf 123158187999296) (lf 12416622745) (lf 12416622745)) (node (lf 16711950537) (lf 8707754993589701623822) (lf 16711950537) (lf 16711950537)) (lf 3326223))) (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (node (lf 864779649745649816) (lf 1116999922454822970) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362575905) (lf 1144009974407479342) (lf 4362575905) (lf 4362575905)) (node (lf 15503777959) (lf 7674584212968361459744) (lf 15503777959) (lf 15503777959))) (node (node (lf 17985404941) (lf 10470121500) (lf 17985404941) (lf 17985404941)) (node (lf 11342766245) (lf 1035951068926492768) (lf 11342766245) (lf 11342766245)) (node (lf 13490495625) (lf 8191047997842755108872) (lf 13490495625) (lf 13490495625)) (node (lf 2007267) (lf 8191291214212866113584) (lf 2007267) (lf 2007267))) (node (node (lf 14429642899) (lf 756690508633669660) (lf 14429642899) (lf 14429642899)) (node (lf 106114751766697) (lf 139648580960286) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728595) (lf 7305757406889440149516) (lf 1728595) (lf 1728595)) (lf 17114579134)) (node (node (lf 103914654638229) (lf 1080971124227833896) (lf 103914654638229) (lf 103914654638229)) (node (lf 138001528610971) (lf 123159664394326) (lf 138001528610971) (lf 138001528610971)) (node (lf 12765696389844703002650) (lf 7305631310497920057364) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3490077))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 10773132748219717271556) (lf 1116999922857476160) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 869298094524989600) (lf 9298167921729048674362) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16712081609) (lf 7674737335355692335136) (lf 16712081609) (lf 16712081609))) (node (node (lf 927837190347636870) (lf 13422911560) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 163834346553390) (lf 1135032463510175844) (lf 163834346553390) (lf 163834346553390)) (node (lf 1794255) (lf 7305757404690416893960) (lf 1794255) (lf 1794255)) (node (lf 7852433461) (lf 122058407919676) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893333) (lf 1008892087766876188) (lf 10268893333) (lf 10268893333)) (node (lf 11363716797751741415444) (lf 14228488276) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1531287650685190164) (lf 1146892) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 8389402689)) (node (node (lf 52228882915343) (lf 125357413204068) (lf 52228882915343) (lf 52228882915343)) (node (lf 11658900736126696767516) (lf 138555109113976) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 9371954918371161194702) (lf 107762072190996) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3408169))) (node (node (node (lf 4764852231) (lf 3506535) (lf 4764852231) (lf 4764852231)) (node (lf 8412490009117514285188) (lf 1117002671837872200) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670170696942895236) (lf 9372081013107238862932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16846266603) (lf 96768029491236) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801122323) (lf 16912572540) (lf 46732801122323) (lf 46732801122323)) (node (lf 1062952877763625100) (lf 1144050654123114616) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1695823) (lf 129751499767816) (lf 1695823) (lf 1695823)) (node (lf 2056315) (lf 129755526299716) (lf 2056315) (lf 2056315))) (node (node (lf 50031738740763) (lf 954849991749959710) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564823) (lf 136351119769646) (lf 1564823) (lf 1564823)) (node (lf 14430036119) (lf 90169483231246) (lf 14430036119) (lf 14430036119)) (lf 3547567)) (node (node (lf 122606218043535) (lf 1135002772938129454) (lf 122606218043535) (lf 122606218043535)) (node (lf 103915996946589) (lf 9150449837458353291292) (lf 103915996946589) (lf 103915996946589)) (node (lf 6913040483) (lf 7231844337501482516506) (lf 6913040483) (lf 6913040483)) (lf 3424565)))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 1106053) (lf 1106053)) (node (lf 10625756967207516225560) (lf 1135014320561684532) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575583) (lf 954857689606422558) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 8191246166121964421146) (lf 15906676901) (lf 15906676901))) (node (node (lf 756688309476966532) (lf 3506553) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 22542605918217) (lf 1008923977362178134) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512069) (lf 7305550239107557474312) (lf 13490512069) (lf 13490512069)) (node (lf 7584194609) (lf 103365904662576) (lf 7584194609) (lf 7584194609))) (node (node (lf 7822230220957885309074) (lf 1026904287253135384) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62125695688745) (lf 123155772080156) (lf 62125695688745) (lf 62125695688745)) (node (lf 1513271053890756686) (lf 7674566187574735667212) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139104664527037) (lf 129757271130206) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 18143888187405) (lf 878307491728326696) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 138551351017536) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867253227720) (lf 122055320911886) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3277077))) (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 1008911880453079192) (lf 900827140743299136) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691421873) (lf 954865387127341114) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504023721) (lf 7305703374689027883040) (lf 15504023721) (lf 15504023721))) (node (node (lf 918828891447050372) (lf 11275427880) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716705222821) (lf 1117015862219309152) (lf 101716705222821) (lf 101716705222821)) (node (lf 14027399305) (lf 87970057289736) (lf 14027399305) (lf 14027399305)) (node (lf 1859795) (lf 8707863098672456384560) (lf 1859795) (lf 1859795))) (node (node (lf 7895918115861830975622) (lf 878297595318222876) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864788446912544936) (lf 109962437656616) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6107619411) (lf 8191237151226128269324) (lf 6107619411) (lf 6107619411)) (lf 8523849793)) (node (node (lf 720662262378037388) (lf 1144006673658003496) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 137451571470490) (lf 125359358771296) (lf 137451571470490) (lf 137451571470490)) (node (lf 16846119067) (lf 6493992585651732906004) (lf 16846119067) (lf 16846119067)) (lf 3178785))) (node (node (node (lf 11074117765) (lf 3490139) (lf 11074117765) (lf 11074117765)) (node (lf 10773348927599102173188) (lf 1144021520621748288) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1614019) (lf 9371900858127027437632) (lf 1614019) (lf 1614019)) (node (lf 1117024664420122824) (lf 108862389141536) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1812111379) (lf 14362435670) (lf 1812111379) (lf 1812111379)) (node (lf 130304007577765) (lf 1080990367493259366) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925315) (lf 7674728314962298044424) (lf 1925315) (lf 1925315)) (node (lf 16712114357) (lf 7674737355146901635140) (lf 16712114357) (lf 16712114357))) (node (node (lf 88520954912905) (lf 1080949681804935196) (lf 88520954912905) (lf 88520954912905)) (node (lf 134702859460773) (lf 15436447846) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295802005) (lf 81373390077966) (lf 14295802005) (lf 14295802005)) (lf 7584096321)) (node (node (lf 88521357615255) (lf 136352529481848) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557187741) (lf 810742501127651352) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918370892693662) (lf 8191246162823429537812) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3195179))) (node (node (node (lf 13355786375) (lf 3244397) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 963886877818667092) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 9372026976508780085344) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1639378441600868458) (lf 107763145932836) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 46732801187861) (lf 878287699444989976) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 85772107743256) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 129751499767816) (lf 6375989319) (lf 6375989319)) (node (lf 8523833403) (lf 114362497499206) (lf 8523833403) (lf 8523833403))) (node (node (lf 10404369013426366930962) (lf 1026907585788018718) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4362543157) (lf 109963242962996) (lf 4362543157) (lf 4362543157)) (node (lf 14430150809) (lf 96766553096206) (lf 14430150809) (lf 14430150809)) (lf 3227913)) (node (node (lf 8191210140627843104918) (lf 900818890849321012) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808194401697948) (lf 8265105201110486532124) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8634112179769926238370) (lf 8191075029336124031002) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 123705863954589) (lf 900827140340645946) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325179) (lf 954857690277511208) (lf 17114325179) (lf 17114325179)) (node (lf 130307497435301) (lf 8707800036183045177370) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 900812294652502150) (lf 3416479) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 31338833158153) (lf 1080981571400237142) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614601) (lf 5903624711100845686792) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175177905) (lf 8191237171017337569328) (lf 16175177905) (lf 16175177905))) (node (node (lf 1237015) (lf 1080971123154092056) (lf 1237015) (lf 1237015)) (node (lf 1369155863667154990) (lf 138548935098396) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 132506252353741) (lf 6936714439023520940044) (lf 132506252353741) (lf 132506252353741)) (lf 1139548161054703804)) (node (node (lf 10478020867438799962132) (lf 954870334661230632) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 9150449853405299277976) (lf 131954818023496) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1117015867253129368) (lf 122055320911886) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3473689))) (node (node (node (lf 4630585349) (lf 3293521) (lf 4630585349) (lf 4630585349)) (node (lf 319523) (lf 1008911878976176192) (lf 319523) (lf 319523)) (node (lf 106115557171361) (lf 963886880033259604) (lf 106115557171361) (lf 106115557171361)) (node (lf 16711999689) (lf 103364830920736) (lf 16711999689) (lf 16711999689))) (node (node (lf 1215997190170861574) (lf 11678081070) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 11342749833) (lf 1144037459983581280) (lf 11342749833) (lf 11342749833)) (node (lf 876635) (lf 7305649318299359805448) (lf 876635) (lf 876635)) (node (lf 8121131109) (lf 107764756545596) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143619768329) (lf 878304192388087836) (lf 18143619768329) (lf 18143619768329)) (node (lf 1080969475564880040) (lf 136350717116456) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14295916691) (lf 108861046964236) (lf 14295916691) (lf 14295916691)) (lf 8523751521)) (node (node (lf 846764701413179532) (lf 107214464712756) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 68723839311931) (lf 139653010145376) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690001951) (lf 90169885884436) (lf 53332690001951) (lf 53332690001951)) (lf 3326241))) (node (node (node (lf 13221798021) (lf 3375461) (lf 13221798021) (lf 13221798021)) (node (lf 125905692598437) (lf 1008916277022687304) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 9298276011418640646208) (lf 1613893) (lf 1613893)) (node (lf 1117024664419893416) (lf 122056528871456) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 10134659219) (lf 15301959780) (lf 10134659219) (lf 10134659219)) (node (lf 103915460010125) (lf 1117024658312331376) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634058124478226382986) (lf 108860778528776) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16443547861) (lf 108864805060676) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416393365) (lf 1144000076588236828) (lf 12416393365) (lf 12416393365)) (node (lf 1098981675520925844) (lf 17047060606) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1540282755446358038) (lf 7231844330904412749838) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 3227907)) (node (node (lf 88521357582479) (lf 878300895061114926) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399599773) (lf 9371657643955939688476) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332689952801) (lf 8707800032884510294036) (lf 53332689952801) (lf 53332689952801)) (lf 3440943))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (node (lf 3154436103) (lf 1026937276360065108) (lf 3154436103) (lf 3154436103)) (node (lf 127008023044231) (lf 9372063014101892137072) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057823917) (lf 8191246171619522560036) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 83418980840616371454885892) (lf 783709907374686232) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3154436111) (lf 116558433779736) (lf 3154436111) (lf 3154436111)) (node (lf 14966989007) (lf 78074720927756) (lf 14966989007) (lf 14966989007)) (node (lf 16980598971) (lf 8707863110767084290118) (lf 16980598971) (lf 16980598971))) (node (node (lf 6862900449933387776138) (lf 1080971123556745246) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362543145) (lf 131953475846196) (lf 4362543145) (lf 4362543145)) (node (lf 16711868617) (lf 103363622961166) (lf 16711868617) (lf 16711868617)) (lf 3244301)) (node (node (lf 1318945) (lf 963869285632622644) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 9150593952646429409308) (lf 1564735) (lf 1564735)) (node (lf 55531981545509) (lf 96767358402586) (lf 55531981545509) (lf 55531981545509)) (lf 3506487))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 155653) (lf 155653)) (node (lf 53328528793625) (lf 1035926879670681652) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228341791) (lf 9298239962830412316700) (lf 4228341791) (lf 4228341791)) (node (lf 13134604257418382426148) (lf 8191201130125690634266) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 40134926082057) (lf 3539315) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745419427) (lf 1117009265149542484) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489704943750) (lf 7305541231908302716936) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9298240007368016167084) (lf 114360215797796) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 99516339658901) (lf 878307490654584856) (lf 99516339658901) (lf 99516339658901)) (node (lf 104465417232550) (lf 139648178307096) (lf 104465417232550) (lf 104465417232550)) (node (lf 999913480378695822) (lf 7305604284502109274124) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16846119099) (lf 1704016) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286173) (lf 1144021518340046878) (lf 1286173) (lf 1286173)) (node (lf 8120639513) (lf 131953878499386) (lf 8120639513) (lf 8120639513)) (node (lf 15101239449) (lf 7674737325460087685134) (lf 15101239449) (lf 15101239449)) (lf 3211535))) (node (node (node (lf 1204363) (lf 3211591) (lf 1204363) (lf 1204363)) (node (lf 123705863938201) (lf 1080966174479351866) (lf 123705863938201) (lf 123705863938201)) (node (lf 1581121) (lf 810743601981456430) (lf 1581121) (lf 1581121)) (node (lf 1612345298024710182) (lf 122056126218266) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 1155085) (lf 3309953) (lf 1155085) (lf 1155085)) (node (lf 10920724719606218129416) (lf 1144031962425442390) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027399365) (lf 7305604282303086018568) (lf 14027399365) (lf 14027399365)) (node (lf 811091) (lf 8707755012281399296048) (lf 811091) (lf 811091))) (node (node (lf 10671562903) (lf 1144021517937393688) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783081) (lf 123155906297886) (lf 106114751783081) (lf 106114751783081)) (node (lf 1080987069898670284) (lf 96766418878476) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 17114808542)) (node (node (lf 103914386186389) (lf 1026927928699289640) (lf 103914386186389) (lf 103914386186389)) (node (lf 11585104751533025091610) (lf 131955623329876) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6376087579) (lf 84672327663636) (lf 6376087579) (lf 6376087579)) (lf 3244315))) (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 1080969473014235200) (lf 1351717) (lf 1351717)) (node (lf 869299194305118368) (lf 9298167915131978907694) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175112361) (lf 8191237162221244547104) (lf 16175112361) (lf 16175112361))) (node (node (lf 96217938911367) (lf 13087752250) (lf 96217938911367) (lf 96217938911367)) (node (lf 6789194545579406164104) (lf 1080989267981631588) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925325) (lf 7674638242969750470664) (lf 1925325) (lf 1925325)) (node (lf 8389566517) (lf 8707755018878469062716) (lf 8389566517) (lf 8389566517))) (node (node (lf 10330428896601853558792) (lf 954870333855924252) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 64325524299813) (lf 12483657786) (lf 64325524299813) (lf 64325524299813)) (node (lf 1531287650685304900) (lf 114358605185036) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 8389599297)) (node (node (lf 34636831121423) (lf 123156846174304) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723839311925) (lf 136355548954736) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862871) (lf 7305757411287486660628) (lf 140202833862871) (lf 140202833862871)) (lf 3309861))) (node (node (node (lf 4764803079) (lf 3408231) (lf 4764803079) (lf 4764803079)) (node (lf 125906229436549) (lf 1080973871060746312) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172896167502018) (lf 9371954912317672259668) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876643) (lf 129753110380576) (lf 876643) (lf 876643))) (node (node (lf 945840594210685075) (lf 16107724912) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1062952877965025444) (lf 1144046259834699888) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13758931085) (lf 8707800026287440527368) (lf 13758931085) (lf 13758931085)) (node (lf 206716307144760) (lf 1605700) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 6789122479188201341064) (lf 878300893987373086) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515687) (lf 125356003328046) (lf 1515687) (lf 1515687)) (node (lf 14430134423) (lf 87970459942926) (lf 14430134423) (lf 14430134423)) (lf 3416479)) (node (node (lf 87421577519247) (lf 1080959577409585198) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557073053) (lf 1135001674567352348) (lf 106115557073053) (lf 106115557073053)) (node (lf 123710025113761) (lf 8707863083279293595668) (lf 123710025113761) (lf 123710025113761)) (lf 3309873)))) (node (node (node (node (lf 286739) (lf 3309885) (lf 286739) (lf 286739)) (node (lf 10625756950164884652056) (lf 1116991672963498036) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523341855) (lf 9372080982320913285148) (lf 8523341855) (lf 8523341855)) (node (lf 130307497681061) (lf 107762474844186) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 9740205152083657170950) (lf 3424633) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15503515783) (lf 1144030862913814612) (lf 15503515783) (lf 15503515783)) (node (lf 44535120453641) (lf 5460875831733246869512) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007367613317292) (lf 8707863092075386617892) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117110136348821) (lf 963853892469833752) (lf 117110136348821) (lf 117110136348821)) (node (lf 104465350049934) (lf 105563585773596) (lf 104465350049934) (lf 104465350049934)) (node (lf 12396716473473078771784) (lf 6936696424625011425292) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8389500989) (lf 129757271130206) (lf 8389500989) (lf 8389500989))) (node (node (lf 15944730714125) (lf 810740301231980584) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 125357211287616) (lf 16711622837) (lf 16711622837)) (node (lf 15101141145) (lf 108861181181966) (lf 15101141145) (lf 15101141145)) (lf 3178773))) (node (node (node (lf 1597587) (lf 3260747) (lf 1597587) (lf 1597587)) (node (lf 1008894837821505688) (lf 1144016569262653498) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362543137) (lf 837768498280611892) (lf 4362543137) (lf 4362543137)) (node (lf 127008761233574) (lf 90170691190816) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 147336437276676) (lf 13087506460) (lf 147336437276676) (lf 147336437276676)) (node (lf 97318121824393) (lf 1035951072684589152) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490495625) (lf 84671522357256) (lf 13490495625) (lf 13490495625)) (node (lf 2007251) (lf 122057602613296) (lf 2007251) (lf 2007251))) (node (node (lf 10671546503) (lf 94568470110236) (lf 10671546503) (lf 10671546503)) (node (lf 132503030833321) (lf 11544100904) (lf 132503030833321) (lf 132503030833321)) (node (lf 5839167571) (lf 103363488743436) (lf 5839167571) (lf 5839167571)) (lf 8523849849)) (node (node (lf 103914654638221) (lf 1116999921246863400) (lf 103914654638221) (lf 103914654638221)) (node (lf 104466222637210) (lf 131955757547606) (lf 104466222637210) (lf 104466222637210)) (node (lf 16846151899) (lf 7674566191972782178324) (lf 16846151899) (lf 16846151899)) (lf 3359007))) (node (node (node (lf 11074084997) (lf 3473751) (lf 11074084997) (lf 11074084997)) (node (lf 10773348927599102173218) (lf 1135012668542779456) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 565315) (lf 8265042170506912530496) (lf 565315) (lf 565315)) (node (lf 16712081577) (lf 108862389141536) (lf 16712081577) (lf 16712081577))) (node (node (lf 927837191354310794) (lf 13423370312) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 163834346553378) (lf 1144039659006836836) (lf 163834346553378) (lf 163834346553378)) (node (lf 1925327) (lf 103363220307976) (lf 1925327) (lf 1925327)) (node (lf 16980582645) (lf 129754989428796) (lf 16980582645) (lf 16980582645))) (node (node (lf 88520954929289) (lf 1008913529384468508) (lf 88520954929289) (lf 88520954929289)) (node (lf 103916265447589) (lf 14362706006) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916741) (lf 122055186694156) (lf 14295916741) (lf 14295916741)) (lf 8121098337)) (node (node (lf 52228882882575) (lf 126456924831846) (lf 52228882882575) (lf 52228882882575)) (node (lf 11658900736126696718364) (lf 139654620758136) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8265145767599913156766) (lf 8191237155624174780436) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3457321))) (node (node (node (lf 9597689991) (lf 3539303) (lf 9597689991) (lf 9597689991)) (node (lf 8412526037914533249156) (lf 1135017070347386952) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 9371972933313251541088) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941613) (lf 96768029491236) (lf 1941613) (lf 1941613))) (node (node (lf 29139004497941) (lf 16913031292) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488437388) (lf 1144050657881211000) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465223) (lf 1114120) (lf 5436465223) (lf 5436465223)) (node (lf 8523849851) (lf 114362497499206) (lf 8523849851) (lf 8523849851))) (node (node (lf 50031738707987) (lf 954870333990141982) (lf 50031738707987) (lf 50031738707987)) (node (lf 1368215) (lf 138550143057966) (lf 1368215) (lf 1368215)) (node (lf 999917328870719638) (lf 8707601871202370748430) (lf 999917328870719638) (lf 999917328870719638)) (lf 3383707)) (node (node (lf 122608365592719) (lf 1135014320159031342) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905971885) (lf 9371810766343270563868) (lf 139100905971885) (lf 139100905971885)) (node (lf 7181475939) (lf 7305631313796454940698) (lf 7181475939) (lf 7181475939)) (lf 3473717)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 10625756967207516209176) (lf 1144013270727770164) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114341567) (lf 1026915283644481566) (lf 17114341567) (lf 17114341567)) (node (lf 16443547845) (lf 8707755000186771390490) (lf 16443547845) (lf 16443547845))) (node (node (lf 900803497552822404) (lf 3539321) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26940786663433) (lf 1026938372113596502) (lf 26940786663433) (lf 26940786663433)) (node (lf 110514274869385) (lf 78074452492296) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722499121) (lf 7305793455477668479024) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7822230218758660702340) (lf 1026927927625547800) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446959) (lf 125354795368476) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271053890756680) (lf 87970325725196) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 139105000128748)) (node (node (lf 33537319477269) (lf 900812293779554344) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416524441) (lf 139650862661696) (lf 12416524441) (lf 12416524441)) (node (lf 1008923978503880856) (lf 129751902421006) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3375385))) (node (node (node (lf 872488965) (lf 3211601) (lf 872488965) (lf 872488965)) (node (lf 1008911880453062808) (lf 954868683447631936) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115691421857) (lf 900825490133680192) (lf 106115691421857) (lf 106115691421857)) (node (lf 16712081639) (lf 96767761055776) (lf 16712081639) (lf 16712081639))) (node (node (lf 918828892453707914) (lf 13087604776) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 97318121808009) (lf 1117015865977405536) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646729) (lf 8191075019440519381000) (lf 1646729) (lf 1646729)) (node (lf 137455329886418) (lf 122057602613296) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 1253401) (lf 810733704162213916) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497320616) (lf 116559507521576) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6107586579) (lf 8707745985290935238668) (lf 6107586579) (lf 6107586579)) (lf 8523817073)) (node (node (lf 846764701413228692) (lf 1144021519011135528) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 137451705688218) (lf 131956428636256) (lf 137451705688218) (lf 137451705688218)) (node (lf 1126021967331868826) (lf 6936714443421567451156) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3211553))) (node (node (node (lf 13221601413) (lf 3162463) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499043) (lf 954873081494143048) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630403) (lf 9150666030031676768320) (lf 1630403) (lf 1630403)) (node (lf 1117024664420122792) (lf 114359947362336) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 5570207763) (lf 14362894422) (lf 5570207763) (lf 5570207763)) (node (lf 103915728511117) (lf 1135033563021803622) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925339) (lf 107761266884616) (lf 1925339) (lf 1925339)) (node (lf 16980549861) (lf 108864805060676) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780629) (lf 1116978478823964700) (lf 10805780629) (lf 10805780629)) (node (lf 134702859460757) (lf 16107536496) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098995421161226388) (lf 8191020979543525720078) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 14167666970339222224960)) (node (node (lf 88521357615247) (lf 138550008963196) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472891) (lf 7895918118056491204636) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371950412022486253726) (lf 8707754996888236507156) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3244331))) (node (node (node (lf 10134610055) (lf 3260781) (lf 10134610055) (lf 10134610055)) (node (lf 3154452519) (lf 963886881576763476) (lf 3154452519) (lf 3154452519)) (node (lf 98531217785703672605851654) (lf 9372063005305799114848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639378441399517284) (lf 8707745998485074772004) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 83417800140907063963435012) (lf 711652313336627224) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719375) (lf 92369177608216) (lf 3288719375) (lf 3288719375)) (node (lf 5302181903) (lf 7305550241306580729868) (lf 5302181903) (lf 5302181903)) (node (lf 17114833147) (lf 122059079008326) (lf 17114833147) (lf 17114833147))) (node (node (lf 10404369013426501148690) (lf 1026927928028200990) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 3825639465) (lf 116560312827956) (lf 3825639465) (lf 3825639465)) (node (lf 15101255881) (lf 8707655914397899292686) (lf 15101255881) (lf 15101255881)) (lf 3326217)) (node (node (lf 8191210140627843104910) (lf 900827139937992756) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808194401632412) (lf 9150548916650155622428) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876069) (lf 6936714446720102334490) (lf 1876069) (lf 1876069)) (lf 3408183)))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 1138823) (lf 1138823)) (node (lf 106113677910169) (lf 963872584167505978) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819226783) (lf 1008900885806055464) (lf 12819226783) (lf 12819226783)) (node (lf 134705543946405) (lf 114359544709146) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 900812294652502148) (lf 3441021) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 31339370061833) (lf 1117010364661170262) (lf 31339370061833) (lf 31339370061833)) (node (lf 1646791) (lf 7305577260705321746440) (lf 1646791) (lf 1646791)) (node (lf 132507057660081) (lf 8707746005082144538672) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2080579607) (lf 1116976279800709144) (lf 2080579607) (lf 2080579607)) (node (lf 1369155863667154984) (lf 139648446742556) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 132506252353737) (lf 7305649320498383061004) (lf 132506252353737) (lf 132506252353737)) (lf 139104597409980)) (node (node (lf 88521223397525) (lf 963862688562855976) (lf 88521223397525) (lf 88521223397525)) (node (lf 1531963) (lf 136352864600136) (lf 1531963) (lf 1531963)) (node (lf 1117015867118911640) (lf 129751902421006) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3490073))) (node (node (node (lf 1409392645) (lf 3342673) (lf 1409392645) (lf 1409392645)) (node (lf 811043) (lf 1008913531800387648) (lf 811043) (lf 811043)) (node (lf 106115557105825) (lf 1117009267364134996) (lf 106115557105825) (lf 106115557105825)) (node (lf 16711999657) (lf 8191201133424225517600) (lf 16711999657) (lf 16711999657))) (node (node (lf 1216014782356905990) (lf 13087653934) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 101716705222793) (lf 1144037463741677664) (lf 101716705222793) (lf 101716705222793)) (node (lf 1486246157188972610) (lf 90169080578056) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8121131093) (lf 107764756545596) (lf 8121131093) (lf 8121131093))) (node (node (lf 18143619751945) (lf 864776899690758172) (lf 18143619751945) (lf 18143619751945)) (node (lf 1080969475564863656) (lf 138549740404776) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14430134419) (lf 8191246158425383026700) (lf 14430134419) (lf 14430134419)) (lf 8523751489)) (node (node (lf 1302559) (lf 105564660129856) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 131956697071716) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701855) (lf 8191093040436098662420) (lf 69825498701855) (lf 69825498701855)) (lf 3178789))) (node (node (node (lf 7231862348606289805445) (lf 3391845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517145063557) (lf 1008916280780783688) (lf 99517145063557) (lf 99517145063557)) (node (lf 55531042054213) (lf 9372062987713613070400) (lf 55531042054213) (lf 55531042054213)) (node (lf 1117024664285675688) (lf 129753110380576) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 10403094675) (lf 15302418532) (lf 10403094675) (lf 10403094675)) (node (lf 130304812884133) (lf 1117024662070427760) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027432133) (lf 8191246156226359771144) (lf 14027432133) (lf 14027432133)) (node (lf 16443547829) (lf 114362363281476) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715631349897) (lf 756691608145297438) (lf 101715631349897) (lf 101715631349897)) (node (lf 1098979476296204436) (lf 98967723868206) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1540278906820018198) (lf 7305631307199385174030) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3252619)) (node (node (lf 122606352326807) (lf 864786795295408174) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021037) (lf 774711505353768988) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338081) (lf 114359142055956) (lf 6510338081) (lf 6510338081)) (lf 3522863))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 6912598055) (lf 1035944471856726100) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489772093634) (lf 9372081028500401651824) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104396091565) (lf 8707755005684329529380) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 83418980840616371656237060) (lf 878297595049787416) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4228243471) (lf 123155503644696) (lf 4228243471) (lf 4228243471)) (node (lf 14027448463) (lf 7231790286609372577804) (lf 14027448463) (lf 14027448463)) (node (lf 17114816747) (lf 122059079008326) (lf 17114816747) (lf 17114816747))) (node (node (lf 8043492070650799079562) (lf 1116979578335592478) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543129) (lf 138550545711156) (lf 4362543129) (lf 4362543129)) (node (lf 14430052505) (lf 7305793436785970806798) (lf 14430052505) (lf 14430052505)) (lf 3260685)) (node (node (lf 18144022470681) (lf 1008905281906409524) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592315) (lf 9298167905236374257692) (lf 4362592315) (lf 4362592315)) (node (lf 64328745918533) (lf 96767358402586) (lf 64328745918533) (lf 64328745918533)) (lf 3522871))))) (node (node (node (node (node (lf 286725) (lf 3178813) (lf 286725) (lf 286725)) (node (lf 35736342732825) (lf 1035935128759353396) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341883) (lf 9372026939125384740892) (lf 8523341883) (lf 8523341883)) (node (lf 15906676963) (lf 7305793443383040573466) (lf 15906676963) (lf 15906676963))) (node (node (lf 9740061028098481635332) (lf 3252619) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15503515811) (lf 1117009268907638868) (lf 15503515811) (lf 15503515811)) (node (lf 1646665) (lf 7674476113383164837896) (lf 1646665) (lf 1646665)) (node (lf 8855504637150434525356) (lf 122056797306916) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108525703317) (lf 900803497686532120) (lf 117108525703317) (lf 117108525703317)) (node (lf 96768768655502) (lf 92369446043676) (lf 96768768655502) (lf 96768768655502)) (node (lf 1712209) (lf 7674539165976971395084) (lf 1712209) (lf 1712209)) (node (lf 9372081034554964132026) (lf 8707863116264642429008) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 18143888236565) (lf 107213927809064) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526453) (lf 138550948364346) (lf 12953526453) (lf 12953526453)) (node (lf 16711852233) (lf 108861181181966) (lf 16711852233) (lf 16711852233)) (lf 3244303))) (node (node (node (lf 1335435) (lf 3227975) (lf 1335435) (lf 1335435)) (node (lf 123708011454621) (lf 1080971125435793466) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738221944865) (lf 1008901985586118702) (lf 35738221944865) (lf 35738221944865)) (node (lf 196819494158374) (lf 129752707727386) (lf 196819494158374) (lf 196819494158374))) (node (node (lf 147336437276676) (lf 10201686040) (lf 147336437276676) (lf 147336437276676)) (node (lf 97318121824421) (lf 1144031966183538774) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455598217) (lf 7674539163777948139528) (lf 114912455598217) (lf 114912455598217)) (node (lf 1666398940121808978) (lf 108863462883376) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 10268893319) (lf 711654512359882780) (lf 10268893319) (lf 10268893319)) (node (lf 132503030849705) (lf 131951999451166) (lf 132503030849705) (lf 132503030849705)) (node (lf 1080987069898670280) (lf 8707655913298387664908) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 17114808510)) (node (node (lf 103914386186381) (lf 1035935127954047016) (lf 103914386186381) (lf 103914386186381)) (node (lf 105016045559963) (lf 138552693194836) (lf 105016045559963) (lf 105016045559963)) (node (lf 6107586587) (lf 84672327663636) (lf 6107586587) (lf 6107586587)) (lf 3277083))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 55528088969251) (lf 1080971125838446656) (lf 55528088969251) (lf 55528088969251)) (node (lf 869299194305052832) (lf 8855301945472603127860) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16711983305) (lf 8707745996286051516448) (lf 16711983305) (lf 16711983305))) (node (node (lf 783713206178758790) (lf 12886040640) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 163831125229602) (lf 1117018061242564708) (lf 163831125229602) (lf 163831125229602)) (node (lf 1679499) (lf 96766150443016) (lf 1679499) (lf 1679499)) (node (lf 7852564565) (lf 108864268189756) (lf 7852564565) (lf 7852564565))) (node (node (lf 10330428900450345598984) (lf 963856091493089308) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11363716799950966136868) (lf 12886310976) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1531287650685304852) (lf 122055186694156) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 8389533793)) (node (node (lf 52229017165839) (lf 123158389948512) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723839311901) (lf 138554572243056) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862815) (lf 103364025614356) (lf 140202833862815) (lf 140202833862815)) (lf 3326245))) (node (node (node (lf 1543626759) (lf 3424615) (lf 1543626759) (lf 1543626759)) (node (lf 6641602578041397330052) (lf 1080973874818842696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7822338331541218279556) (lf 9298239993616737894484) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1007723) (lf 7231916400593078714404) (lf 1007723) (lf 1007723))) (node (node (lf 1220629) (lf 16644137080) (lf 1220629) (lf 1220629)) (node (lf 1062946280693858444) (lf 1135043454868357240) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15906480269) (lf 114358336749576) (lf 15906480269) (lf 15906480269)) (node (lf 2040053) (lf 8707863109667572662340) (lf 2040053) (lf 2040053))) (node (node (lf 1269787) (lf 864777999202385950) (lf 1269787) (lf 1269787)) (node (lf 1515671) (lf 126455514972206) (lf 1515671) (lf 1515671)) (node (lf 14967038151) (lf 7231862345302922264590) (lf 14967038151) (lf 14967038151)) (lf 3482023)) (node (node (lf 105014032031887) (lf 1080971124630487086) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472877) (lf 1144008873822109724) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101206689) (lf 122055723565076) (lf 15101206689) (lf 15101206689)) (lf 3375413)))) (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (node (lf 87046201075363972919820312) (lf 1116999922052169780) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12953575611) (lf 783720903766032414) (lf 12953575611) (lf 12953575611)) (node (lf 125909316706469) (lf 7674737332057157451802) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9740205152083657170948) (lf 3449251) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8486285992611741450374) (lf 1144030866671910996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120437257) (lf 5903597689503081414664) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974385) (lf 122056797306916) (lf 1974385) (lf 1974385))) (node (node (lf 6641530511650192507012) (lf 1008889888743620632) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 109961632350236) (lf 1450033) (lf 1450033)) (node (lf 1513262256791076936) (lf 7231844329804901122060) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 14020088513050675347516) (lf 1818718) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537051025429) (lf 837761898996252712) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953526441) (lf 131954281152576) (lf 12953526441) (lf 12953526441)) (node (lf 16711950489) (lf 114358739402766) (lf 16711950489) (lf 16711950489)) (lf 3195157))) (node (node (node (lf 1597603) (lf 3293515) (lf 1597603) (lf 1597603)) (node (lf 8265006124671624773784) (lf 1144021520219095098) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362477601) (lf 1008905284121002036) (lf 4362477601) (lf 4362477601)) (node (lf 16175128805) (lf 90170691190816) (lf 16175128805) (lf 16175128805))) (node (node (lf 774704907278172292) (lf 10604339230) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879653543) (lf 1080987065200279648) (lf 11879653543) (lf 11879653543)) (node (lf 1712329) (lf 7305631303900850290696) (lf 1712329) (lf 1712329)) (node (lf 2056419) (lf 129754184122416) (lf 2056419) (lf 2056419))) (node (node (lf 14429708439) (lf 107213927710748) (lf 14429708439) (lf 14429708439)) (node (lf 132504104607917) (lf 95668786282536) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107603027) (lf 103363488743436) (lf 6107603027) (lf 6107603027)) (lf 8523849841)) (node (node (lf 103914386137229) (lf 1134999474403246120) (lf 103914386137229) (lf 103914386137229)) (node (lf 137451705696443) (lf 138552827412566) (lf 137451705696443) (lf 137451705696443)) (node (lf 14967070875) (lf 87970862596116) (lf 14967070875) (lf 14967070875)) (lf 3440927))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (node (lf 10773348921001831055364) (lf 1135014321366990912) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 581699) (lf 8855392024062220468288) (lf 581699) (lf 581699)) (node (lf 16174882985) (lf 8191246169420499304480) (lf 16174882985) (lf 16174882985))) (node (node (lf 7600842271574514024582) (lf 14228217940) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103915728511141) (lf 1144039662764933220) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695883) (lf 103363220307976) (lf 1695883) (lf 1695883)) (node (lf 16712114405) (lf 1540156) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805780631) (lf 1026906486276390940) (lf 10805780631) (lf 10805780631)) (node (lf 101716973625493) (lf 15033794656) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916693) (lf 129751768203276) (lf 14295916693) (lf 14295916693)) (lf 8121098305)) (node (node (lf 86441664369572614550798358) (lf 131952939196528) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115557187765) (lf 139654889193596) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194654) (lf 107762072190996) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3522857))) (node (node (node (lf 10134560903) (lf 3178861) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 1144024265844047944) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 9150666047623862812768) (lf 1630279) (lf 1630279)) (node (lf 68727060930661) (lf 103365099356196) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 46731190542357) (lf 17046790270) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 1144052853146370172) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 8707863076682223829000) (lf 6376005711) (lf 6376005711)) (node (lf 8389615707) (lf 8191291226307494019142) (lf 8389615707) (lf 8389615707))) (node (node (lf 10404368998033204142098) (lf 963857191004717086) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 104465954029718) (lf 102266661453876) (lf 104465954029718) (lf 104465954029718)) (node (lf 15101255893) (lf 90169483231246) (lf 15101255893) (lf 15101255893)) (lf 3178761)) (node (node (lf 7010483411371519295630) (lf 1144021519413788718) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100905971869) (lf 7896107269240841109532) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023779) (lf 7674566195271317061658) (lf 15504023779) (lf 15504023779)) (lf 3506485)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 88521357631641) (lf 1144021519816441908) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325103) (lf 1035922482899238942) (lf 12819325103) (lf 12819325103)) (node (lf 16443547813) (lf 108861986488346) (lf 16443547813) (lf 16443547813))) (node (node (lf 900812293645844612) (lf 3187075) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 31339370061861) (lf 1026938375871692886) (lf 31339370061861) (lf 31339370061861)) (node (lf 14027399367) (lf 8190993954647226564616) (lf 14027399367) (lf 14027399367)) (node (lf 7583965233) (lf 7674728336952530599984) (lf 7583965233) (lf 7583965233))) (node (node (lf 7822230220957683957892) (lf 1035911486507892760) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446953) (lf 131951865233436) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085556937) (lf 87970325725196) (lf 123709085556937) (lf 123709085556937)) (lf 139105000128700)) (node (node (lf 33537319477261) (lf 900827139132686376) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622825) (lf 117661166649416) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867253227672) (lf 1163278) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3408153))) (node (node (node (lf 1409359877) (lf 3244369) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 954870336271843392) (lf 1335331) (lf 1335331)) (node (lf 106115691323553) (lf 1008911881190768704) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175128777) (lf 96767761055776) (lf 16175128777) (lf 16175128777))) (node (node (lf 7527046286980775231620) (lf 1409163) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879653541) (lf 1135030260728823904) (lf 11879653541) (lf 11879653541)) (node (lf 745551) (lf 8707583853505326350344) (lf 745551) (lf 745551)) (node (lf 2007157) (lf 129754184122416) (lf 2007157) (lf 2007157))) (node (node (lf 18143619768341) (lf 878300893853155356) (lf 18143619768341) (lf 18143619768341)) (node (lf 1080961229026328744) (lf 125355600674856) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430150867) (lf 107761535320076) (lf 14430150867) (lf 14430150867)) (lf 8523817057)) (node (node (lf 846764701413228684) (lf 107214062059566) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1548349) (lf 136354475212896) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 7231862348601457147924) (lf 1826911) (lf 1826911)) (lf 3277089))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436579) (lf 954873085252239432) (lf 125906229436579) (lf 125906229436579)) (node (lf 1728707) (lf 9298239982621621616704) (lf 1728707) (lf 1728707)) (node (lf 1080990369708572840) (lf 8707800039481580060704) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 1812127763) (lf 15033524320) (lf 1812127763) (lf 1812127763)) (node (lf 130304812916909) (lf 1144040758518464614) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794187) (lf 8191237149027105013768) (lf 1794187) (lf 1794187)) (node (lf 16980549845) (lf 8191246189211708604484) (lf 16980549845) (lf 16980549845))) (node (node (lf 101715094446217) (lf 1116999920441557020) (lf 101715094446217) (lf 101715094446217)) (node (lf 846777897163456660) (lf 16644407416) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1761367) (lf 81373390077966) (lf 1761367) (lf 1761367)) (lf 3162371)) (node (node (lf 105014166282395) (lf 139649520590974) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399665325) (lf 8264852999531353325596) (lf 103916399665325) (lf 103916399665325)) (node (lf 1843297) (lf 108861583835156) (lf 1843297) (lf 1843297)) (lf 3309867))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (node (lf 6912548903) (lf 1008922877850550356) (lf 6912548903) (lf 6912548903)) (node (lf 98531217821735768159698950) (lf 9372081019704308629600) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441600868452) (lf 107763145932836) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 83418980732527781374738436) (lf 756688309610414104) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 26941189316623) (lf 11543969816) (lf 26941189316623) (lf 26941189316623)) (node (lf 6375989263) (lf 78074720927756) (lf 6375989263) (lf 6375989263)) (node (lf 16980599019) (lf 129755660517446) (lf 16980599019) (lf 16980599019))) (node (node (lf 87421711769747) (lf 1035914785042776094) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825639449) (lf 123157382692916) (lf 3825639449) (lf 3825639449)) (node (lf 16711950551) (lf 96766553096206) (lf 16711950551) (lf 16711950551)) (lf 3178765)) (node (node (lf 8191210140627843072142) (lf 954862086377865268) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298010295745849426076) (lf 9371909845535072895004) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 59930162520133) (lf 90170288537626) (lf 59930162520133) (lf 59930162520133)) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1204359) (lf 1204359)) (node (lf 123705863954585) (lf 1008908580441292858) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325167) (lf 7896044225443127574568) (lf 17114325167) (lf 17114325167)) (node (lf 9003074083391570215076) (lf 122056126218266) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155211) (lf 3383707) (lf 1155211) (lf 1155211)) (node (lf 10920724719606218145828) (lf 1117010368419266646) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 13490512009) (lf 81372987424776) (lf 13490512009) (lf 13490512009)) (node (lf 16174948529) (lf 107763951239216) (lf 16174948529) (lf 16174948529))) (node (node (lf 5838675991) (lf 1116999920173121560) (lf 5838675991) (lf 5838675991)) (node (lf 97318524526761) (lf 11544018974) (lf 97318524526761) (lf 97318524526761)) (node (lf 8855446076609906966728) (lf 90169349013516) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2089087)) (node (node (lf 88521223397517) (lf 1008898684836642856) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638710399003) (lf 138551887888456) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 5903651739295679725588) (lf 1794139) (lf 1794139)) (lf 3522841))) (node (node (node (lf 2483134469) (lf 3375445) (lf 2483134469) (lf 2483134469)) (node (lf 11208532131) (lf 1026926277485690944) (lf 11208532131) (lf 11208532131)) (node (lf 106115288670369) (lf 1144030865128407124) (lf 106115288670369) (lf 106115288670369)) (node (lf 15503794345) (lf 103364830920736) (lf 15503794345) (lf 15503794345))) (node (node (lf 1216014783430647814) (lf 12080734260) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12416589993) (lf 1035953267949748324) (lf 12416589993) (lf 12416589993)) (node (lf 1695949) (lf 90169080578056) (lf 1695949) (lf 1695949)) (node (lf 8121131061) (lf 7674737350748855124028) (lf 8121131061) (lf 8121131061))) (node (node (lf 31337759285257) (lf 900805696709787676) (lf 31337759285257) (lf 31337759285257)) (node (lf 1482805) (lf 139649252048936) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 8707754992490189996044) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8523620417)) (node (node (lf 18144022454287) (lf 109964250415176) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860085) (lf 138553766936676) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418591) (lf 7674638249566820237332) (lf 69825364418591) (lf 69825364418591)) (lf 3195173))) (node (node (node (lf 1105927) (lf 3457381) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 1026930675532202056) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953868501719538221060) (lf 9372081002112122585152) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1925227) (lf 1310752) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 15436177510) (lf 14161191059) (lf 14161191059)) (node (lf 130303739076749) (lf 1135039056821846128) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906513101) (lf 8707754990291166740488) (lf 15906513101) (lf 15906513101)) (node (lf 16443416757) (lf 114362363281476) (lf 16443416757) (lf 16443416757))) (node (node (lf 10805780617) (lf 107213927727134) (lf 10805780617) (lf 10805780617)) (node (lf 1098981675319459988) (lf 105564793733166) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1540282755446259734) (lf 7674566188674247294990) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 3293443)) (node (node (lf 105014166282383) (lf 878307492130979886) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557138605) (lf 900814493943660572) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510223393) (lf 122055723565076) (lf 6510223393) (lf 6510223393)) (lf 3178801))) (node (node (node (lf 7305658333200028598407) (lf 3359091) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745435815) (lf 1035944475614822484) (lf 11745435815) (lf 11745435815)) (node (lf 7896134315035445444742) (lf 9372081032898448162936) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104127590573) (lf 108862657576996) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516071190675) (lf 810731505138958360) (lf 99516071190675) (lf 99516071190675)) (node (lf 11142112670088899641358) (lf 131951596797976) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14966972615) (lf 7305577262904345001996) (lf 14966972615) (lf 14966972615)) (node (lf 17114816731) (lf 129755660517446) (lf 17114816731) (lf 17114816731))) (node (node (lf 8043618172539944263818) (lf 1116999920575774750) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120705081) (lf 139650057355316) (lf 8120705081) (lf 8120705081)) (node (lf 16711868569) (lf 107761669537806) (lf 16711868569) (lf 16711868569)) (lf 3293453)) (node (node (lf 35736342749213) (lf 1008913530995081268) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592303) (lf 9371954881531346681884) (lf 4362592303) (lf 4362592303)) (node (lf 59930162274341) (lf 7231970438291049119770) (lf 59930162274341) (lf 59930162274341)) (lf 3359035))))) (node (node (node (node (node (lf 155655) (lf 3195197) (lf 155655) (lf 155655)) (node (lf 53328528777241) (lf 1080962875944468532) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228243487) (lf 9298275991627431346204) (lf 4228243487) (lf 4228243487)) (node (lf 15369789637) (lf 107762474844186) (lf 15369789637) (lf 15369789637))) (node (node (lf 9740205143286557491204) (lf 3375481) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745419399) (lf 1135023663659057236) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453701) (lf 76974940848136) (lf 44535120453701) (lf 44535120453701)) (node (lf 9298240007368015970476) (lf 129753378816036) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 99516071190661) (lf 900827138058944536) (lf 99516071190661) (lf 99516071190661)) (node (lf 104465417232526) (lf 11544002588) (lf 104465417232526) (lf 104465417232526)) (node (lf 53331750412361) (lf 84671790792716) (lf 53331750412361) (lf 53331750412361)) (node (lf 2072701) (lf 122059750096976) (lf 2072701) (lf 2072701))) (node (node (lf 18143888236557) (lf 783718703467708456) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622761) (lf 109964048269376) (lf 12416622761) (lf 12416622761)) (node (lf 16711852185) (lf 8191246159524894654478) (lf 16711852185) (lf 16711852185)) (lf 3260687))) (node (node (node (lf 1597579) (lf 3162443) (lf 1597579) (lf 1597579)) (node (lf 123708011454617) (lf 1116994971498381370) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362575921) (lf 1116988376643207214) (lf 4362575921) (lf 4362575921)) (node (lf 15504007367) (lf 7231862355198526914592) (lf 15504007367) (lf 15504007367))) (node (node (lf 17985282052) (lf 13087473688) (lf 17985282052) (lf 17985282052)) (node (lf 92919941079177) (lf 1026943873429831776) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646789) (lf 84671522357256) (lf 1646789) (lf 1646789)) (node (lf 2056437) (lf 114361021104176) (lf 2056437) (lf 2056437))) (node (node (lf 10671546515) (lf 878288799225069596) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607919) (lf 138549069316126) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069898653896) (lf 96766418878476) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 140204511576254)) (node (node (lf 88521223348365) (lf 1080956278874701864) (lf 88521223348365) (lf 88521223348365)) (node (lf 138001394393243) (lf 139652204838996) (lf 138001394393243) (lf 138001394393243)) (node (lf 8255135771) (lf 7231844334202947633172) (lf 8255135771) (lf 8255135771)) (lf 3293467))) (node (node (node (lf 9463472261) (lf 3408215) (lf 9463472261) (lf 9463472261)) (node (lf 55528894308389) (lf 1116998270033264704) (lf 55528894308389) (lf 55528894308389)) (node (lf 869299194036617376) (lf 8855301948771138011194) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16711983273) (lf 107762877497376) (lf 16711983273) (lf 16711983273))) (node (node (lf 927828394254614662) (lf 13087801408) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 163834346455074) (lf 1117018065000661092) (lf 163834346455074) (lf 163834346455074)) (node (lf 1695939) (lf 96766150443016) (lf 1695939) (lf 1695939)) (node (lf 7852564533) (lf 114361826410556) (lf 7852564533) (lf 7852564533))) (node (node (lf 10330428900450345582600) (lf 963877533110681628) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11363716799950966136852) (lf 13423181896) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 12544308434414017740820) (lf 129751768203276) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8389533761)) (node (node (lf 17044242358287) (lf 125355869429860) (lf 17044242358287) (lf 17044242358287)) (node (lf 11658630518499585720348) (lf 139654083887216) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 140202699579551) (lf 8191201126827155750932) (lf 140202699579551) (lf 140202699579551)) (lf 3375401))) (node (node (node (lf 2617368583) (lf 3457383) (lf 2617368583) (lf 2617368583)) (node (lf 8412526040113757855906) (lf 1117002668079775816) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412634141899923931268) (lf 9372026969911710318676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726115) (lf 7674638258362913259556) (lf 15906726115) (lf 15906726115))) (node (node (lf 46730922074131) (lf 16644595832) (lf 46730922074131) (lf 46730922074131)) (node (lf 1062952877965025420) (lf 1135043458626453624) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1062963875027648652) (lf 122054918258696) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2039993) (lf 122058944790596) (lf 2039993) (lf 2039993))) (node (node (lf 32437673631771) (lf 900806796221415454) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564839) (lf 131953073193006) (lf 1564839) (lf 1564839)) (node (lf 14967038103) (lf 7305649321597894688782) (lf 14967038103) (lf 14967038103)) (lf 3514795)) (node (node (lf 122606218076303) (lf 1116999921649516590) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472861) (lf 8265006121918684200988) (lf 139101174472861) (lf 139101174472861)) (node (lf 123709957996704) (lf 129752305074196) (lf 123709957996704) (lf 123709957996704)) (lf 3391797)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375425) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10625756967207516225564) (lf 1135006071473012788) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575599) (lf 810742501530304542) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 108861986488346) (lf 15906676933) (lf 15906676933))) (node (node (lf 92919001325701) (lf 3473785) (lf 92919001325701) (lf 92919001325701)) (node (lf 1384489) (lf 1008923973604081750) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 7231763262812585050120) (lf 13490512069) (lf 13490512069)) (node (lf 7584194641) (lf 129753378816036) (lf 7584194641) (lf 7584194641))) (node (node (lf 7822122132367603810436) (lf 1008913529116033048) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622121) (lf 116558702215196) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513271052884099144) (lf 7305631306099873546252) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 139105067180221) (lf 1933420) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33537051025421) (lf 864783496760524840) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526425) (lf 136352327729216) (lf 12953526425) (lf 12953526425)) (node (lf 16711753881) (lf 114358739402766) (lf 16711753881) (lf 16711753881)) (lf 3227925))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1008911880453079196) (lf 900825487919087680) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 96716463925156082222497824) (lf 1116991675178090548) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16711999717) (lf 7231916398394055458848) (lf 16711999717) (lf 16711999717))) (node (node (lf 918820095354028164) (lf 13087522846) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11342766217) (lf 1080987068958376032) (lf 11342766217) (lf 11342766217)) (node (lf 14027399305) (lf 7674566185375712411656) (lf 14027399305) (lf 14027399305)) (node (lf 2056403) (lf 1441840) (lf 2056403) (lf 2056403))) (node (node (lf 14429642887) (lf 783712106397941788) (lf 14429642887) (lf 14429642887)) (node (lf 132504104607913) (lf 105564391079976) (lf 132504104607913) (lf 132504104607913)) (node (lf 5704933395) (lf 107761535320076) (lf 5704933395) (lf 5704933395)) (lf 8523849825)) (node (node (lf 6936696433977169445004) (lf 1135014319756378152) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1126004373065261210) (lf 139652339056726) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14698569883) (lf 8707583860102396117012) (lf 14698569883) (lf 14698569883)) (lf 3490079))) (node (node (node (lf 10000375941) (lf 3539287) (lf 10000375941) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 1144019867797536832) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 680003) (lf 9298113881832055013440) (lf 680003) (lf 680003)) (node (lf 16711753897) (lf 8707755003485306273824) (lf 16711753897) (lf 16711753897))) (node (node (lf 1204243) (lf 14228676692) (lf 1204243) (lf 1204243)) (node (lf 97318390243469) (lf 1080990363735162982) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794243) (lf 7305793433487435923464) (lf 1794243) (lf 1794243)) (node (lf 16712114389) (lf 122058407919676) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893321) (lf 1026927927893983260) (lf 10268893321) (lf 10268893321)) (node (lf 103915996881045) (lf 15302230116) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443416773) (lf 7231790287708884205582) (lf 16443416773) (lf 16443416773)) (lf 8120967233)) (node (node (lf 86441664369572614550765582) (lf 136350985707640) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115557187757) (lf 774706007527112728) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918371161129118) (lf 108861583835156) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162411))) (node (node (node (lf 11208302727) (lf 3195245) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113757855876) (lf 1144024269602144328) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630687899719) (lf 9298240000213807661152) (lf 56630687899719) (lf 56630687899719)) (node (lf 1639371844329750628) (lf 7305793448880598712356) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 46732801155093) (lf 17047249022) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 1144052856904466556) (lf 3288719399) (lf 3288719399)) (node (lf 5436465167) (lf 122054918258696) (lf 5436465167) (lf 5436465167)) (node (lf 8389615675) (lf 8707800060372300988486) (lf 8389615675) (lf 8389615675))) (node (node (lf 10404369013426501156891) (lf 1008913529518686238) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1515577) (lf 105565196386356) (lf 1515577) (lf 1515577)) (node (lf 16711868629) (lf 7231916388498450808846) (lf 16711868629) (lf 16711868629)) (lf 3211529)) (node (node (lf 8191075032088930599054) (lf 864790093830291508) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100905906333) (lf 9150539909450900865052) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504007331) (lf 87971265249306) (lf 15504007331) (lf 15504007331)) (lf 3522869)))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 106113677910173) (lf 864793392365174842) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325087) (lf 1144008873956327454) (lf 12819325087) (lf 12819325087)) (node (lf 15369543845) (lf 114359544709146) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793297612932) (lf 3219847) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26940786647049) (lf 1080981567642140758) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399367) (lf 5682263782215928414216) (lf 14027399367) (lf 14027399367)) (node (lf 16175177937) (lf 107763951239216) (lf 16175177937) (lf 16175177937))) (node (node (lf 7822230220957885309060) (lf 1080947482781679640) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1369155862660497448) (lf 136349911810076) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 132505178579145) (lf 6493992581253686394892) (lf 132505178579145) (lf 132505178579145)) (lf 139105000063164)) (node (node (lf 33537050976269) (lf 954855489308098600) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711622809) (lf 123158724870216) (lf 16711622809) (lf 16711622809)) (node (lf 1117010369560772760) (lf 8707863079980758712334) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3424537))) (node (node (node (lf 2483101701) (lf 3260753) (lf 2483101701) (lf 2483101701)) (node (lf 303139) (lf 963875882702389312) (lf 303139) (lf 303139)) (node (lf 106115557171377) (lf 1008916279237279816) (lf 106115557171377) (lf 106115557171377)) (node (lf 16175128745) (lf 7305757417884556427296) (lf 16175128745) (lf 16175128745))) (node (node (lf 1171471) (lf 1597612) (lf 1171471) (lf 1171471)) (node (lf 12416524453) (lf 1135030264486920288) (lf 12416524453) (lf 12416524453)) (node (lf 876623) (lf 87970057289736) (lf 876623) (lf 876623)) (node (lf 8389599349) (lf 7305793462074738245692) (lf 8389599349) (lf 8389599349))) (node (node (lf 13745439023113) (lf 837755301926486044) (lf 13745439023113) (lf 13745439023113)) (node (lf 1080969475564880044) (lf 131952670539816) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698586323) (lf 7674737324360576057356) (lf 14698586323) (lf 14698586323)) (lf 8523817025)) (node (node (lf 846763051944411276) (lf 98967590363188) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738222026805) (lf 138553498501216) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701911) (lf 7674584206371291693076) (lf 69825498701911) (lf 69825498701911)) (lf 3293473))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 99517413531813) (lf 963880284506996808) (lf 99517413531813) (lf 99517413531813)) (node (lf 1859779) (lf 9372026958916594040896) (lf 1859779) (lf 1859779)) (node (lf 1117019166727536808) (lf 114359947362336) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 5570256915) (lf 15033983072) (lf 5570256915) (lf 5570256915)) (node (lf 130304007577741) (lf 1144040762276560998) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925259) (lf 107761266884616) (lf 1925259) (lf 1925259)) (node (lf 16980549813) (lf 8707755023276515573828) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268876937) (lf 1134992877333479452) (lf 10268876937) (lf 10268876937)) (node (lf 1098981675520925860) (lf 16912842876) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1540282755446358086) (lf 84671925010446) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 3195139)) (node (node (lf 122606352326811) (lf 139651064365182) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100906021045) (lf 9150296715071022415900) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338129) (lf 114359142055956) (lf 6510338129) (lf 6510338129)) (lf 3326251))) (node (node (node (lf 13355835527) (lf 3342701) (lf 13355835527) (lf 13355835527)) (node (lf 3154436131) (lf 1026937272601968724) (lf 3154436131) (lf 3154436131)) (node (lf 127007083520135) (lf 9298276037806919712880) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104396091621) (lf 108862657576996) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 83418980840616371656237074) (lf 107213927677976) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 34637904994319) (lf 105563317338136) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448519) (lf 8190993956846249820172) (lf 14027448519) (lf 14027448519)) (node (lf 16980599003) (lf 1622086) (lf 16980599003) (lf 16980599003))) (node (node (lf 102815008792731) (lf 1080950781316562974) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639541) (lf 125356405981236) (lf 8120639541) (lf 8120639541)) (node (lf 15101255833) (lf 103363622961166) (lf 15101255833) (lf 15101255833)) (lf 3195149)) (node (node (lf 8191210140077751713934) (lf 954870335466537012) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808193998979228) (lf 8855446047466539712540) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930162520101) (lf 7231916395095520575514) (lf 59930162520101) (lf 59930162520101)) (lf 3473719)))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1335431) (lf 1335431)) (node (lf 123708011454623) (lf 1008913531397734458) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325151) (lf 8264979106917989695528) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 129752707727386) (lf 1892455) (lf 1892455))) (node (node (lf 1171595) (lf 3441023) (lf 1171595) (lf 1171595)) (node (lf 10920724715757726105608) (lf 1135024763170685014) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13490512009) (lf 8191020976244990836744) (lf 13490512009) (lf 13490512009)) (node (lf 132506990543024) (lf 7674737344151785357360) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 5838725143) (lf 1135014318682636312) (lf 5838725143) (lf 5838725143)) (node (lf 106114751783085) (lf 95668115193886) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322191048) (lf 90169349013516) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8523604031)) (node (node (lf 103914654638235) (lf 1008913530189774888) (lf 103914654638235) (lf 103914654638235)) (node (lf 4094124059) (lf 139651399532616) (lf 4094124059) (lf 4094124059)) (node (lf 6376087635) (lf 7231817312605183361044) (lf 6376087635) (lf 6376087635)) (lf 3162395))) (node (node (node (lf 4630618117) (lf 3391829) (lf 4630618117) (lf 4630618117)) (node (lf 15235063971) (lf 1026927930309902400) (lf 15235063971) (lf 15235063971)) (node (lf 7121298999747529801888) (lf 1135039059036438640) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16712081637) (lf 7305793446681575456800) (lf 16712081637) (lf 16712081637))) (node (node (lf 1216014783430770703) (lf 13087703092) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879653513) (lf 1035953271707844708) (lf 11879653513) (lf 11879653513)) (node (lf 1679555) (lf 7231916385199915925512) (lf 1679555) (lf 1679555)) (node (lf 8389566565) (lf 108864268189756) (lf 8389566565) (lf 8389566565))) (node (node (lf 31338296188937) (lf 900827138327379996) (lf 31338296188937) (lf 31338296188937)) (node (lf 33538930286629) (lf 11678351406) (lf 33538930286629) (lf 33538930286629)) (node (lf 1744981) (lf 108861046964236) (lf 1744981) (lf 1744981)) (lf 8389599345)) (node (node (lf 52229017165851) (lf 116561320181844) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860061) (lf 131956831289446) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364353055) (lf 96766955749396) (lf 69825364353055) (lf 69825364353055)) (lf 3227941))) (node (node (node (lf 1006706695) (lf 3506533) (lf 1006706695) (lf 1006706695)) (node (lf 125906229502117) (lf 1026930679290298440) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940559313576148996) (lf 8855446071655795523656) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8255283307) (lf 8707863089876363362336) (lf 8255283307) (lf 8255283307))) (node (node (lf 10403111059) (lf 15436636262) (lf 10403111059) (lf 10403111059)) (node (lf 130304812884109) (lf 1135039060579942512) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027432077) (lf 108860778528776) (lf 14027432077) (lf 14027432077)) (node (lf 9298276040562678857908) (lf 122058944790596) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12416458905) (lf 783713205909569566) (lf 12416458905) (lf 12416458905)) (node (lf 1396149973103722518) (lf 109962840309806) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 14967038163) (lf 87970459942926) (lf 14967038163) (lf 14967038163)) (lf 3318163)) (node (node (lf 122606352326799) (lf 1008913530592428078) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557138589) (lf 1008900885000749084) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101321425) (lf 129752305074196) (lf 15101321425) (lf 15101321425)) (lf 3211569))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 11342766215) (lf 1080980468130512980) (lf 11342766215) (lf 11342766215)) (node (lf 8486430125394151096454) (lf 5460866824533992112136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104127393965) (lf 114360215797796) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516339626131) (lf 878300893584719896) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318524477583) (lf 136349643374616) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893165199) (lf 81373255860236) (lf 13893165199) (lf 13893165199)) (node (lf 17114816699) (lf 122059750096976) (lf 17114816699) (lf 17114816699))) (node (node (lf 8043618171440365453450) (lf 1134993976845107230) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3825541145) (lf 105565599039546) (lf 3825541145) (lf 3825541145)) (node (lf 15101239497) (lf 8191237152325639897102) (lf 15101239497) (lf 15101239497)) (lf 3326221)) (node (node (lf 53328528793629) (lf 1026919680415924276) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592287) (lf 9150611967044938924060) (lf 4362592287) (lf 4362592287)) (node (lf 64328208785445) (lf 7305757414586021543962) (lf 64328208785445) (lf 64328208785445)) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p29036 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26743a089ac9f8f27ec3a08a0e9f8b1b8c1a28fc39f3e22227e0cfc1156a1d0c51c4fc18e821d3c52549d393861d044e941f3882207b20f7c1ef06d207ca7dfc0a1013a06c44a980f11f6d3ef6295876710861512667c41f199d3eee36b87149f731bcc38a4fb7814202747cc4fb5814202746898dad031637ba7d9c413088d3ec66538c87031632723cbc88d0f2d3ebe20683aa8f33046c3cc4ccf8142027c0968cce9f5b0e1436e802500260f841ab871b0cee19ec1344fab9096219e43d88669f533e940a0487d8ed621f43524fa79f0e1e4a7d2c7951f3f22643f34f9586ca0d84050809f03da17840fb4f918dfe1c9a7c7c76b0fe20d7a63cc89d10c12b960a08a8f86be3d0c3c94321864222c2090c4130de60484393432186422b944728a8f18f1325e3a88739149d31e6462873b11d92a3e547858d11da1ce446a4a8f951e028404e88a511da1ce439688d511d216042c488c9010631e41128c8b87ce06d263cc8cd114a008c00988a9021e31e407685e1043e322c456479986fe0a840a287cb10f61e62572cc9715ca0c8446a87451f1e1bcc4744f8f88261c9264fc3e511692aa624488c8951f006c0098f8e94b32a3c554846f14b1048626a84cd0142027c01380250036004c2e58121043607b264bcf950036004c7c78ae511ca325c209802300261b9c2c085890886327c08788a51f22233463c88a8993f028404e802300260f7c08981b0991b32340e48ca0992f178410f822511ca008c00985810b12043c45288c9119a22b4454808301da322a407c80f085d322e050809f1916327c0e48c969f2b16344724f8d896632fe0ae809695cb0c847d28f8d1f3e0c843468cbf15ca1b9419d88c50e8e3e8c4744ae5883a0c84523874719022b927c6cf9f06421a3419c8fa5197f239426684c5004e006c009858d0b0215d47ca8589118a119423e88c9062a3e346618cc1090e32fa7d2c8c50ea223527d1c6f30e260b5438a4fa1948e1d445584f9f86421a3426684c51f3b12b42904f9b883a1ca263cc0ed18f13e666d18cff1933061c6d64c798142027464b8c79193131fe2378dd498f3061c63f4321899a13141908c79095a1a742904f978ece1e6a63ccc7911c9333e2e381f6991f1bfc3594c7991622384647801300361924667809719ca1314013863f08ce335c266863308fe337c2438c78999f323c32486330c7e15f42c38c790036133423f84c50026009c2338095199d323e00d84cd0c9218cc23f80270c7e131400984671f22323c2be858718f2234446688dd11b2271e237845b1db126de4e38247136d323e7c6890486430c8464788e09f2b006c0098c909f271bcc3894f8d81062292549ca9308b629c27c5c157012d3c7637f8f1c991f3e2c6474c9189660252647cf931f1a1334262809f004e006c00980911172239446e863f0c92119c46c847f1192324423788d10ade233422d8c8f05e632fa648c09f19220bcc6604f8d899a1314013801b0026239431f86490afa161c233847f1f193e4e26684c5013e009c00d801311ca22c445c863f0c66192423388d911ba11fc4648083114a15f42c388d1119a11bc22d8d7b05e63a4a7c8c08311913e3e25980969f1b02544648ccf91b2237446888cd08b611bc6674f8990c222743e34cd58e7a290a642c6610ce10c8626a84cd098a027c013801b00263e24242832105120c2c207841d08363e2c4d38ad914862b844bb862f190a119c5608aad0b1a16042ba8097122e29fc54b85d30106116c2de8cd49f1718cc4724f8991c2239463cc64911910c8604f8305064231e44704f87913a2112642c7490e7a2b74570841d19031bcc3924c798c7e2392190c4850caa0c8445a4307990a32042438c82860b0c141b383069037206c07a4c77847a0a3240dc81b0f2321e43c8471b8e361a9c38b44498df20ec2222c44906c21112629cc5318ee1cc463c4f8581b605ea7c1c4130e4d3e060d38f7c9eff04147bec09d009e02ba7bdc56508f93de604e82dd09ca0144058487190e2206644288189eef0d9c2204f1b80a63c6a3ecc2fd06be1f6444687f488ff114c23f4f75813a014c27180b09ee72ba4558873d148d3dc61c6839304613dbe16780b08243048c09085cb09aa00ba7b6c09f01913dae01e80a7062e3da63bb88970fbd0a0604f80c701920254049812d08360e4c1404f27813a3c9a7b3c8950f9d1d6e05387790eb6206422f4f65889617f422f4f63889617f4022845e8ebf1d7c3ea4f618d36148a7afc0450896117c1278f5d903a1f0e42a87c28fa3225c3e84f5b8f021eea795cf2b0fa13d6627d85209e4b00f479280a69eaf1a5c3424f55808a0a5c2448f5380c602227a8c01f002e3d3e15f80949e9b0e3c2234f4b8ab21a944238f49913221fa410c89510413d1e330866e9e8b0d7c3f28f43913a1fc27a0c40f06153cfe176868d06693cf615980949e7704ec1054f3980d202f279bc2b901293c7e20f86f31e3d3cd605e84b7058d3cce3ba8781912a1e02798c14b06d93cbe44a879e9e5b1e84795c8970f053ca643a88550ef93c9e26f80b09e4b09343bc87bf910a1efa791c4fb0191149e26184cb0a3d149629284bd0a4d3c8629585589e3f1714393428185020db278ec41907650ebe20c86ff075d3c6e27184669e330a243154f178bd2180a78ac2bd055a0db2789c5e90c41) (q (ReplayFast.packedGroup 6 0x162c2328577099a006c23e809d02ba1c5c474818b1a5e2aa469c48e98142381c5548e0e8e2f028404e8c870316329a1fcc0e51f6a028404e8ac0828f0fe44768321028e07ce39588e8828f229438b89e30d420c841c181f3125e051c0fc821f117a1af445488ad117303ac08d8a210281051e38b89e30d4222a40f9892f028e3fc44d0414793c607cc49781470e2e1a8429f857f1172020c4f88ff1127907ce38b89e30d42008c00981f302191a8611289a683e7051c4f183f90e2e0c84011801303e60894087857f1f5a298c04188b083e7051c4f183f90e2e0c840118013134e043c29f857f1f5a22e40418a62828f0c841c189e30e2e008c00986a1028e269c0f980e5021a043c0a183e1070a15b422184111fdd07ce38b89e306420e0c3508147134e028404f892f12c2050c08c811b1f6e07cc49249618e2e278c19083830d42051c4d380a1013e02744b08f95082207b4221811907ca05144958ac1832206146834961870622a40758961023607ec0a2414783f2089410f8147028a039408d892f124a03ac4b046a186420e0c3cd876711221a8452ec6bb0dc51a864f18a5d0d42269c0118013021e25044978ff113e924be1f0838511e71b5c1ac46a194ba22e43cd876711220c841c189e307f21c5c37086d50afe1a8434687330dc61af432d8a1307c20e141ab86110e351a864d383830d422564570892f1f5a3fc450946a1934e15b447986a0934f028404e8c8a91e73eb43cd876711220e0c4798fe712651a863cd876711221e4c3b588450706028404f8a970dc6047435085590b6a16f40f7897691e715b43cd876711221e4c3b588450706028404f802300263eb40868ff113f2047437186a1194215642da81ee9173278c1fc83210142027401180131362265c39989a711e63eb40da88b894bb1c5c4f1821f07f20c8452e8ac115161ccc53f4ac18f361d9c44887930ed621141c1856d1fde1b8c3508fdb15c22a5c56089769fb71ccc4764a6394da1ccc5314a5d8f361d9c44887930ed621141c18a5d0dc6087c112802300261a8435a86bd1942043c4fa83e11f9932862b68fad1fde25844fc8ac18b7a156252eca8b14423eb435e8a1294431e6c3b388910dc5261e07680ef130d278e46283f90642276e39b88ec925f03942bf856d14da2a8c041811d02861e4c3cd876b0ece211444886e30d421ae42ad8acb08de18b456a48f9814202740118013021e044c1f681b491eb027405081b10e6e24844ac82051f6923ce47a802300260f9c1f088b99252262c0868ff087f30c8438b892f11720fe42f085c511f23f944798901126e276c7ed4937814202740d889371275276e4ed89ef07d626ea4edc02300260cf408683ef137526864fa8feb126523e63a688e087f31bcc7c1872707f2107c20e88f3134223e4480874d122d26864c7874d134d23e608d838311f21b4c389867d13761d344e6498792760fb44f748f9930e1d344ed88f91479261e4f18ac111f309cc35c8ff491e725943a6897691731bcc45c85e10e4522e637980a10036004c5768fe511721ad435c86bb0d7a1c543898677147a26844b8891114ee27fc100857f07da0f5c04b8a5d129a28840418167194122e67f28aed0de632041fc841d0e4616d42e188b911ea263c4c3895b07063fbc1008ff30f561fc40e782f906bd22e63798c810e46170c20e83f915da0e0437188870ed61fc445c88f311f2242c139811f06bd22e637987230b862bb47f78381083a0fe437188870ed61fc41af82731171286e13a86e3110e1dac3f8884510c20d7c31086a30ab2286c201896c9ff32274443492f925e3fe24f4c09f04e209cc4f4841d06153f561c08fd49ff30c847fbc8e90e8623127f6c87b0f9524be49788b49fd703b47db4aed8142027c2e281ee941f02841d9c6ff076524be4528aed07ba0f8c1da871706420e0c4978a0f0d7a3fb407583470fce1d8c44488e11fd622c27f6c9570e7e2542507ca0f0e7e281a497c01300460f741f1810d079e104c7ef832d11623fb42238f95125e2584499893783f63ed2497c3830d7a3fc44978937124a09cc200811b1feb0d7c3f88ff38ed6221c3714ff181d63eda7f6c4130bc21ca2576c32108263fb41c28441065a2bb27f7c11d023625b27f6caed0cf30274196867905cd3fae1c0873f141e3f9e35e86e295db23a439f88e08cf302740128013065a19e413582e08e2f2354190874b0e6a1c5c7f38fd715da27541f28fce9fd319ec38d4fe786421d0447487171fcb104c6404fcb81e2285e0b38da28e2f0c843a787350e961b8401180131f8226ec521898f149e19ec1c086f30e2e1c4c1f78fcb0daa04342ca8a17199e08b27f1ca4f0e9e2ae2445c88d11153f8620f855f0b952ad65768ab90e562ad2576c7410e6a2bb27efc09f064e0c1256ecfdf155a1d0456e4fdf8e7e1d2c55a4fdd92921cd44ac4fdb8046004c37987150daa1b5c0894fd9955a1ccc55c4fd78e961cd4570832d13a93e5e7cb88909be71cd439b8a389b6702847d74d19814202746d98df3031634627eac2a11fa71b8c7e8c7cb10f6223a7e7c09d15c236744ea4fcd870a0d626cec67b05cd285e1da80a1013e27bc4dd8a4f120224ec35e83db01d6081c50b83471b3a1f9c0b3876312ca1e5420f81ed023205027e5c3e107d63f264dd874f138526b63048268933b) (ReplayFast.packedGroup 6 0x107413e830a828f04840f9864b028e1b5c7dc814702420e1c36b835704ae165233cc6af0e2916564ea89cf0e6a270a0f9c121028e0e1c36b835704ba095c26b84c50d0a1c6a0a3c12109ae13540138025004607cc0a3864b12a21b2c37989170a7a157c554414791ca04840a381af071a25fc2098441065216520d7c1af155a2b643a78a42835f3e840d7874b147116560a389cf13861d2c4e641af8e9a1d3c55641478242051c33c81af06563f244e741af824207cc0a38679035e0094009894906ce255c1b082c30c8609b20d7c595035e1f2a4abc09d1b391f2e0118013022a1f2a4a4cc81028d1f2e4bb894912761d3c4a9476591ca1f2c46a41af8142027401180130b2a06bc0ab81128b2b05742ca8ccf046119e61c6841306430cbc220414783e60484190832f088a051c110864d0b35051e19080a1089219e40a3871a86431d947b941f38242028404e80250036004c36a81f30e2a1c6c0db86f3020a255c1908765071a25fc33b867b065e09b4220836705861934049497f9fb21d2c39a8ae092af04843258950921b255c51c890d1571255e64b8cd515c1254646a88ed0e722382190cab115d21ce456c867b139d07ce36a80a1089207cc7dc8320922f18ec32385f10d650c8609084d5099a008c00983211ee616142c3856f021a1724325863b12a2245c51c890d8e762ab2190c12109aa1334013801b064219e42c285870ade11f42e4864b0c76254448b8a1d13f625244868a59077603ac6e14951899a006c013847d1456284c4ac8aa314da248456a83bb01d611bc6e149178e72245c54b8a0712a2288c07585b70776371a33cc38d09aa13340508ab1144e282c4a98ae907761ce456c832f088210444bd85cf0b76059c70143218242008c009810d0b0e054c5588ae9088a1ce41978ad883e71b540f981210e2a1c6c3798147828e1d2c39a8ae1065e3f3a0a3cab90e66051a0f9cfb90ec9051e556867b1385048619081210f9607ca090c32103e6048433c81471fca1cd44ab83e513a9256e35d8f210dc63fe44224957871e111422184131fad24a633b871291630a741af8f430f8d048609081f383e62352090c32102421f2e3a788c48ecb37cc7f141218cf2327c0904717942603c45454121828e088433c81f3064204847ee84130de61c5c38a4121828e19e40f983210eca048446a873511d91d966d98147043619e40a9892f03e60c842b8871b0f961d9446a874b11c11f2e05089971316256c7e5898c8ecb028404e8025002619dc33d826b136e34646dc818d032e341a33cc1f3028e0c847e08ab5071e104c494895712fe0db40f9832115ba2ad40a38fc1071e104c4c7821b0e2e054c49489571fbe26741c084d5099a009400d8271051a1ca42e58571116218b43718889111e1d8c3b287e70f96264c7e389a7088219e418689b70539269e1da834701e223324c9c02500263f341ad83dd04d1263e0a3832103e63f0456e8ab508260e3c223832d13a525fe0a6814912ed255e4a4874112ad25de1fc8fb692530c840f98fc1028e028404e8221036a0f8c4e947178d4e1c920f9c1470642028404e81f304461c5c0d848b18d6e1aec54347ef8832283a38bc2230b06039408187170d761af44fa47178e2e22f4050809d0dc622243b187e7068e0ed40da47698ed21fba38bc38106ee262a0f9c321028e160c0f989410d7615dc4a2852b0e2e24a41c08c8a8fe31d8c46041f3828e0c840f985e1044e3fdc4628737155223b20f9c717028e15dc2c585830642008c00981f30fe23edc0ab811512ee22c44bf84c5099a148455486970e360fac462873713a925fe4c788d1002613140138465119a232408f80a1013e1aec2958545107a1dac422855b134e278c6f484871bd922c601384cd003611f42da85df11a225fc458498f83fa23124bfc013098a009c23288c912fe23324bbc1470642160c2c585771f6e055c00984c5004e11944bb85df131e22b42e2899b132628dc39b8aa293372a2c39b8a32931f256c4c785c50e6e26c24c9c5b5099a006c013847d115a17144bf8a6d0e6e28ba4bfc3810a561aec050809d0dc6221c444876b0ec6211441f85570a8e12242438307194a061c65749778142027c0f789650e6e2aa44c047f18e2e1fc47db48c1907e15123f8c147071e07cc2c18013098a009c2c584650aee133400d847d09aa02840118157022a0f846d98443082610442e987f11326266c4c689b112b6059c2de8e091c22122465447f18046004c0a38583022a0e3c36b83e106ae110c208841306ce11146d980270b1615dc266801b08fa0c841c084d5099a174c38d87150bce0b44356869b13aa1ccc3158a7f12ee2a5c56786bb023e16f450d41f38e2e051c2c188cd0642051c45883810aee1aec0f987f10e86328451b47f18d760e0454f8a4b0e6e1b8c686888715da27a43b5897f0fe2047c1ff835e83e70c840a38fb7116215dc46081f31a1b1aec1c08aa3194314ac645c6e31583151444488e9913220fa460c1470b06055c00984c5004e162c2328577099a006c23e8413141e2bb405088ad1182059c4748ca68e2f051c38b88a894432884492811f1e4216d42de895915531bcc3914a218142027c0f781230b8a07b44ac84110e6e24ea4f1c11f03923c824d3cd5d090e35624b0cd0f1a1a121c688471787f2160c00984c5004e))) (q (q (ReplayFast.packedGroup 6 0x27405081b101ca23442ab873711da233444486bb0a561fc22abc11f013a02840d880e514661aec29588c10ec6211c4448f210b7a23b20f9c4850b2a04840d7864b0b2e051c050809d03e61a8411181b503620ed41f680e502ae1f9c31e8557146e29c44fc87370d760d1c7e188ec8c7b18f44b647e79e3e1fba31ec09d014206c4072896512d21cdc35d852b0c0b2b044764557890a133400d802708fa004c262846509aa06ec08f86050aae174c38e88ed1112256c3b189f50fce1af41a346058142027c302863d091237ac0e48d5a8c7b028404f8d59039237a2302c0a1013e32322abce431c9a122465941f3824216540d7864b090a165c0a38023002607cc197822707f3181422241f3890a165409081af0c96165c0a381f3146e28cc35d863714821b8c23788910ece213429580a1013e1d942ab89650b6a08740f741f3890a165409081af0c96165c0a3873711da221c444876b0ec6218441f87ed03e62a2c551895913021aec295821d07f215120f9c0270046135429e809f0de607cc78f863712be24944b6863d12ea1c4c237827b0da6188c2f4897091db237437986e30d6a1ae435d87130cee29da46eca5d15151fb64228637119a234446e846f0ec918f63798013004e135c01280230cee17c455485e112ee1acc36b81148b2b04840d7864b028e1b542c1857f0ada16540fc8643098a004c013846711ca232446888a511b20e0c08e86b90dc6221c448876b0ece21143cd814101ca154c294855b08de18dc46e4595828e160c09081af0c961fb455485951552192c011801311ca23b439b88c50d4211141f0863d11511fb60a386d5024206bc2ef87ed0cf622d23f7c8c513b623923f6c64b0e261bcc38bc69f0b2b0cbc19589d5089326ec39b89ce835f23840a381af089216047f285948c7b04344bb4449824206bc1c681470d42008c00984490de6104c7c185e1088618161f0811512ee22a2224c1210892191c2cacfdb11c9112609081af071a051c35084c5004e008c009846b0b2a1ccc4ac8a8b159611242c5822714c6116c30281150dae0f841ab82b508891816050809d125e1c5c6d38cfb030e367a224ca8b0d76256405080230026043c490892f070603b450986e311121d8c3f38347076a0eec2248a2a8b2b1a8426a84cd0046004c30281bb0c7a1fbc087892f0fda193c2ba85d3120a23f453b8a530b2a29c2482c6a1129a24f42ca894491fb028447e8de51b4a072448248fd81da03c447e4905813e35423f6c0230026043c050809f1506254c48d87ed01da36946aa81c91bc918f601384c5002611ac35080a1013e008c31d863d15062b144a98a6708b62414087891b0fda03b46e58d9f0392353a482cae90376135426680a1013a15dc1138a9b0ba616f47048d31030e390a302c0a1013e181431d897b043e10440f781ed02461fb2302c6a10046004c3f7810f125e133400d8605090a11fc3288575120a16544ff8abd14ee24440778c7e920b008c009810f004e1314235890b128a29c454980ed1b991fbe2c6858b0ca1181635080a1013e008c009810f125e18142c4897b0fda087c0f746058046004c08780a1013a27c4529893d12ce2414077821f1f31165626680270036155424184c5002611ac3508023090a19442c6810f125e181423785948c0b280c53d891501de116c6e645958142027469f8ed91c2a375422d818b128106be0d781470242133426280270036004c2ca89651e3e293c3998a470c9e18ec2c085750c8e28bc23e8465148228cc51b89c7147916560d781470242135c26a84cd098a009c01280230036004c0dd8605148e193c31d85810aea191c517847d08ca29045198a370b2a28f42378a4f0ba6116c2de8ed48c0b06bc0a38733149e1bcc30287ef1203178455447ef8b06240436a87130e2a135c2628023002624dc48687ef0d0a0fac086490d8cfa26ea302c6f309ae13542628027004628cc2e18a370a7a047c55485b512b60ddc4f786d70e2a1c4c1f586850c0a1aca2e1c5c315511d9608f852b0ab506be0a381210e9a1d940d747ed814202742f088f90fd91fbe26b84c5014202740da871307de1a123b2c6f30eca1b4c32387130cfa273a3f6c97713251d9637980a1013a1fb42c4857f0b162a0c48d8aa90bc21d9447c81b10dae3efc4d047ed89ae13542668027004a008c00d85950c76299c3f68f7b15511fb63f78a27158a1bcc48686ab0d6a1b5436b8a831416116c1db87ed122f170c39383690ad51fb65418a9b0b2e14ac48b87ed0ece210c2a149938362254a48bc371014202741a389cf01e2254c11183ef0369243656286f309ae131448685830ada246c38a871315360dec08e83b50d0a0fac1f78a0b12a61b1c10280eb1f520d1a486c6f315521d9626b84c50046004c2f087150e261a141f583ef022a25dc4a945958de6194436585810aea14f448b41af8e761d340a38121099a1314013801b00262ba4327863b0b0215d4323846714da11fc56a8a8b1546271c56541478eca051c48681210eca051c0d786cb0c76009c26b80250c8e17c42ca498f895a14720a3cc9f028d26363488f089317057404949498d7a25224bfc5650b95255e0ae822c92a31acc33b85f092531b4c4944765828e327c090864b0ec925261bb8fc48f97054c08645958de61acc37984d5099a2aa47f0872483e7) (ReplayFast.packedGroup 6 0x1edc147830d10e621d443c885510121df40548c83052e254c68d47b78ce23bd2224c09f019213a422487b7030623f471b8ebd09be3df40578dc30022061406381e71bfd23f63db81830892032447e81e71222137c7be891b122a064c6d0491b831206346d449119c92062470648fd8f6e060c224809f019213a477584df11db031c00880ae8f6f1edc71b830d088a10b4451c71b17211ede22480c909d212dc3db81bb03d6079c451842511da384c706867109be21bc44b87b3041e17543f348ed884a0c341d5839f088a2dfa451c7b7037612d44a0891112291ede22488a3084a027c06484e9096e1edc47686711dde384c26f85ad018e032c00e80210302136420a88f98e020eb2476c09f019625dc43747b7813e13a406582ed06321f7c44b88070f6d228e04f84e9128221bc065889705da227e3ef87b5884e0c62224c4491d7e027c3da81e712ea37ac0c78d0e8f6b060c3da8d0f12ea064c2d68f8519f91ed60ca8e4a889312dc2248ec311fa34a2224c09f019212dc25a877f084a1ed40dd81e7089234dc6818d3d0ce221b44378873112a225c43c879f0f661f7c404816d04120c6418d83cb019e0344176833d19fa227c4768c82913f04cc14b889f1a3511263bf8425013e032425b84b501521df43ba877710aa225444b88750fc6202c3cf87b30ce20c6418d83cb04123bbc70982ed067a05b422480cf1ba6228c66e88ed80d63c8a451c133052e39ec44fc055036a04323dac77f084a027c27484b71276227c44b87df06320bb4066801d0f6a340c69e85ad030219c41cd8873079221e440447b589d2027c49d88970fbe0c6417680cd00d612dc05487b50efa23b466e489f813e13a425b893b112e1f7c3bf842506320bb4066806b113e320c47e8cdc913f12dc3da8d3d0ce221cc43c88090f6f0e7c1e447b592b23bd23bfc94111f2343a390c80d0efd032648d895b09da03240ef8ef281933afc064816f89da3bca064c95b037612dc0f380c91c9610940b781891c2619c42ee886f112e1ecc3ef883304220c6c041851282df109425b816f1c2619c42ee8873041e0e8643c87b4873b2444338416f884a13b425a85dd041e1ecc3db889710aa1e843f188a302de05b418c831b0ea60e741d080d504e60a6c390889f0fe903264ad81bb03ce25b421280c9031225c2064c09f09d212dc7098ca30ce201ac43780c912ef225c17687df063125c6212809f09d212dc4b8867119ba01ac06482ed12d20c643e788950fb925d60ca81891a0525c625a8911922221b24b6c95b09d22504656891510da01ac44a87cf12d23db23fac7f506bd227e446889e92d312dc1768967873e0b224adc4ef12b636124a8c09d12a1256e4ad809d096e3bd4338886f112e1f7c27480cb05da0c642138ebe92cb114427180530c2e119a4adc4ef1b0a13a44ad8cd912bf027c4a8495b9dea34e44acc0331255254e1e5833d05ce099249dc09f09d224ec4a8c06b018d253606d85ad02f5251625b86711df1250625b86711c9d24ee3bb886f096e19c466e8d3d126f00cc053493391ca20e2495c4b71215249601980889243131425e80c6923713bc6c2491583be079c6f54449830e237406884488f4b21e43d24911912a1e7c1cf816e921b0a24181490b91ea029a482c1531203154408748fd8ce223e679480a891eb3ca433848ed90aa21d433848e590aa1f8a1fcc03f07f105561608155012d237601d8191014923460ec81dd06d9233613a8f12918b00ec0558f290cdd230642a8874917b138c05a45d180b211a22e6c5d10992173245cc4cb09a6172a456c4191f2122961ea835906ae0eac02a825301b600ba448c04d095211a2430c103108b0e241ac483f846e3c92417c82f0975205e29488328ffb00fc3f7c0a70a1a1fb63bf880d10751fa620b83aa8fcf12b428f4771910a1dc23cdc3e708891dae3c18767912e21ba3b1c64b0b311c5e2468cc48d4315dc2e9463d88260e44223460582ce0e8a2e1c5a3039205b22cac0d102d9155e0f980a68a8f1e0c294c897102d13563ba80a4889305b4797877487f3029422e81f38efe203440f41af904a22143c2414782ae024a090c88d0fd1009e44e87fc8027004c46481210c9a06ba009c121035e192c4728121035e165400981470046009c1c1837d06ee07cc46286a1065e11141f0811512ee24ca0f9c8c5044e2292013c595035e051c09080230026009c2bb81f307f21a84197810f125e11240fc821f119a22f445688a90d7622e2224c44512ee0f9449543f9828e009c2bb8595014202741fc88f912ee06c449d85c311e90fe60f980270b2a12140d781470242133400d81f90bc2112451983f90d76190c51e845b0dc6222444887630ece20fc42d879b0c6e29042f486010cd61c6c4c381410a8e0464294856a8893051c2f28595035e048439b890113362374444876310b611243218aca88931aec325845b0c6e2b542f486010cd61c5a1fcc63708fd07ce0a380270aee2292013c4850b2a04840d7864b028e008c009859703e607e422480270fde0cbc1fc4027804e008c26a853d00261c74379863711da221c2ab876b022a21144bb8941144225122abc4d7004e009436b89510e2511260908147035e165432581f303f2028404e86a1036a0fbc2ab863d1e3e266c2248aa30a561aec04e80a103620394302455783f2)) (q (ReplayFast.packedGroup 6 0x1f3640987cc8f3b204c3ce47f5911a1fd23b0c80d0ec11f5e40687d68f8b20343e24789901a1e22413c897104d003e44b800e8f7b225c3de45a990ae16a2426c8571099210e42b88428f53215c3d4485390f62172428c89910fd20b644c885a8fff22643ff47ab913a1eaa405c85510151d664428758904b221441247f7912a1fda3aac8950ea920ae44a88528d4b220c352482991021a922d4c8510b5112ee41584ba904f20a425d47f9905a12ea3fbc82709750d7e3fc835e8fe71fdc1af47578fe60d7a007c757001d1d863b0800e8ebb1d7400747598eb2003a3aac755001d28ae0ce80af098205ea513c4f31e71288e02684669123114444848bd813a22f22e8c4510ba105f6050817c82f302840bc417f814205fa0c0c0a10301120e229848288f7114c23d40c5813e0312066c09f019905ee050817a8a7b115429e40b3813a02ca05ac09d016902b604e80ac88cb1144232448188a6120223ec45308f917c622b85f088c71144231446b88a211aa234c45108d1119e2288466818f027c0634a21813e3c8a058c09d016102be04e80ae943b13ec4af4a1b88a23c6a509c07102a2012424e8092941f14a43b74a0b8eee1e0a503c4fd12fd280e17f836c93ff181c30986b2918b19844624777912e1dda4fdc4b3139d27e602a826893eb01a4226876f0f06208c0438089017602f4238811d080e09cc4f149f1807e17f43ad47778eee029a4f7c76f0f06021c05d8133037608aa4f4c06d00de0db24f1c925010e22c61bf88b093b73e2414e49d590e219ba3b9c80d0ee5274e245850e939f057404dc2bf01330264008809a939b018c49249c7895a16624e1c35f0d4a3d243f9426f856e0db2133c26f002e099a38cc6d30e3126ee0f1836c936f002c0b847538ea613c478349a18966024a4c6c2c106d925a64c6819512d12636688818f1bd91fee1af88130ff5032606489a109d626323d0c8970f4126c60148112934f196c32c85ed0c55268634886951ddd267622884db08c9254e04f85ad03ce254a4cdcd2b1c72061c70049978ede264e44b87768193032476649718bbe14724acc45100b2119a4a6cd51031a355a065c0a11299032606484f3019636524a9c17b003a031a476cd45031e3872065c0c9019613c478647e7896214923e7cf6906350f264a987ce819725c41e484e90bc6032c26f87e68197027c27483c903be032c176895f11da353467884270066029c7b4831891db13a41e481df12be1c2c6a4895919d521ce08981b687930f2406484f11e16032427883c91cb20c34222871b084a21ca43cc06b009202421e4c971019213cc27488790791062647681950312341a476cd13031e37ba43cc18310f2264c6ca809d09be079c47649939cba062471048799cba06546a448738e162e42404c4df0a451f565c98b890e6a2e3a1e4c0c90faa3c3c2798d951cba079c3858425096e19c4439887910120f244c3c39f1c4121d619e811290df0e8410447d5819213cc3ea8d95013a13a406582ed1e1e12dc385867110de225c3ef8e5d0fc7109418c47d5819213cc6ca8f0f09d2257c04f830d096e39746a48ceb084a02a43be885510ea1f8c3378319063617cc176828f052e03343ea8e88930305741184865911a21924bdc22f04560e3c22049778a6a1aca43fc87f0d4925c64b880c892eb013c0d080db022925c62758f0292db007c13447af90ae1eba4b4c1891a09259e17681bb11f903260648ebe8f1b21bc44b8832811b225c3c6408b811a00040454911895a1492064c91101911e3e442878e92b703440b8479f8f3e254e44a881490932234424494584fa0c0a3d8c79f112a1ec24a0c06b1ed924ee03580470129246e41d87b9901a1ee2488c70b1de923f604f80ca900b109410747d58022007c17382688f6f114402684a908cd1d4e0b78ef08193032475f45bf83760e7617980b881931edc2df80c9073a361426f871b16ae027418684b705c601440578183033a20143388e130faa109c3a940c981923baa451c02b09b1228637c83ac900f115c35947b7900e0e7444f8425096e1eda44fc2f31b09201e1ce8d5b1282201643788970fbe109c17983188fab0bcc6c447b3912e201a3bfc38f087d1d4e1cf875307921f3c44a88048ea712dc4b34449869a044a1cecebf0b7e027c064830d122203242df8449096e1d4c0dd81d3073a137c7c087b30ce2384c6e985950f3e22543ee877e8f6711242df80c90ea606ec0e9839d10de225c3ef877f89be027c213831905da3c8c00880af0e36085c5c84595896a16521cec4b7096a3bbc1ce8e0c8ea703242df8449013e13a425b84b5018e032c00882ed1dd6137c05781a7033a1d4c3388e131ba603444b487d5073e21543d381708ea721bc44b889e8b7f0c34173871b16ad112604f80c9061a12dc224877f11463b047618e371d7a137c338886f112e1ecc45085bf030623f22dfc42d0bb61d4c2df820e9223060c77584df11fb02bc059805105c51ede18c87df112e21bc3db48a3861a111421388a28eff13a425b877f1d8634a44ac892b0ce23324002886d00d622547b687cf05da0b1a3bfc77f1c96065469c477f889212dc3bf842511fa06ec48889450ce234f40548777112e1ecc48ac5db041d244643a88550efa02a469c48fd813e13a425b893b112e1f7c18c831b05da0334008801f00d6) (ReplayFast.packedGroup 6 0x8941ef8442a05b01dc27f8f6ca057136c511502987da2182813c0ef0281409625b88350a1d408e349885aa04313bc28787890179407e3798726a03b1a5c80dc4dd0a3920be0e485a3105e02ea709c779132620647b28e1308bd406601e80a6a02f3fd442d47c98ffe1f2280ac2cf0169219629e8cfa909314f467e475380a21d4a351c8651092188631086a30ab108ee11b8239847608e48044235846a09a2709c0630ede208c043808908e60dfc709501391322332808cfed0fd5105e20b8a2ea0130a748048602a01f018c64c803908961dbc4118833010e11c428681390bb2081c05283f90ef2211c40c86c508bd40360ef8230a017134c3425009905a1f226aec0351ab9401e2d681a1145d40167fd850ca007057c0a6836c94db29b43b64235846a003a67dc68b0d0a1bd467d5001856a0b4419d4ae1846e2b827ffc50103be031a7feca6d10611e263c4883a94cf03445334877837a02ea3e2cff70f8a21da7fdc77310753fe60318c99806632627fbc23704993fd641288349fe700cc3378f299e52029a7f8c7ed014d3fbe2758ec49fd700ec0534fe38f021f727f0c4f5038a02fa7efc0091f710f2602283c91ec93f7600e80969f8b16b40fa482f8f1220ba2a3c03909e612244e9854708bd032e0f380ca9ebb1b6c7e249a182ae26823eccf5d0499100620087d89fb70a3c19a4fd9940607a60f480c69c07013c2718e029faf16ac26c4fcf808a17f42304fcb80d213cc05d4fc98ad211f27e3c4b301313f1612f835698ff12ac63f4e03894e380a7bdc5511ef525464a8841b12813f0628081eb12a13efe1798fb98cc20b1a6cfc17f1b3e05ea09ac13513853ede24e828189fe01c423f828108f93ed60388453093a204a7d6c36b06053ea60088ac49f4308dc0074f9981ea001c0434f9580ee2b162298ac49f23034475e4417882e05fa7c5c2d701613e2602f85949f0b00d402f8d5d0ede1db43d087810b293dee247846494cf113403481bd001e299a7b9c2850bde09024c6c2af13193dbe0b0814f06d93d2633086729407031c5018f6c9e8714f43594f398d3e196a501c41b14053cd6025806b1e79306e1878c1a9e63036c0bf48f989b223e40bf4f238ede264c4f84f1f88ca119c3038aa29e370cf41274ec386da1b9c32d425584aa00ba760c36103e13af60df85a302d9392621183329933064464c8d5c88930564224460d80b213042d885af0c1a11aa4ddc1e5137538de2a288431051384e13a89db1199211e29585590a8a23a44234e118da21b9c1ab4e0989c2380e2a884648f631ec41054dff803e09aa6f9cf8f0f8e0a820a4c15902920db26f6cdc7041637961d087869ba701247c54dcb80f60db26e3c4f51b8d16560de85950175371e0e280ba9b8701a427981bd030e36ce05d8f330149369e06781809b3f105c4504d9d80be021a0f9c1f30149362601f80a69abb04ec0434d5b85e608dc79a4d59808e02ba6aac75f0eb9353e27282dd00a202d269ec4e505ae02ca698c03f110131fe2708c7e9a37282c5134a7b809629ea68cc4f5039202fa688c10d0dba043a687c40f088134360ef850112bd341605381f383e6117a67ec66919f7199c3594cf1821a043c36e835699ab03440c585c291032204053490180ae2402646c4e11919322e27a8c8a999f08fc31385f0996700a41344c8d8c3225624fcc297191a273208bc9f906b1044608b8015022132be49b8997124932a60198a0a994b074c0664ca38b5e1aca650c5e904ea18843628863105a180a64fc415114132664cb80a4992f3d54646c997126d241602b89049917072405d488191021dd253bc04d14ed320e2548092990301ac255898a85570aac0484c7f8c1e288a576c87f15d31e0c4c980a895c31d5426a4add8c1e129c50d4ad985ae3dd256ac49108cd2b3e02c861908d52b2e20e8724958b126c4094ac1897a132c34247f390ce1fca55cc0570c1e2ae255ec0c700e60db255cc55108d52ad63d284ba9563112c03184890ec2207c22e4a8b95162ab633486671547152c2a786b282b7056c7984721903e1c840524a9f8ad204c254dc6990c221a1254bc04d0aa2293a549c6d50e292a2e27086990c1e1a12543c05309c6124430b84669507002405c4a7f80a20b3c0564a7b8572024229cc53901c529de2498071012529c61b68127025600ba536c7810175299e3c180ba94c700740494a59846e0b1a529c6b10c39293e25484649497159423d4a4785e600343c180bc801b1f4433082f3104e00341634a438cc208dc3b0882e948319844134a0f941e117a51ec4bd015d1f5e16387d7105d28e62718053015d226642888628c37066c44c460d8c1a186c3594a3783961fea519c4ab013128be06d817a93e300cc05249e38cc21fda4e9c05f0175254e02f80bc913b13fc03b80cc9133036c087489785e602fa44ac5cf08331bfc20c83ac911b07242e1800701750aee24d847e8183002406042ab85560aec1b6488589fe01dc063488380be1dd43c080bc91031e0443fc2f3144d21ee17980bc90bb00cc4f1428180d60a023adc03f0eb5216e27589d290af112c4f841558092055242ac18b1931204e27e8f7a8ea702747b7445d88961172230c44b08c1117e225845e88eb113423a4473889a11ca238c44d08e105be0b78752901b14044a9416f89d605ba3edc8130fb5)))) (q (q (q (ReplayFast.packedGroup 6 0x5e28d3c1d70b5a067c0bd51a585be02c28d1c4dd0d36148279ec04b1e7946863158654a33f3dbc04b498b80d6262a8cec1dd1319466e7f88510a33301342558f4e947b00fc3bb495180d6011c0578a3d097a25428cbc4f708f946568af8837906e3e428c9c2e31ee9464603690cd0b31463e2438f62a31b20c43c088330fa20bcc7ef887aa31705ec26480c6a3131efc3e95187895a25628c2ca4110653d8626e8f60a307265c04549ef80be27ba42ec40704e6046c42e518181fa00ba8bfcf150675457e276915ea2fb017c6e3480788aa201a8bdc1bb018d3e460c28f90a2f30b743445177894e25928bac0631ab9439e873885aa2e70214004824ca2e301dc409516f894645ba7edc2ed1fb545be30b87a4a2db187c86f516b80a645a627084a30c1e119a8b3c4e1091e45963078462959f13845675163809a124c2325161902a207c40c87810ee620d405e80890622143a3ecc7d908bd456614b805f006e45628afc5d90a194136244904ca2bb15942c9515b809e02d28acc0891ab71db43c0876f0fa2356a8abc5e50a4937b60e28deca23313e488c5155843642b28a9c4e50169454606d8178a29f159c2e543478d8e0d1a4cdc0a1013a06260c4899aa29b16e4868514b8dba0424422512f820644ba8a4c27b1e25451e2c3810ca28b020c15051438d860d1a8a0c385227f1b5c1ab513d856609a289dc6ef074526de1f5871a85933d9c79782c9058a12e44db5139883a407a791c03300be3c8c0445137870e1b6c12e835a896b12d40b647f580ca019c3fa51358822110a899c0d101f144c61c58358896b12d405d478d8f1a19c2897c0a1013a06da515c8d711aa00ba490c1d3033a28ac057801d12413da618c8f690155051e0248146a25b0f8c222512b855218a463b512983423df2893c87b21071e04841509b89ea426a892c2f31fc721ec7f18316a23b014488e512385e60c5a890c4df1f01447e02882d90161447616c80b4a213018c2459108a237179428f51198bc6147a884d10910b5445e1c48354949713f4525511580e20252862c95304e6017c05d8033010e046c20390c4a22701940e080baa223055c04c4a6d94da021a4b6c01112d9443e27b849900e211fa870c4f721c144360ee8f14a21713bc02f850f22133fec044510780d62882882c0471e4d440e3af82caa20306ac16980aca1ff0e1c1aa50fd835602b2065c1a3019543ee159833aa1f313b428850f789da3b9a807c4eb201d402e260900aa1eb013423450f388061fea878c2750c4717a431150ef87ca1c6a830c1c52115070e0e189d2914702842d883a711452606279906092b31a5c26e85208ff317944c047a589b6256225dc661073e12ec3fc87a50ebe05c400590449ecb01147b2881d0ebe23042fe82370cc23d7c8228673067a0e6c38383f4a1db139416f80b2a1d7109418d50e989be1d4a853c5df214d293e02384e3149d439e3c6866ea1cb00e4246845ca0ab01ac4a0c94112a3254482a50e3807e117232fc5e90cbe2264789506190421e04034904d0176155483050e1892a147a86fc06308e5437625b866ea1b7184434150d983be2212409c453091e204a86bc4531025435621b82b10675100620082caa1a71244646502786ea409a868c11f1e4115263608548a19f137c6ac4dcb80f2372a864c4e308c9397e8648e5f0bae3952866c4f709f215aa865c8930dc543262ee85db1e09431e246805f09de1dd43bc87810ee202f405d8089210a046c2038273218b0dfc57250c380be13bc802d005010d42f624a90bca183018c2448086936301544d8826ca17f3f4c14e50bd8aca164285dc69d0a3942e62958544a16f0a748088348a16b1a5428950b38bd2270a858c07709fe11f2857c11f108d42b61c784429237144448d82109147228c0bf50ab891a1432854c0111bfd429e27c851ea14b1a7432d50a3805209aa850c5d92065427e279904ca13b13bc286509b8392274a84ccb0d161e116c5894bb1972e2e8422d8bb0a12f13ec06350958b8a424e20f8728a1232d342848b46a11f2de45c683b71705423602c846aa117017c5368088a11301dc15d50878b72211a507c039141e421283dc10920f542162468039010d420e418850e911b3cbc3c084f5111920de3d28836a103264c419850e83e700fc0f9507f9032117a83ec129005d41ee36e835aa0f313bc2875077902e143a83ac04308b941ce01f855708b941c6275850ea0df017c044506d80aa04323adc44b0eb541ae0c68ec6a0d30c647f18a26a0cf34642e1cf2d0b8541964f48096a0c71a4c28850618376172a82fc047012541762b7847ca0b701a4239505988360c0a541c4df015d1f7617983190fbe1f743e8878115063ee27c2c1851f09415e26f8520a0ab024c04a827d1edd414e0238f8aa0a313ec28f48f591ea02aa827c43b066d41360348470a09716b40eb85ca8503013424982808557056c155504983c208c2823c7ed0a21411633082caa087018c2385041902e11727c4c03f01491e2e09d818501a203d43c587811e5e3e2251ec047147a250281fc28f12493e2e2728f8aa07b127404b857d08f91a2e31f82688d071a0c261868aa077020c7ea50398b5a05f281bc02f05060db237ac6f50dee1362704c057091e382281ac011003e09b2819c4870a1940c6225848d0eb51bc637883a2a05f) (ReplayFast.packedGroup 6 0x17cc419852921ca14fc2fd85f51922378482c8767190a112c06480771c6e209c914cac523f5488e11f85f081931a4c4198767190a198401c852908be17d487286c50896032464888271c6f1bb42968e3699231a4c4198767190a00e4294845f0bea439436288350ee21f4409d8d5d0a82022c004806105363ee48228c910dde214244cc4eb00c6437c044885985262162298c5311131487e03b84ed158a33ba844cf9519dd416602882d9035a0d3c08a802904d93f0607387549e73068479848439a4e210c6a387bb1a3e3c5e3498f38908734546a387bb1f823c5c421505589fe422278bc2ed0d26198490f8f171a7e01dc809c4ff20b20a2415d48439a8e1eec7e0902d1086408c69f4843807220cc41a85290ee2117c2f988430022007c02e8d5d01120a3c9168d00908740b47b684e90d2634fc03188429f831e7c6444f178bea17ec01c86930896408c2759109106620c43b38529104e208433890e50a5a1bb480990de908700e442d9109106620c441a82930a5220843b8845d08be437c8218d5d0d8a3c4c85c884310d1216678b8f1318f2216241bc4c10b911e7e3cf8ea70f3e1eec41b90551f82488c74149a180d626821e4c3c92049488e7b19223103941563cf8d4092830fa413548379e121e7e3dd883712821e7c82a8e329f5b0da47d6521f8cc23d1c4ea886d000a3d9e7b38fb8a0ab1a4c3cf8fc10cc237047154fc189660ae449d4dc1808a17f44ea4951885a1774108479f808e01ac25989a11276024c15c814f2452263482a89511f8212f4058921f1d6639ac6e08dfb1ec61e7c7c852298d2648a2913c257070e0fa41aa49419282398a8cac4b3127525063dd8837244e011c03584b3134224ec4a082b9097a3564058921f1e2238948ca8de6a4531a7c5cc52278a0247a625989409dfb13ac77e4d17835a02b241bc8371a8d324617782f10ead20de41b87bb244e34846488d171ec6206441a84eb0d1e47a26e9c4b31ba5489e3dd9229192213ac34991e9106614a4913522f834605fa916c26904d60d3c1734c918572012c0358c90a457048c1b6519f8966467a914cd3f106f20dc7dbc0471f6d40963308a58906f20dc6a64f399ec601142fe8819204a275241bcfb51e721eec41b92279ec6347a79cc4ff1e7212744a04f399e72349a285c4ed0bb2142a79ccd4d0d261eec7da8f391072143c2768d4a9e731a4c460804b093a13fc7a385f3057240f479c52258bfa1f163e28f46a447011490ac5fd1182198490a8f46a3c714040f391e3030148563af87c31fee0c4452c48379a4e206441a86931a9643e468a47bba42a20dc3dd9222a2e71dc48b952239dd6395e2448ce08f7720dc2429223008e24ec4a88941051e0ae425e8501016201ac4d0921f1e023a0c11b85fd008a093472b8f071c36376c3dd8f2f1f2124562168914a447350441bd215091a121c41b8cd884df0aa41375221891a121c66c40df81be060241bd215106e12142808941243b121c69c4837890e123490a8cd9242a48740238485128212f4058895112760ae403584871342487c75284871dfa121c3498dd51ca23bec70a883721f1487e0d282e2a43b121c90a8d3ea43719848f84ab58b462ad47c847ff8ffe1d5a90cc34b1d8d485e06d81a320d9485627f8485242701dc23f862920b147462d691d0a42317f43375059910a4164816494180d6011c4a0520f885a0c6a906c429041d21560ca81971b550cde18088fd08220cda131c85504c606446f7426390aa368a12ac26304a9482e133892f067532ce00a8cb2a41306e48e881b483d301cc0f45207832a38e2902c0751405480e03b888503b2280a900c1d302f947fe766818f1c41443616886990c22443271cce39032e36b28fec30103ba03128fdc4ed1e194436560910d05fe0c0455e91f9887a0af419d510d9eda23f419a8073221921e60a88878a3ef00fc8facff10a1d32b62468487195947ce2eb8e60902f205c8af51f189da168c3fb49b1869e26c41338133051e022a8f7c69921b547b62758ef6a3d714040358fd89e9f01ac0248f4ea3d3121c28751e7890e41c28f2c50103ce031a8f1c01d018d35566aa82c4a3c317948284ca38b62328a87cc5d921f1477e26091dd89a61a228edc0a70bb213b482351d9a08e02928ebc5610d65475628081df11f9474e00c802d04c9474606d8180a39f12f42658688a39b1b6c1ab4abd91a22af28e5c12d06d9468e25691a2a3930e1489a47d9808a1f62570c03d15c120be27a882e94cf13cc5334f1f894e3c7a2cac1850b292ac601c8ab0a0c313d48304a0f891a283a81ec0712079471e2588f4ea09b13cc82651c58d721b8a85ec5df21791e2e01a878aa0031a64800502f870a40ba54dc2d11535469627291a4a2ab10448aa505b89e6416a7f3c4df01651bc61bb8fe6880b10143784f7b80ae3dea4eac9d508bd45061f09140a193014c864507b871241ea814c6d72051470e5e58b930e862f328e0c8170a1d46fe3aa876d0111045e08b8266902f205c22f4959892e25628dec6550cb640f431551bb881e42b27b0c4f91ec146e627b84990a41256627b8958a36f1d7c82251b5857202628d9c1570135268602489a0a27b012c89e51b188960fe28d7c4e30ea522f602988bc9447124c511502b894a40aa8d6c063210946ae275848b21bd46a60cf83a503aa)) (q (ReplayFast.packedGroup 6 0x3ca63478f28a49717f443852498d3a12c450e809b043a14924eac03f13aa17f47418f2989da47da42ed15710b9075e0eb8a068ceb3ca433a415f8dce057c32d85ed0db60e6242ecf0310ba1234923c9fb19d549164fd8cbca487007c00b8092a47b01c424041d583aa108290ac6af0e2535e629e801d08f929b602f8a6c90bb455c42e4cc789921304290485d9af2217401f923d198d21768ab885c9c271c2c5e2485d9af22174346803f246a3c0a42ec2b51af219ac90a89fb0e360ad4121830d007e48f4763870b19c224dc91f8b9d1676126c42e803f1c2548f634792349af335e48abc69d1fdf12b48ab4d8b82a2026a6bccd8f1af200fc347924313aa17f46b64d799fde1a346c6803f248648f46bc82cd1fe22d1c24d8d8aa47b1c2c4854fef856a48546c6803f0d1e48f48fb8b9909363fba921c4b723ed49066bb81971aa140c62fe90309c2713cc709523f926e265c6ce48f58e16063c47a521588764852682c5f31a0948f68fb870b125548d627791f49e5300fc794521f9b96435a651cca303013f7e053877d0eea1d7c3c08fdea08341042874fdf9fbe02f290bc49f22294856166833aa42317b4369865aa3e3185436b82668bdb196c32c85ed0c39217602f87790ee21dd43c08ef109de02ec42e8952a33b0e7c0c782c909a9460e26384bf0a453f0630a86090d653ef603b847c9e23108c1094efd869e485a746c29723064062730c61f0cad38a672a85fd1c5139361cf82c89143055c53d47f1881a0f4c450479582821fc43ca408b81163c0a663c8571d0532de373839892cf12244e6495f9f82021a224c0550891217e2f486c50c063ef442f489988ae08fc017479f8bb610b410840d387061b8a045c899091a034c6638899090a01ac3cf84ff08fa15a4045815d12be467404c408b81a638d404580d30f3e3ab44b38d89132620cc34790f892cf3ed4755479f81a622642438ea081a71a540458899091a121401f80d30f3e259c05389931066487c28885d72111259e045889901a61214243879f12a3123466c479f82ba0264147806b007e029c3be88e5062e0bb406285a983ba07644c640d381162264246803f014e264c41980d30b5232dc87c90888b53034c910889881a7022c01f8efd014e264c41980d31f6a16a43cf8e6109da14447da91f28f3f3ed401f80a7132620cc3be88c121f21e7c25b92111d191e7e01f80a7132620cc6f345a981a63ed4045803f014e264c419879f0b5239823cfc0d309fe01ac045803f014e1dec1d0877d11ca29ec099895081eb05848e540d381a6022c01f80a7132620cc44c848701ea39342d4c4ed0a0f175c28840f5807e029c4c98833090e43e477d40d3811600fc77e80a70efa48542da8899090e41c444c84871ca201ac53d81570266022c44c8efd007e029c3be88c10ef60e8428087790f1e1d7c06984b70a0e3784337819108b6082c07a81bb00161e7c47e40d380d629ec0ab8133011622642438efd0b6a00fc05387790f1e1df44608775089619846428f470fee375435f86ed08b617d40c880f501a603442d44951885a25444b383189dfb022c01f80a7132620cc77e8e6321f23c4277ec899090e393c045803f014e264c4198efd1bcf1774288489991323ab4347808b1132379c8fb50719cfa3e547464899811648d4349803f014e264c419850f09da41c48f88ef721123e5444c523b8bba392a91bd0710fda406291ac08b246e1a5491a4f119f2a3c4291bc08b0d2a48da91ac03f246948e61c2836ca46b029c4c988331f2a48d291bcefd23ed28f651e8832a46b143c2768f10a46717cc3ad523180d63cda916c4b31e6d144e2ee8512a3e3022c03580a309663cdc1728b469e6f012c79b518b8dce166287ec5d90ff93fc67f89070a027014487e4fb98096262a490d18b1241022e781808b1a923ee4243848d090a47c400880472026337a8f8c487091a12144c58cd900ee404e27f8885205a11fc0ee890c9f73022c6a4922d1d5e3c3c78b86930896404c276850f10623ee4028918b0cc247c46fa4fb98d2613b42878833089624847dc8e20a02748c478748999132404c77d52318d263c340ef90d90bc23ffc8ea91ed00ba01d42878303106a103c3b88231026642128c5c011002a074c0ce918a9133018c349803909d6216c4198831106a14a4410877121ca226422f43c985da0f22916c08b24263522809c077202640b287ec2d921f9484e6759185808e12cc4c550d1931a056c04c507789fe484a82cc063113300e444c80889f73168c5204899a08611cc8d6811d11313af68c2850e9cf7103c181408b81163c0a438c45f10e219ca421c84d21a11eee20987288f3f0bb47dc408b8f3e1eec04588429bcf13ac752807709da2b147594829a0ee3d8a045c08b1d5d16a62d4882893b7233413a813f13b5157e2af86b292eb1c041d8408b81163972064cac51cc1022e67580c901163c5c74448999e423eac466408b8116457c788808b1f2a1a5442d8ef4811700e441988350a521dc487288991d0e0a5c0458089026604ec00480071f2a379c3d087bd0a7e3c44124833d022225d40c18ebd1c49226641a877111323d5477a4899807220cc294845f21ca1b1441a87711062208444c4e37846e0d041244899913239ea064cceb1e1e0324811915f1e1a32467ca8ef681931a4c01c866113aa) (ReplayFast.packedGroup 6 0xfc22580a720e61de411d907e939b03746f0423987f2273426e869901ba0ba401f844b061a029c83987750ef21dc440c845f1926354411c89b11b09273664c8ce1139a00fc05387791032117c83980dd05d2112c186823b1bc1273664c8d8c84731b1403189cd12be021c11b823899330ba41868d9519d600fc05387791032117c839844b047632d2040c249000e0204079423b8d8a029c3bc877104761dd2421c3631fb50fe642182bf229a0fe261bcb47065a2e1a1fcc2e91e0203744219079186e2b94174844b1cb6064446e83f903e61dd44c98781104220cc84e915f1f563c2c7da8ef4986f27ec421c2e919d20374421907900be0ba45728c991cb52b961748dde9087455c06e907905d200fc225830d014e41cc3ba87790ee2206422f86c51086338c6ec823ba47e017c837837f0475210e0fc82e9061a33a401f80a720e61de440c845f0d8a1dc43ba844b247e017c837837f218e08ee11d895e847304f411c48418bce30da297c4f719dd037606e8cdd0a5d0376675852f1c763654072803f247e24dc3ba877920e61e0441087711082210c06e885300be39446e38efa81bb00fc6ca89370ef2206422f85f30a5e1a643b8906f051e41cc29f923f0266137427b84970a3a42942ba86e508fa0074008811301ba0b4416a8e10908700fc837837f00be13cc82690df1f96289c08e8275080e2b941af8dc710853f6e1b0830a9c7714bc6ca80e51c764574670915d0d3200fc91f89370eea1de483987811042206422f86c51fb60b4416a923300be394c7758dc70272211c8265233807e24dc3bc881908be17cc3b8906f051e126c32d8e1116e2091c7414fdb807e24dc3bc87710eea1e0434c8fdb168e13cc24d8eeaa2bb32d46754e3b9c763c0a572c37f00be254c05d827315c938ee6ca80e509de17ac3fe90730a7e32d471d4f0781b6066c0bf4e3b82a633b466c86038936180a676c5d719cd21962ee85d71c75037667d80dd10c91f662f987d899bb00fc05390730ef214fc40c845f0be6337415f8699009212cc0ab8dd30cb6007400f81131c220b4489e4cdda0e614fc01f80a70ef2206422f85f3057e1a6416a86830092055c6e9801d02260fb40874b9585aa1a0c3888cfa90a712b427c85df2039210634c8fee8c0717848ae452fa17e14ba2f5c03f014e1de440c845f132620cc3ba88210f0241cc7d5909c8a8b1e044108faa8a5f2e5483c8cdd05d20c3401f923f20e6112c49b877500be090c3bc877120de206422f837f0d8a08e43aa852f0efa1d7c072854506fe08e442088531fda180c14e85eb04e60b1a65ac937007e33948634b95a0f22e5465a8cdd85d233a265ac69d05d200fc91f893700be04cc3ba877920e61e044108771103214fc837845f051e17cc8ab8e631b8e12b432a861f20b632d24bfc5df09ee25fa65acf0b1e0e3bd2572c11b080e2b925cad07901ca0ba401f9233248a338c65a80a709de1ff43ba877920e617643c08821103233b4889845f0d8a211c84f8cdd093615945ca524581ca0ba401f89370ef2206422f924519ca3c22922d0c71c5148ce1748ce901ca0ba401f89371e0207e48634a6d89ea29b290cc1871c3d21968058864a0f30ba46c94fdba0de3f6c4a94f3f80be41bc2779079017a0a3c79f520b8d322b02433c1c51f950ba617482bf10ce453634e84b10a4a02642c6923321493eae82d909f1f96289c13d8f131f5645328d9cf13108621a288ad1c701324446037858d134d42fe15f908989664442838c0711ba5215642a8ec6a06312cc79a4f9d895e4442798c49922293ca625891b285d30ba46754f1b8d3a13ec7ce4ec39e2a3b0a4d8c49709ee1482336c4ad1e350ba6174875b10ce1a7415a89b10cda0b34794466d8be62d4c905866d16ad26c643382e90eb617cc34e803f014e1de43b890730a7e26c4794c66b095a2e6438d866d1739215e08e884685d31d6c42b886702be19ac051869d1e523cc42568b4717320ba43368b9d07de2c340c88db89e63057c34e8f290eb6215c33580a3095a2d1c5cc8cc705d219b45ce83ef07b62c340c38f311be93ca642b8e2a9e37177c2924f078bbe4572767c5d50a4933be24b851c93630b344d84ce5814e264c41987750f0213bc91f89d304064272433c8671e0523d6410877490cf219c01f88f490cf057c72e484b9096219c8a44cab8722110a47ac0a7132620cc289c68f0a25217638e87d50e6e1cf45da47bf831e385a0afd15713f6217401f815f090a23d467284891de213fc442902d1f7a074c0ee81d905da0bfc8e58e1b1e2a400c21e86e70f7e467490c83988f7f13fc442902d1f7a3a0c0ee81d905da0bfc8e59025046e17f478a9003087a1b9c3e983990f7e3c6a47ac15f090a27ec42e803f091a1a3c4ea8cef09da488427f8885205a3ef476781d303ba0bfc8e582b50cc232ac801843d0dce23d41cc834b19993b3e42e89fb08962214816924503a60bb433082371956168c3eb415f82be3ca4781415f90ba2754783885d02be275401f868f20620b348fb892b0e163b3a818c68f10ba27548fb816f09362d1a806c381217d27567ff85e10a02475403a830120062af421e900c82bf057c01f88571d0639f43478ff082bf27ec42e866b08b213fc86c8885093607740ec8661206227543468f15240610f40af503188da422483890311e0d))) (q (q (ReplayFast.packedGroup 6 0x1cac62a47218e8631ea192c03f0e421182184c15d095e02642f28525064a09f43fc864b0c6e271c2cd8309221e14d46868a1d03b215aa3fcc40f08361fe27e2c4e51f8944fe250913ea237128488d513f8aa22672899c43904650e9e2d883a692bf00d44af4fdf85e63f7a893c07108fe18c404a5107835a3df287ec1e70b9d43ce17682c8a197069488e50c7837a3f2a808c11b21e6432a602c34520220a7a600c37501de0d225fbcc0518021cd45fb50a580aa0d3c13641258246049406350a18e562e4282ec85d177114e633385f0824f161482e4101824e05d408085389bff3db420d80c68c33012c6ff809680b3186402c8268a13b069c6ac509189fe480a83fc03309163392094c53b0252038a80ac05120290c4e59b8b2f06262cb280bd017235541e6209840d0e09413e03b84ff08fd05b63d0816ca09b138c7c0503789de254a003c00701b940ce16882b50c22099a818c4e51f01403e02f91269ff306ac8764fdb8a16022a7ecc4e31f8b06746ac4ad589c22b527dec4a719192b563078ad49edf0b548274081801202027a8c56f0cb53d3e3078c7298eb00e463a4f3589c2183c340485990b246aa78bc4871e2d3c262598b5e9e0b011c0584ef9808e4692777c29716553a2e79590249a2b122c68a4e818d26442272fcb6f16fe0ef45c84e558aa2432271dc48701b938a60778b7a81eb08dc02080f49c330b4c0d9482b891a03722e0c5a3037e1764276818713e21dd43bd899310560e8441985c1041e1cec87c4deb8b5a478a5c0cb8116ea0edc5c44de385be454a6ecc2d5056a18448f783ed04cd36be0c38e0e9b5700fc6694da9891a0ba21d3c0db074e48ba6d0c48705d1357e02b8551094e11a268bc1871c0d2ae62708ab88137013c04d4777807212243bb4a598fa2296268ac06310b63fec6ae4d058a7e4322677c53f094e43222e9c5cf0ada174a2acc5a10ab132062808fd898eb018c2438833106220d429488210ee2117c8d580890be6187c14786528eef1ddc8074a8b951631aa639c4a70ca92b860688ae0972b1384307869918d6152c5ca4c6b89c2129c8b24c6389123fe2624cb41222e2bd2621c0db245d30862858cba939f0e0414e47c1809a3202285c06b2332001c77143c98952051a150c9b9048e272207ac341049d026e1698d16800f40c404d800701ea347a0f4c50103d1026e04d80f5857e465204dc09b2492001c6a180f5090a273a07ac0071a1a352c6108d4d089601ac7b18815079203140e9921b1a11026e15080071a86142c2428c4309fe22148168fbd01360bfc18080f48a17001c6108d4d1ec6206441a80071a2a30846a682bf096602640b091eb1a961a3c28547918f221f02621d21d1a8530860038be5a0a6352248dc2bf1f8d215688b8098800f001c150c4b1054119e635586788f9337140c78da2880b06440ca8dc482ef473489f868281e7048c0f84007896627ec15f8e3b057e026403580c5000e1a6419a833905aa4552003c17705d201ac7b6850109d23d3c00380f287a70f6c0bf40f39bb236bc87e8de2800f3cd415f817705d201ac7b6850109d240b404c81331ea200fc72d81910156264c41983d301e6001c74090a11d1503ce0358f6d09d203147b7841106721a348fa8f08800f00fc0c880ab0ef2206422f878f0eea2084146861f08e6001c079824716610f4e777915f1df105de24281770543441c17f84fb057e1a7404c85250b1a269c2bb8fbc82ef121415f809900d605840a7817709fe280a106d09116a505de24282bf0132053c0b0885502ee0b5434c8cef066905de24282bf0132357c24282bf0132053c42a806b012a00540998f4f13f63cd403f830d1eda031427484c90a0206ec150843103e2179c1e983e307ce05dc106833487a710c4394842302fe0f3c1e983350d1a10142438e4b0bba246a202ce2917ca2f7c3978be28543121442a806b1eda140426484e9018a0afc04c814f012a00547a789fb1e6a028c03f830d06620ce434685e71b420fbc1ec81b1041b00fc0c180ab0ef60e8434681bb076a05940f28729041a121c91d9046841b1a346828e190266083421582a10e861cc4639863f0b0e31ac22d8c62854330846218c75189209cc20287c90541368672a8dab090e3f6c6d48191030e36824a4c247129136ae0f8841f007e37ac1318707015636ac3be88c1190a397a72ac1e502fe1ca41ed8deb090e3f6c72581911b9d37ae6f58e299ca606446eb4deb9a0a37ac70cc5db1dfd37ae5f38bfb0e622ff26d4cdeb031636a26d5c03f01561df43ba904711823cbc6828c851c3237647c88f049a0b38a472a88c51b55215624282bf0132341442a486590ca3b1a42ac4851e9e27ec051806b03723f147b6850110aa179c7818fdb890e48ec588485590aa481c2438ebe9f8b121415f8e3b8132357e0b0814f19dd3416442902d08360bfc7b74cef85fe0c041b64ce39962061c6534cdd962a2c2c39d8b1a87f312e416542b19f8a05fa152c2b1054a0db2143c0710932465a11cc33d2265037601f83f90d3208e415f80dd0962149404c8d050b1a429206ec0dd050e3c0c01f80a7132620cc84e89cd8bba397206ec23901ba27ec6a889cd1abe36344c9883322be36447da8d85196b177464cc4eb2065273646e8d5e850f27ec11c423ba06e0a1c1b642398472273467582e9061a) (ReplayFast.packedGroup 6 0x41c1968103015a23e48aa915102a6062458341eda2a205fc10d918b03d919661978327065a23e48a58389222e25848aa85d114fe25b465981791e7a03140b18435200631dc5838bf11d72196406e8d2a8cb33ae431486590d3a3b1a32cc487091a332223ccb57077e2d0a12ac2550db6452c32c9117020e11a408186d10dae23e432d83291e2a1a0c056841317ea426423c465984aa1b4432c49618442058c1598f3d12da0b3c0dc425587120d640a982548cb30ad432d865904be219685b83348eef2ee45d485bd164507fe0ff896110ca25a40c78cad1bd109561c4835902ae095228ec6110cb509568c690ad081e0e241ab82550cb6097c19a44798e3611e475c870b1dc111e66018c070e66302a18ecbf7063a1d143968bfc863b301c3a58bfa84ab23e443090ad07120d641b38413081e463412a8bf522aa454407e810706ae452c099857d0b1a2f4c2e6831d05a20cd218ec41306ce1c6c18e84bd0992132c2329181047e182444c85f10c4e01f48288ce71cb23bcc77f8d450eee3b7a18ec41306ce0c7426184650a3a11e47858d451dbe4054174447986ce11ec313862f145d0c7623c84650a3a26b418e8a2f04be18bc5ee847b202b339c77984891dbd28be32a862b2162339c6c88eff1a8a3b7c2468a2e935b136422b918088f313048c086090ba21494273425587120d6407e810710c20d5c8a590151a9e0b3c25f84c109861c6c12a857d230208fc4d6425586ae196c32c89a704aa182423c9180a31b0e2415a8356856329fc0c4817f0562462e264920483db10440f651818a7a1c14359515b882648e285bc40f051248e20f6c2b103d92fd6208843522a206225f8cbf119fe06346834bf1832e1f22071c3590d56038a5ecc1971b910ac6158817897ab0a141458f9c945f00cc91f48f9881a42b410d8221216e103447c8a2f075523e626484cf11f12f4e5e98bd517e216f45fe4bd58b7616e45fa4bd397aa2f4c2db8bd8a12f01d484b50c580ea0bfc06250b7871210341ac86a70759422674e86931db93f1e2bd847f0ad5095612a91cc9f3b041c8c04d05890a34127bfc05115053cce3bc87710eea1e048624a3382ba28ca793c15d1f8d3c6e63f82e29be30574038849d20bd0d26271834891f3130447c498f89ba1a5c4c74a6d838a29b25e0cf331b8d282e01f8a0b1b8d2eb6277918d20c52dae801918a964f13bc40a88190f02208441a8fcb213e16e428649b18df61c8a3f5c2b921111f6e26f8f1a8b670f9c38d4251806e0212125c251000a092a0e0c42103821c2c0278f8b1e1d108604d8ecc86933dfc864431d8d621ab42d942fd808a492a151c6a70d5a18720f7c1230b8a07c20e5c4211e290706027809b1f161c6c02784df015e3c9c04d830d224207045e4869d178a1ccc3a6874b179a2e445db8413063e0ca481790ad16d62cec5bd8b0104e61af481d84ad1739070685b8b9d21d2026c7088b7b009e137c8948f272242039434e89b10a4214940e08bbd0c8e18bc59d8bc11f3a16342ba8b01175a020c0e3c46f19bd070627d84f903de2c9c18682a316760c74194863b16d62e445e083fd06e209ec8a4886b0fb61fec17e81c70382072c6f842a38d8e0dcc12383490fd63fb415180830b1a2c0285bd0e9013638445bd830d01ca191485b86c7177942de32786450c722cec5de8bc106e6091c13a90b6835b06b48ad48f987560eb406d85b111f13cb61b3836105853c7e26f84ad214d07ce8d881f313263c7c79647899f961e2464c4f2d90663262437c4a510de40aa66accd51e5a426a926c5ad140d075e2f085ad03ad492626d92489907320c86b52498942429a633c06318cd206e06880430316206c8715245a1fe2dc27a5c11d1e9514e63138538a323137c88c4fd78d2e3fba78fc5450ee9313e26084511fae3c7a437c04d133a152c2f2815d10de02646278647232127fe2d885af13fd456e27282df22b53d264608f48a47b172c2e685ab159548ee208821f03e9314e12b8e108e431fe4629872118ad48ce0388493009a29dc04a85710c6248f2917d15f0f12371a8dfc44d00c6122c8df521d9b8e1e2487c4f53806e0a5c7a950d5809a124c03880968f6306446e241bf837e1ec23fcc71d0ff1300616690d4882f036c20b46c98d9230028f7c2d123dd27d627989f48cbf17ec32f48f9814223e27ccc0351f31486e84a8f9b11f9481e0ae910f013218dc29252038d3a19b285dc4f90bbe42ea30dc05702a6154430d4897838a225a0a3c49d028d3ff6277805f1ffa42aa7c8c5b91d911ec67c885d9030a04ec3d851eb837607242e78ec88bd7121c2f551e3807e121c7f8519780e23cda8cac15d22cb12cc8da515d895625928a6cf791fb544fe01b82970111446e0298ad4a00b143c7fd8d9c9d03069c53f4df789de1a4c8c6850e99cb36a40454c7380663392492c9250c3e0a3c6394c8380222b52634c2971d01319e275848b20093196265868098a3015c89f486f89b6446a3c3c86f0f0d313e0268c8294c700545314c4d989a313c628874718d1313e396873b189d31366328c4d0e62319a114c151035208a20d7c1af213d35be6fb8e99039235ba4a0c94104d131f600f8017012931ee6ff830298b31c846298a1d8e4228723fccc5918a61c843fc4c598e661cec3968c58943b1d1c63e47218e9a1cdc39047f98e66)) (q (ReplayFast.packedGroup 6 0x38c1c4816302120f741a980fd00b2456c1f091df239e15dc29e80cd082233f429b84dd0d1103361c480e307c20f74341869911a901f603e80e307c20f741c48163069e01648ad9239003e473c208825b04823dcc3588fc704be3c3203ec38902c60424083808f01c60f341f083dd23be310c1a781ad00b2456c1a882bb239e1a0c1ef81331f3a135c1618697088e104420788fd00fa126c29b825b0b9a03347158e7f1bea32ec2e08e84819b2c1c67184c5019a11e424682971d4d17366438d231dde347229bc6a10bcd135e07183dd07c2135a02cc0e307c20f7402c84d78d321a0a262cd171c8111ae3a08b1686a3131426b8688857712fc268868880b30e241b3844702ba038c1ee83e1239e016403d8629057503367468eae811f1384235405981c60f741c48367088e023c02c82b102a6038c1ef90ed07ba41ec1c4844704360f8446a813306b61aac35386d10e4a096c2b580cc84ff01d4063425ba39e0d5c8ee85ce819b16442e6825f090a3a146738eab1d1a351202cc38906ce038c1f083dd0d06111c10d83df21da235404791cf079a04cc00a80110062005c0838179018e03341a8805900960c14146912b0c3e18d412d85710a7e154c35785370e4a172c12f8e1d1a8a3b7c6ee90151035096e341869721da1a3412d8cd31da6405c76d425ba1323ec478191ed091a405c8028d84819b038c1c48367088e041c1ef90ed20f6057413f408f86ce038c1f083dd0d060334047810704b6181483d8ff904ff31ac02d40cd819a0aa483d40cd855e038c1f083dd0d06193407183e107ba1a0c1b383df22a6473c13e827f019a0cbc211813308d20a3c1b3868d04de1a5c77187cf1d5d236624691f68f9f1f3c67a8c871a3a350402f8d5b21091f3e01f87cf014d0336066821b0c09235611384468c0b0cbc1c484468207100c30240e38206038c1c48f769193253c46c802e90cb24f449f802e81c7040c0718865125d031603580c4916b2c6458d872b162d21960a984448eef3f44306c38104e60a7a071c0e322b6040c2228221044e0e240a983590da2139e588848196321d043978c0888f32cd4599845b1661038e08180e308ef089c22240e38206038c22241ff8bb22eb2071c183247210440ff915b020623e48a5838902a6445c1ac86db01c605e40be860d2072005400e84c909823294057847708f2147c2bd825f1d9235140cb8ddc88f312046eb8ddd08f23542240c4cd2482065c24044cd9a8a34bc6a0825f0bae15ec5d844819d923b1c23cc5d705e62d82071c1830902445c07182551a9e3dfc02880af015a12f425f825311fa00bc02e835708f213343bb84e7129a35da3bbd06b1c2d139e1ab84e71c3e3874370c5d71759139e1ab84c1097a063476491eb0bae2c8a266cda31bae37746a88ddf0b4613bc52344799d2236fc0c68df888ef3a446df81971a450d5e25e84c10b9d097e3bb825f165216dc590431d91da3b22152cec90bae3b1a12fc5b90b762eba0ffc40f247107b62f7849b0c55062610d8151882207c2071c38901fa038a081c189065a07b48a08e11020605440ff858b17c62f7c3a08be0831306240f691411c22040c0a881ff0b16054c8568413063907b615a818902a646ec8a581510206090c0f686e1061a25a20f6c189020605440ff914b0712163c5f781ed0d8a2ffc7ae8be083db040c0a881ff0b1e162c5fc857b17e607b48ad8c090b6e452c5f780e504be10448578bd684bf054c85641ed82a60d9c856418982060544186914b0712445c1ac82430d6a1b440c48163086a400c152827103da2f848068bda831312cc0ff41038312088408181b2831323e40c4810322aa45420c4c1ff0712062445a41ed84860c3418f896883130e241ac86db0da21a9c497911702a223e411384350436088415290390e4e0d5c196831c82a307b40c181ff11f211dc12f864122aa06240a88357a2a205e46599116831329fc0568107222d05461c488f904be45540ff869903da04cc0c48255086a054438d835708f234aa1abc71b08f20d5a158c23d04d1097e1c4847704be1b6c1ac91cd01fa07b40c188f907120cd4207923902a60ac223bc1ed030623e415a9117020e02b45fa8f1484bf07fc12f858f0ca5097e43281ed830607b412f8a7f02a6445a12fc8f903fe121418f81ed0436097c0a9825486af12141b68ccb218a00cc91f8d7684bf060c8a5817d22a21324260911711fa232412f908d1a9203745ec8eb883db060c0ff88f922960e240f684c106ae05fc07e911702c629fc12f82d1095e2244273435783da12fc1968329099a060c0ff8389031229fc88b91cd06ae3844354865317aa3dcc7ce84770c5507b60c181ed0312232653f8f7d222d07b60ff838903da22d6259816283db060c47c838901fa3df45fa81ed24711336050809d0312054c240c0a1013a09565f88dc51c02062c69541ff83fe131489780a1013a133446488a904aa1484470848111aa142432cce171d8e063c6a0448183fe44bc45482271335095619688b483ff0e2432c835902ae054c47c8255065a0c9c1c4865906ae218453f824306b20cbc186914b08461a748aa90ad22a2104c4b0857d0b1a18fc31985cd0ba225b42408b07169a2c740ff8c3692c32cac59f8b5512c22d224b4cb05161e2c2458b896184e6273c1c086bb1fa5196612a86db0cb2) (ReplayFast.packedGroup 6 0x222437845278de23e5c0a0440b808a4102204c38507ba11021e8c28906d90c861fe827306f237ca184c59b0b261b942af42c78942136c828415b82661e7a002c2f31fbe19840028001058e3cac43d4145808a489208cc4af0bca14940a28697023105162f284af240d04662f284af0a4a057404c815b04620cbc7b88bf313d2417c049804b05ca149c5f883090c6e051408c87630ace26320a2c4af02ba1794292815b046202647b883208233057404c82310456490c0fc807f07a20f7c1f387630e521c14321864b131a17c408c85630d661ad42048b51081605146118c2b185e2f4413d83832021102e20584071851051657a8375028a1e4c3ce8f8f112609ec3718c26881330346098c17182a2f3c6078409229209ec1ba87f282b71794257852502ba02643b185e5095e057404c852502b61aac096898d025a07842b58637221d21be026899c82b704b42f284af0a4a057404c886f0c96166c29a8a130ad6154c0f0804902b5284e509855297e717945f8852506d208c4209876317e614d4325859a97e715ac86685ce97e31324260851e966709f45994bef807a2fae277919a97d3411c80c4be789da175c3f6c0a70fda418a2d4c5a91e4d2f8e55e900322652f861798f6a97bf1a5c27b849720352f760c58e2097b713747ab4bd986ca0d840fa4bd789ee12648934baf975e1a1a5eacbaf05b60aea5d7c70f0e22201a43ec87d062d2ea60d282d311791ebe20183a3039a1ebc401446389b6118a5c2c819106a207c3b988150f023cfa4a7c5df1ec12186020894e820f0acc0838c7d0132099436d886092c3136c34e896096c301c424f809693f3122c4fc4b4f80be13bc01c848d22c1040e377810282db426c0e485a301a205b43c14981890e205440c8981106a175464c4b4ba3ae42c25a4cb4917d22fac39a8be696932d24604873d17f12d2639b874f17f907c66ff81f0966b3dd470c8a3894e3106c5384b33883648aa598c38b0da2045c7084b298d923e948134b218b56172258ec3ed1f75291e1ef91c8829b01641c7814d1f65290e3689130945f1b441c5835a825f04bc83e49cf87c211020a1c11d0a5603bc2ad8fa7028526b64d88aa90d0d266e15f921682b7056c037806d21a1056e0498095055e056a4cbc48901b925c616b8ac085fb08dc2fe86611ec60bf47af881d077a46da4b4c4f912e125862508f588f173e14682878a929f03443e9c237148605ac3ac87830fa602ec0b49044929b0acc519493f8ff2316462e4883910624da49ec30323a9244624a904e91db00cc47680a691f3137c88f48ed932e259a470c05f1fc51dae7a3876b10f52356477888b8e6e239a43eca590fbd20f60d58a38903700dc3e2c2970f891ffe2778fde8f9f122c0198ff08d732dec1db8b848d630bcc745887e8d5f171c20f812d0e4e1abc2b54605880e046c7c7455780be13bc0538c731e6632ba0b5c7d1046e2904007816b208914f624684cc88c3017c5074431976a2edc3958bb881c71a74488405981c60164302853c855b00fc2ab846081fb11542288552819b1c14403405980b203f489b815700b203f41c4825d044e0334156838901fa038c02c825d044e033421892388d431cac59e4689910e096a07ec0e307ba0f7c07e8b068313103c193844681fb038c1ee83e116ae03f430280e307ba2d5207ec0e307ba0f345a1818901c60f7459586ef0d82038c1da80fd02062004445825b87021b8a07ec0e307ba096c07183dd071203f458e41898b06181407183dd079a306461d8c3107021bbc0c4872b187906262c180e3079a0f7461883b50712456c2bb80fd04e230e460884030206047c3ff40fd8826089c2e280fd0e4e06241d381628c53392c6d78d388c3f131469745498a9234ba131c2631a0e33fc0c28d128c0b163402c863f01c60f741f08b57169a1d145a945d1860e35042468d2e89af140413f405980b2161c26b407d809601f226bc0e307ba2d541f08b5700b2160c26b45cd9a8e34bc2fe8d1c8b83011c05645378a6e0d5a2a4cdc9032239022a1d2191cb50316208840f01890d4624482e880b30d4402c85c101c60f741f08389044e2d545a38b4f16ae2d2435c845b0e561cfc5ac8b530aee3ecc5a5832f0a562cac2a1838111d22224371435180b21732083c2b3048101662e080e307ba0f7c1e683890da20d4402c816306b6086c21985d124720aa46598179168e2d3c5a18b0716922c7422d81671c0d016607183e10b8215f402c83dd079a0394083834f08d22d1c5a58b4f16ae2d0c5a4852b0d7e1bbc22d85491ce23b8441e85f710f90d462e086d101c60f741c4815706a20d6a2e0c58f0b811736071853d87ba14f21b3c367088d170607183dd0b1614f61f08b5716aa135e3a08b4c899b13bc802447981163a6a153cb5716aa096e3958b5881fb104423c923a819b3cb4223407d854e0ac202cc0e307be0f7403e80fd019a016412d40fd808e454a02cc38901c60f841e683df07ba01648ad807d01fa477c8e7817d0822472c2e481f508f3142c223425b81c60f7c1ee8b0701c60f841ee805922b601f407e80cd0d060e2434c869718fe111c208825b02ae12cc131835120f61332066c0e307c20f74341805922b601f407e91df239e033420886970a6d0d4615c824192da3cda07ec43302b501f602c80e300fa10cc91c407d80fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x246451282010772200c40741cf8e8e302c22d81998b1229920a0cae70213162446585811816233c22d863f11b5040e4b9845b12d5009e3a48743003200ac0c183c5060e03940a0882d15661714013810d123a0ebc1bd82051452040c481897c8207046c08186f11001009e0c18749028220b455985c5084603941e2874303de25f40fe819907fe04242b88a0d004e2a741b891431452047c3f28f9f0dfe22b47c787ab10222b2c2da81cf085e0bd44c6419983fa03941e28183003200ac08a83af14520fec0b38198828305042c3858d0b1e1af452d414181ca060c22b801908aa00ac688810f0b0216142b78c291a2e243c3b18a91191e18cc1bd8205133e047450f8aab04ea05041fd8a8e804f03941e28183003200ac506810d06e2450c3f28027020625f40f7c41f043a07ba183c30707ee060c4168ab30b8a0f1460584531b9e371462c8cff04c6228c6dc8bd51bbe057c6df8d3119923542451ccff08a6373c2118a490e861d1c60588a31bbe1a5c30048a384862acc2118c0b08a219ac0af85fd1b7e2b1c4c8830f05462b2c4c643f7860e0fdc0c184bf003202bc67f46bd9816345c53a863f08b62a9a2e8cac308b62a021fbc3070ba20f143a381830846302c00c802108a6373c6e283f107ee228c6dc8a2f193a1af46d6842d1b7e478c8e38dd68d7b302c2298dcf1b7228bc64e8a510d7a308a528c0a31bbe057c1724a2f8912325c6df82d515c9228e2298dcf181600841668dbf085a34c46d68d511ffe22b461345d183061d243a38c0b09a212fc26384530da2290c68788071146098c2e88dcf145e345c32586491846296c2448c9c945f114c6e78c0b0bca18068f18dd68ba312fc0c18d0f19fd0c1e0c187491816134425f84c708a618045738c7d0da2290c687880711462f7413183071a2e192c3248d391846296c2448c86860f12fc0c18d0f09a2131c52186d1100e228c1318bdd145e302c228802108a616342c485e514f635042e880ed14aa123418345d188a2114c2e889068c031d243008c7d0be216344fe80f114e918063a18423105a283407580f10c02160c54245f18be227dc0758908947730a45288a4d0e5e28ea6d7d1470229345e68b8adf0ea22ada68bc7470e922aba687ca2f223a290a577c6d718290ebe22b8455075e0d4c64745c5899e00ac0bf85c502f52ace55987430e6e2bba685d1a7115926ae4b180f112d509b60168019135609b24c8ca491322190c5648743158d341e01680190c7e192c4a04d058c9609aa671c46f0aea2a52664c021098e42540634cb788ae1144366861c995b115c228861d0c8e474a652c6cb1f25149e1bb80ef0a4d31f636780fc981f0064015810d022a089c2c38c0e98ef0f9445b4c738f7625a62568968834706840d18443226a10349044c59897e006405741fb82ce07ec6f74c43865a22da61ec4bf00320a6c0588c3b865a1112594c11b165117162e288ac98730064015810d0b06045261bc2a1130926764ce8d2e98631b542a94c2f88ae114c78c4c11982229243228a649823190431f8c109807300c5354c2998522bbc39e8ab698531d243988aba984f23ac39888ee95cf1d0c473482d905a2b9c3a78ab6984700640108f8c98330e0c8e24ab395d61cc45734903905a1d0c398909515d51af626884bf0c96191c340455f8d7a17a42af482d8e861d245594601923a1d0c481455f8c0220b42af4c1786c63dda60ac6f3100d27765348a6b0e5629ba4c6c98d13b926464c889ae9827163c04849ab8c8e09924c8c9910e8626aa608ca3114d21d0c53549f58066122c49b899313e92b6e26884cf072241e42214a4994922b7c56d874314892ffe5ff88e2981f303c5598ab70e7e2aba607cc0f15be1d2c5734c0f8e8a1d0456d4c0d94b629ac3a28a64981711447714c0998121cec3a38aee98132b8c3988ade980f1a644714c058e7623ba601c083123d29266018a4d0e7e2922601c74d0e8e2b9a5ffc8e70e7e23aa5fec4f3000928de0168019004200ac51544b5899e12d24e9c06914151f1e25f8019016202bc7c5912c85ef12fc00c80b0853712fc00c80b107c602ba149c293053600e45a7845d08be01a427786932046405c8108831106a233417b878110421dc482c886b146e274a302c6050f8e0a725fdc00b049107ce24381f31f112f563088bd4975f134425f82d5175d2fde8018cb697eb0574259905e97e708dc5e8c297237d074600580091e5e1e040e84bcf8d1e3ad225ac02b02f60f640c041d1837a12d206fc1d101bd2f062eb8ddc933b2f746e447b1933a1ec40ca8b51832633fa59fce9d05e63602599cb5316560c4459f48379782237213cc4f90a4a148c2bc883684ef09e413b8758942f0e4c599443f8822085c21f4a1381de1b1a4f5c6f307ce2a4a4f4c38d065e3eca4f3c3e1070a0c9c68748bd88461a3418a831285b30b6445e499d9c72344a155c36106c60d94155498d93d61d0c4f347b1931a1ec4695498d9c72342a449c5ad0a0243f243ec411081e23f2401c11b07fe3e3a191c40f0646111a3f9c11d204d1ebe330887c8e3319f438c477f84421dfa3d4c38d065210fa3cfd081015106660cc913a8abb0d7c426855c8f2f368c5ee8d068f27059c3d746f18f2e05020ccc8030f520662363c37522851ad60768a168be303c407688fe8acf1b1c1238c048abf) (ReplayFast.packedGroup 6 0x343c13140ab804e08040558581024205340ccc09711dd053621d8433076a08940158581044e133c10f817b072200842ba813106da09c41d988c3029a102445b414d8056006408784cf02f605344b188ff126a1ad44fb414d8056006408784bf015e133c0bd814d0f2e059c457414d9286249c478840306ea046c7a28a12824308940158019044e043c25f80af099e087c0bd85d504aa07f2055c201012e133c22a84c708a602ac1b48413082210340818433157628b44c185cf0da215ac50a8aa5077a3e42055c1db04020e4422080190056087405583e3081236bc14d83e3040231f401583cf099e05fc31f83b503b6302c0168019004205343358199126a232449c89430d861bbc22d870d10ca226c2c78121142623c20ccc68d097e131c22987970c92147c0cc8bdd0be2350469c821b090e26ac0b38a188333373c3008cfe829b18fc01680191a0a0b92055c20105ee18fc15d8c0b0042131c0a681830442085c1ef81a9018e09b44e289b9139223dc4ae86c3023631f44df80ef08b6114422985cd007e02ac3ba8821210e354484f8dce829b025c10081db0c7e06641c884d1099e00b400c802b08a60fd4368864b0c6619244038c2304d21c141ad814d021e26144e589bd11ee15bc04181c71381066601589d71a16066210ec02d00320084015820591c61d1451541db8402025c60584cf003200842638453087608741bc81db05ee31647c583290442085c8c18091053a30342bc830683b7025c10e8379087610d41008391097e1ca44fd8c7303b63c541b6820506e2302c016802108a60c7c1c5828c86e3134425f802d00421a1c340831f0c5e0a320edc4cf098e076c8a7420586e208121c5c29d0c7230321bccae30e8a2aea1b8c4d1097e1a1c1008c0b005a114c13686d1056a27ec8ab81170c8a303414ec29d0e1633a42448ef4853b488476342058876080404b84cf098e00ac70889d708320814110821703020a742b783078b961eea14ec019005621ca102c43b012e08741008e1113ae10646078204843b10ec21a82010722025c267802d00320084015863f065a0c9c197826905ee2cc410e829d042e275c3198419051a06041b681310ade21ca14ec019005633c4102841913ad0816267802b02fe081210ec2010c7e10ec016832d065e2cc417b821b044208042678019005605ec1158587022a081612a892c804f009c4634201804e231c4738741012e00b400c8021005628ac3a081fd030607e4267802b043e089c0bd88af11de229c10081991185080608d86ef077e1e4c2da87ba83fb28dc11288aa8333104c1d94097812e23ac39588e682830e1420683cd0885040e26884cf081a033204bc71d0206025c0a085810332073c0fe8a11181615d42c4858d154229ac48f845b06ea2b24323862f135e050c56941cf8b02073a0fec72d012e05042c08199181628242ba85890b1a2a6453289190ba20dd4323862f13522b440a1c08308de050a0ccca890e5a2a020a0c1410e5a1cbc557414195be1ce455b40978c9218fc0a08ac90e3a302c26780190042131c2298a6b08b62a240fe86330c96161c2b78ab715a626bc04b8c03154217242db846f19b5050631f81030e3a1cbc0a08aa70b02073c2c6863f1402162452f858114f20064010802b08a6244c08980ef0c66192c55f80971346020c6718c9a82831924397871d099e006401084c708a605040cc81fd14ea161c2b7890f0c962a442e48633133e025c08e8aab01060dfc237827521e2336c435871f0ff507f6081871d0b02073c2c6858113ee07f4123820083fb16042ba8a730c7e07f4100c64b133107f6484802d00320084229828f010609ac04b8cb908de18cc53e419994b6160452a41418e5e040c38e8c0b0a7e116c52d86330c9629844ca81cf13e605042ba8a568283091c1b982750e5e302c22d8a5b0d7e1bac29581990ed21f340a08345053a241c1da830d08ed073e26884cf003200ac2c686d1100e1c1420683cd205e043c52141998bd21a920a0cc0b08b61da43ce8a130fe626f41da81f91875040e38e80271816293451d872d0b02291451a863f0b1228fc22d8a30804f302c21180270e3a1cc451d8ab3181216242c0863f14d62a2422d8ac8804f23ac22b84530e92009c57381410206252c6148d171e322b2c31f8aab0d4e1bfc553864b143e267c1dc837904ea192452d86bd0b0e243c041856713fa0e2c08583591a0e0d6a081c14115ce302c2c081cf0332162461781ef0aea107456590950e521ba437f85b50b1a192c0fe810307fe08144cc8a7d12120804539420588b6268c55f8913152a08061bc8275023a11bc2ae41fd932a295452f890714ae2864530837904ea1b0408e852b07f642ca0ccc1cf0e8e302c2e88198839f1d1c211845708aa191c366862f0b1a18fc6048a81135224645688575191e0de413a8a99144a14ac08e83fb06be21342ad846f182105065738c0b0282073c2c090951812162431f81ef94de2b3422d8a8c839f1d242298c291a2e277c3578a910c96345c4cf837904e60c3c319863f0c922aac5538a5b0d7a11bc2c38623121e21ac3e6914482832b9c3a481411a2e277c4b7864b133e0c3c68b864914b61af42c3890f0236020c190414182822b9c3a3845708aa30244f289790b020ff454081cf1586191c36689a90b1a323c1bc8273061e)) (q (ReplayFast.packedGroup 6 0x71c0cc8c14838f04b439b88ee83470fac7f440fd91ce1b140968021004e1b8c4448f9f11d20d1c1e0825b128e073c4e040218042009c46388e301fa1d3447386cb182903f601088c7180a238a069c02101fa231c06988d681fb009c36580fd11ad066636b88be825b008446340fd8042231c013873d0299034e3a788e680571a5c38d402181fa06640158385088203f4013802b070a0874477892f0332008446780d3115612fc00c80af099e1154263845306d2104420b85d3115e15ac14d88d2805704b40138021119e1b54069802a833304b40138021119e1b5406983e10057114400c845500561f2c2a9412d804e03f463b844481fb009c0cc86d5182a23bc0e384c703460cbc196802703321b5460a80fd0032034c22b802d08aa00ac39a88e70c7e161c2b7868b0d662c848a08c37021a229c09688bf115603ac6dd41c781fa235a0d1c1a301fa071c46b41a3804e066436a814d982a23ba07ec021119e034c01384d1097e114422a86d50aa630e41f0914115361c6a069c027003200ac1f3814d03b603f42d980d30f8e068c81790ad0886044c1c889eb11de239c3998c0681fb03f446b41db829a1e6c01341a387ce133c2068411241103f60fe81db029a009c1f38199036a1b5407e84cf03461cd41c888e683fb009c1f3802111de1bcc54988ce83b7053401383e7097e006405881990daa30f40ed81c711dd076e7d18444838f1ce447141998042233a0a6c14d004e0f9c0c18021119e07f4471873915261bcc477414d804e0f9c7f488b681a7009c1f382250b661f1c0dc4021804e3f9460581db051e14fc22988ef053a235c06988e30e66239c2c680210b1215d445381411196234c041862f038e237a069c53f053a235c60581db004e115c228814311ce0e0406986d30cee1874320862d0486232c46f814d04ea221c4478c791fda0a7c244862481a714fc14e88d71816236c0a080d3117606648a4863511bd066629f814311ce009c63c8887033222dc453832d07ca11da069c53f0286239c0ed86bb051e009c193840f13ce0bdc45f82a1114e1b247e180d28287050c605429d98161cd439c88e711c618fc3248140825b04b414e41db8a7e009c4598fe511de0c1c4718c0b0e66239c32781da860f190c605864d02810aee24482ba825b16d42db812d11a50bde1138f4c8577121c66142a1916622fc12388da853b16ec457429b8b7a0c72096c45508a604b42b54021803200846098094851b107418141d1830e0742138c039218109b634a8bce84b71aec85c421d8826273a102c4e522f1033628280cc81571cec055420197ba1f220fdc03f08bd07b63048cce839f0fbc7f44199870629720c4c217148d053635d825a82430a140f6410380f644aa040c4a510dd00060008080819b19ac67240ab8d1a2872013c8eb019a009c0168019004200ac47387411455025e0bf8262804f040c2c5809711de05340dd8121004e02ac6218445031244b41e784b5114e230c0fd88aa831303344e880270156048462181cf1f660e144f4836f0d6e009c0558445076a040c09086350c821b8c4e48887111231e47cf8189134a45244c44189854223341a28a04829b025c4779095115d040e08180cd11cd040e081873f11c504860668bfe8207033401380ab012e302c090838d065e27a431b8323088e2bac56b89ed0822103408186b704f6260c516864303de1b7450a837720220812090c0cd004e02ac09081991166232c3168413181600b40108201071e15dc0c48fb3051a0c341b6812311ce1adc2c1814d043a3e1c344421d9faa122446988af0eca233a100c62d11ce1adc1c0820104e608747d98445070a229c37188891f3e0ed445f88b70d8e0f8c07588aa843b0c3481d88a684031adc100830d064e23ec4f08275207508061c086b71f6611141c283b5039e276447d86e3111226d47cf83e30d8e03ac49841cf9f660d8c20983028243033401380ab012e302c0908aeb03de2b344ee89b30d6e073c0c489ed04e6080450a86dd0b06040c4918447061a40ea100c247040208162c18922840330640418776839f2b3457589b3071e0e144918a151832020c123888f0cae3fb4617860d13d9048609080270156033422283b504020e1447388b311b6252445f41219886009a066cc0b019a160409081438c7e16240a04121819a160401383910156025c605812115b6110c20988070d9a16240f74121819a16240668581004e025c6058121039e2e7c0f78a8d142a191c31785750b1a26cc56b8aa512460dcc0a141218156009c06683911f66302c5d782050b02087418f8141019a009c20980ab0d9a32b481785c5024222aa10ecbaf066a0b3465b8140840b160460581db8c8e050646d88cb08b6233a066c02d003200840158205019a192446540cd804e0e4424281db043a18fc01380ab012e302c26884cf03de285436781410199087601380ab0403310c7d941db890a009c1c880ab0c7e025c60581db0a7e116c10081ee83b712140138391015618fc04b8c0b03b6161c0f78fb3065a26fa0edc027072202ac04b821d03b6248c7d9832d11ed0876242863f1816115c35386cf03de0c247c141db804e0e4405581890c7e025c32588070c662b6c1da88b303b62b34100cfb3065a27220edc3750106159c0a6c27304ea2782090c4bf003200ac2c0858d021e) (ReplayFast.packedGroup 6 0x142c75741c389c61edc25590c90d263654023806b03850fde78783f59dc60f862758487008a0f821d9c0470a0a35a4285806b1fb639a4738869309c612ac3db90c9038724ec04986310c8615c45df8b9908de2eaa05ece5d017a3a24675848b1e1e144c2458069245e00dc2758831106a1e044108771144e444c0e191ab208641bc13d82990ff621ac4278620827f04ec53640bd817a397474483b319d63c3c2458513006e018c245830d106620d43e88771011204fc04343b39cba33ac78783b30ee220d48118eae8767018c2458d5d030e36fc7018e96875f199441340e5890e018c01c8c67235602244ed845e817b397407283b3075e02f21e2c547040611821d7c48700d248bc1d78cb4817b121c1868cbb1d0e00e405e8512876739741e283b287c317f41efc68f23810f16022830d090e3c3c2fe918f19d6207440f80630ebe1dcc5078089027f04fc09c829104b50ece65d8e8700721a3c14243b1a1ca117c0c385450ed9034e01c869301a503967448487048e01a491784eb01ca0ebc64c8ceb07660f143b7876d040614a43c08821141e3eac87243af90660ebc294918f19d10396243824700d248bc27580e50762326467583c504060efc50785fd1e150f160228547211617f414b8eac848f14140458d931e2e35c20d6c0151fb904d609a8be5026a35241e28e5d07be121c16b869907ea06b4123915f1e19091e1da8e5d10621e0412380691b8e0f82123c8350ee2121c72e8505192635a46c88063007231d404485d9102e38442f3824718590fd62da8cb507c33a2467583af8072018c24384eb106620c441a852910421dc4872845f208646b46ae85ff10ad06b665a8487106a1dc41d78ecd035a0f8403483b11aba33aa1f0cc9322ea35421d7ce6d035a0eba1efc487089a3a246758f8b008a018c11b8011009e37846ae829d0ede457c0078f0d01a2479471043cd890e36540348789245e0f2e1df8f0c878f3fec85a4135826a35241e2cadd1dc50ec62438069245e01142758833106214a43c0882108be1174889909f0bfe211a14ac69523cd04d609a80451d1104d672e83b11d12352475783c11bc217742438c99106620e441d87b30a5223943dc845f08ba17fc2fc85411df23b3434a842503260d0487587e3100a0f1c10983cb052a09cc20386ef02690f0624389a11b2a01a49178f0d077e17743c443bf837606f48038e2087630ec41ddc6951d5d0ece0318f551aba36fa1d8ce8919d6479c41a87711eaa3aba1d7ccbb1b7204ec138438b9a4634747aa8c86870b12a4026855102ae224404c8a6304ba044a1c1c4a902ae298c4804019803229c2097c019025d0e0600c86f486fb006426c402f803200ba1bdc4a919190de634991f486ef0b6c86d43758566142c16886990c22400419a807d1e810dce87f885486e3121c003436f8d2a478a1a4c2bf09560d2404c435b86ba2dc21a3c5c31915002e179800a868b0d042548a4f05430a845b8432f868228e40c184e3057e12ac3db8099219217cc099853f065b03d43c88002864f121c330806909d611348f39021106620c417c876714822084337867120b6427c2fa85fb1e261c2429843238bae1ed40b9c9330a21002e1cf85a3039234643c187a10fa2002c0b9431d89d6121c184c695210621fa005c00b05890c1e38183b085ef0e7c11b883310621ef43d982c904920aee18783c68543153c1ae429f8d1e1c2c3c6885a82371a3c08d429d806e20cc41888350a521dc422f845d011209144af429b831a05b2149c5d71ac10a2e80b827b09164424266837f0c090a16275848b089a216c80b91c1208244244198831106a17a42fd88cd148220843b8886310d214b4821827110a2213408e8558846b018c275848b089a216c88491c110660a3c2f9823484b708dc3308401204908ee34a8bb2824314740908652843b13ac24591c12082328480b411b80be13bc01b910b099a143c8108291053220cc41887670fa21e0405d811b080e1d5c11b8661208a19c433786ef0d7e17dc428844f001e14cc52040bd80be13bc41888350f021dc405e80bb20de367417d82f9023622c20fec6dd070e0d6a0fac6d912ed07be27d918682571a3c28841238032036c0278f3902f6105c0fa8bd9024604ac68888a5021903ee3988737179103de15d8e9f091a3302001c0fb000603da0edcb83162a0eec5bc41c780320a14145802e8333006420e823a830f122c7a9414d830e2ba48634143892a42c20a0c3e9148504b647a8936821300f46d940fd89d632647fa847281e300e429e40d385264422016c6cb0e25009e38782e0804300fc68d40198042034c0848019119e009c36a8c1511aa04b200cc53f18160064069802d0b1a03c40a0402d8032034c016857501fa03c429f812d1816236c0f7845b0e6e29a207ec0d3004e115422986f3122d03c6096888b004e1b4c0a6402d803214fc01080d30286165a00cc12d01a616242b9858b00320dec1be891c8033009c00c802d0da6236a016c12d004200b439b8641158d00b60108027182a190456640198042009c07e801901e203bc47881cf11ed006607e80e50be60084013802d00320664506891d0dae03b44aa81cf07da23cc1ae838704d106660968737038e04b439b8198838f009c47f8aef1245066601380ed11de22ac45f86f3163903f601380fd11ce))) (q (q (ReplayFast.packedGroup 6 0x92416582f105de0cfc1a186650cc6270a0b8c04701a23b8420b9053063a3de46ac8e971d7239c40c18341073e010411b83491afa343476f85a302e21e9c3e1875f1016092415d82c4869301042268069069212e423040fd81fa3b8a150c341054109667ba84a91466096450d42d983560b621aac3451d210c9e0208047063a38dc6fe431d8356378a150c4a70542432217bc6931d790a163db84ab0682184c1ad427b9eea20f478d427780823e8211ac83d23250876188906e81fb028c072821d04f60144142910101fa08d46ab8e010a160a7c6534235859e014406984eb1bc2010c068868f238208d42f9844319d503f613d828514fe0144880821d01a603f4700868f064d03f6034818309d611346f0804301a20c7434791e7204247048208831106a09dc2a288210f1203f48d9909e850b09ec10e82850273465409c4285848619ac6fb868f051646541e6427b843a0f8474441cd99d6011c28591010509047e7e58a2720b6427c203827b023e073435187ac843b1064069821d05ee368c70f8df505ae3fe4700834116820d5434c91f885ef087417b806301a611342278ddf1d0e034414e8c99001e364c4ea83478bae3c2a007c44d00c6034c6ef8e87053a326401c800f170a1152007c44d00c6034c6ef829d193200e41698ecb046e0d04558800f068e3d7a227c21d05ee10bc2278e8900c610bc01c844d053a479c34682d71ff23e2c00880d308a6115c7ff8f0c88af35dc8fc834106aa2d02229cff9089a168c2308ecc889f034474482d700722e1422f90e500c6113414e8453193110be0698de0843b0bdc01c821d1bf210bc6fa421d85ee018c228844d043a3ab4743829d0529087617b845708a2113c734821d05ed113e06880630072113414e845d052a3aac6b88ff923aa3a44176844e88bb113403180390b4611747fc8e9108c306340688237073e1d643d1895a88bb034401c8bf288af114422b8e69043b1a5410e445781a2018c226829d1932115c5a78eae88af00e4031844d08ab439422f84539f420d1a228c03901a636e46df842f852e1a5488443478f06208c7d542f7a48e0bda18ec069068d0bde17b8cc501a636fc7568e691ff210bc74842f781a61414226831d01163fe417b8d0d1ffe4754653805d05da32ec64e8ccb008a0344227c39f046e355217bc31d230a14140458ff901a6329c65d8c9d19960d040c6804505ee33b464c442f868212cc9228f26863b0c740698c93008e35446c98d6909ca3fe46ac80b11aee0d042598f27244e2dc2211c039169e21fc872845f0f0a1b143b8882510b241ba1d8c3b1193110366fb8e96879b14140458cc5192637dc67443b180722d3c1d843bf85e61a547f141359d2e1a4c03480b7167e408409a8485236a39c2142cd691aee0bf46be41c3890e122c66940d381460394282828501a6413484e84e503863ba424380b713f63ad418282f31e1106be4fd8ce881a70a1406981af19d10a1606980a301ca0a1482683bf090a121c6c58cd6877f0a1405180e501363a0406983bf13f632f417e8ccc877f41344fd8cd6850b028c07280d30cd614147578ceb209a3b8c2438fdb077d034e05180e509160a1470180d31d02026c1e2cee307833a2417e8ecc81a7380c0d7850508460a1470180d2851700e4031848b09d6143c81091c120820a2c41885450f11034e2458eaf1b2a034c77143bf9bee3652142cf0f035f028c81880e4827319ac282808b192635c401c86930509039605e80e5035e352472e91771b2a01a47718487245e3c3409c8ceb05720f046f080431bee3abc1678753097a13044c0845f0be610ba09cc069090e48bc786840d007237841e683bf078a3f2c2fd87830f0a14a43b8813921c9110e15c842f92da48b20d7c0bd08323522072c0bd035e03946a444218072205a072d177083219ac72e82430a0a3c3477185d9229a022c64c8ceb061a20cc41880e5106910667bc8f0e81cb14a4410877101c9080e2559230835f02f46a484210406138c0d784190853142c67544198cd61404282808b0831108610181af1cba108414fc661053d10862108de10d1e3452210c42109c619ac282842381163b8a101c1af22ee14143358ee30ea6022a0d7c1af040510668f48cd2882f13942718ee0840745dc77141af9cba1774282914d048639741fb8cea82731764243840d1b3a080c09c8fcb108e06ba1a4c34910fd087601c821d2211103e01b8c68881b010c03484871aba04ec3b7876d141e430c294854520e9100e2758487008a4702200c42d08523a421ffc731178d0ff606287a8878f0f1c89f43f780c6122c2758039193203f46338833106204ec294882121ca117c42f8470826b3a2c51340bd826a02f46a443f585461c621a4c2f314b21e0a197c2d3034a17020e1cd9b1fb63ba207acd6b1fb639ca05ec0bd1cba070c07a83f51d121ac475783491eea3784169832f1d990fd607a83f51d110ece2758487105103d674383b309c612ac3db80f51d5a0d2451c8b351bbe06941978eca81eb17cc03484eb089a08dc43d82f30f061ef43e882c5073639546ef804114ce03d40078e1f1d96033c4ff81a502fd0ece03484eb1dc2121c022922f196a20cc41885290f02208422e845f144e444c82d909f10963c820e1c0bd1e1e0ecc1fb81c307f635c41a48f751aa20b4c1978d7687f7) (ReplayFast.packedGroup 6 0x59205ec733173d001e05e830d019e368400380e7025b362408ec48709d61dd43bc88210ee2206486f8967235a438c0fd827506fe17a4362900881cf001c05e80cf090e308406e4007819e001c6c480cf132620cc65a4007819e39740038d89025a121c275806308e211343ba87790ee220644b391ad21c607ec14c8245023a14ac2ff895f0f29001e05e80cf090e03740038d89132620cc64c89d519d9033e744818701ce3b8c0c380cf02d231fc6754169831600f405387750f02370c7e581bb0efa1d7c034844d1e1e388433085ad046e05a4165418b807a029c3ba878110ce264c41984eb02723c2a0b4c7550736369a067c1871dc602f472e89fb007a029c3ba87811f96289c3bc878f0efa1f0c18680cf18d62ae45ca853f193a332c11b82f90682000c3cc8248819f27ec01e80a70eea1e047e581bb0efa1d7c03484eb089a33a411b8661208a1d543fb839b02d2033c2ce8181194d039e245907f01cd061e05e8ee3030e122c275818b03861a3c78741c3891648da0c5c699126e018c6578775051e20848b68f4e830f02f42148ee3030e31fc6494187817a061c27581711b25061e9238e5c82e3406408fc993106604e2001c341032e000a073c069007a13ac22680a70fde1dd43c088211f96427c2dc8557023e062c57040bd9d5e061c073869502e2061c00791e7106a1dc41c581cd02e2061c05e91e71072239424381c2839b05c4201818708b2003c2e641c389663c9c5cc8b47051e192c33d831b17361d0c5ce41af9b121de43b887751042121c839875b0d8a13ac01f837910b2259a0c3c36f02e33abc77181651d1205c463f8f0f030e397401e84eb0bba1fb20c3c4ab18fe013480c87750f02061c4c5887f1b35061e255804d13161ac46ca417193f233aa0b2c00f1a9104e63478de6826b1d1c10940e7801e347206bc69501ad039634785d717d5035e2ee8bea811b398423a408989d60012007c0a3001e039c04680d7026a039c044808d001e028c0728fc5027209c47564139833a24846a78d92826b039c044808d001e090c05180e5033a24840698d4f1b263ab4674917708463b82073c00f014603948ca848512ca070a044c00f0146023404480d781ca034e0ce8a7e8113028c0728089001e04e400791950112003c3358243079a37dc1424089814603940468921001e02248bb8d7c811310340078965090a0222007c0d30146003c242848b090e039406b8e711b92334c023898b13f63c9c6be8e97051e04d4770817101cd04d606b800f090e121405180e50916334c0ae8047131635f44fd813481af028c00780e50916035c14589fb001e028c072848b01ae09ec14540d78146039406b89fb001e122c67540d78146035c07240e79f8a0c9c7ad887e811345dc007c0e7001e023406980a301ca24840ce8d510082059418680d51a7a35f46c9918f103a205440f81cd0ebe20843b98063235646b40448275027a096a0b2c08d0146039449080e7001e05946498fd91f8a091c6be4165801e023405180e5124235c4073840f030e364c3b8883515ba0a546be40e7801e02340518d691242039206ac19d1471003e05180e502ca02340ce80d51a7a06bc046819d01aa34f40b28a391dc2034c6ef80431d0e01a4275844d001e0a7428685d513de14a487280e708bd059604681f902ca3a24148808d053f067451c8ee28523463c40a8b27052103567578df701aa2b7478742918f02208408f40d59d5e0354787808d1f8a33aa06ac0d522b239c206ac451084601a422680d485172b74674427189d60c22073c54501ce1db413842858d1e0a2a07ec4791ae5035614e83b0811b028c07280fd011a096406a8e8881af19ac11a40d581fa023451c81ab01a6090c2178291085e010406a80fd011a28e40d584e301a613ac22680d101ae0a7c28582851aee01a43e9428584860a1214fc24301a60d5206bc24301aa19ac07e830d0469035604680fd01aa457463f8e8681ab035407e808d147206ac069824301ae0a461a28e0081af035402080fd011a28e40d5844d01a2035c829850b1d96364c11b839f00d20aea06bc24301fa09ec04640d581fa02340698c7f1bbd023607e805301aa02341869101235e035c1488e6d053e32ea148c0fd01a633ac14882a11c010a46031804109d61134068823702d621848df875d0ede0a64148875f010e096e09b825a81af03f404680532202035406982c91939023606a80fd011a37e4653840f22ee37d2046c0d501fa13ac22682ef011a035c16c91771cd10b6601a80630cc213ac22690230d260bdc4198831106a405c87385a30b4e16943b388210ee217a46429043010e1afc7a540d7998a32ec34982f71bee0b6428785a31926332c4188ce7031a0e7c87991d4811b0bbc046883d01ad0236177883d008203442758cc519961a4c0c683410a1e20cc0468cef01f10bbe0698dbf193a103c6dc82d905930a7c6e240d581fa014c069844d01aa44047c591af1d96387c6748ddf1d0e018c01a82c581a20e7c11b82bb88c21d7425c910281ab03f406a8add1c3d035607e80d501a20aec6748ead006a2fcc8bb8e8685772b7407e40d7806a018c068844d046e2fcc3ae8e910ebe0e7c1fc846081ab014c0698dbf193a377c18e8dc5073e28e47bc81831b7208dc01b8297030e2f443b7876d01aa035c3de87d10592)) (q (ReplayFast.packedGroup 6 0x61a13cc30f0641041e0258106840f177c13c416586d64812005c1650016081a0b2c1c31dda13d46c1400b801636243fe87751dda360c70686591119002e6948d3b19e6002c69040258572012c00d802502ca09aa1fcc42706260b161888b5c84330b145c3418b9486062c84783f702fe060410c8b810ea21ce45c943f784aa06dc66e43e19dd633647508d8503861a5417988e0879b3bac7698cd9105634e21e1cd3701ba3b421dfceeb12a23b4a07fc18b01fe290a1dec6a90d5a1c521dcc5d71de50ede5cc8b870e8e2e721d8c8991e8504c62b181308017002c68142ef854a109c1778c55115a1cbc62b41798762062c0bc43b1831641b2177c42705dd0ebe29d812e82f305e412a42c985922e72097c12f0ad50e6e38886de871701c424e8cbe86f70dc41bd8efe861331b41848c6e85e30bc41c587470e9a2f221c5cb8f0e7e2e421bfc7d510ba41743a78bca86f7176c729437996322c443a48b0a86e317748f9436f8bae33b46c88f231a890d6e2358b1886ab3aac2eb8ea686972e245d9873b17710d163a5873917950d0e6e58fc906d90cfe5c68b8307722f12193cb8d07fe2f12184c72b18e10be65858b170e6e2c6a15dc2bb05ef0bdc3a6873b17950a461488ec685ef2f0c39b8bc685e32f145e18743171907ce05081f285df311c62283bd18a905ce7638e911d920c6c276817285b31d4439c8c5c81f7470c07d90a1171d0b3659d86a116710b2e241857308fd0b265cd872b173d0b165cc873b173d0aee5c68b8f0e662e4a150c079153d0a6672f86b907720f0c5b642919a82065c6eb42858f7e3502055c7f9127e1c84055873f18b509ee38183ac80031f0c3c7800084bb107c80f425b8be620fa0cacb4116860edc5a240cd838a06540664249995240da0f8c1f1018d09161478878828f01c40a3408980920222120c03d064a093c29f8874847313bc1df42079af63a4c75b8e0500163b5207cc341032e03e2101c69517d507ce0db82551151070e27684ef1b0d06be7268e1682f712f42648d9f0d0103e65fd80f880830104162416594f6374c422411d823a3b6a096c6d515461be4651411d9cae0372066c5db241902a60a982db015200a4852408d835634f2044c0a101b600ba031c3810e29003e00e8178800f05940078033019a029c34680070112185c0b2800f00c6122c275808c819b05943e7800e811b1dd43bc88210ee2249486f400f801e33aa044c007048a0c34044808d02ca090c4fa408d811202dc007816519a638ec0b2800f1a623312044cee30112059424382e91e1e02242438165011a037400380cd061a121c0b282e9023a32d40038243106a1dc41fb8207235904760b28007048604747c4408d811205940078c93147a0232066d10d1cb90236003800f090e05941748ce9193244344e640899dc605942758487007e02240468379019a35c2046c08902ca001c121812d02ca001c12181ae8113003c0b291e30d2a3312007c089052205ec0b2827b01123684003800f03f2023411c417b800e022413d8165001e13ac0bd81c3129a1ec4165417b800e022415982cd02f6070e044829102ca09ec0448da1038606446e641c3811208e4148417b8956185c12040a9869e06a48364089800e1fac044408d832a060c0ab808d1d72055c77e861e811b12a42a88901050a224412e81ac8113001c0b281f3011a0224255817b17ba065c0c880a882f702246df40a99d22397415c815d04b606b48d44089811a060c0f98165000e12ac30b87b7098202245ee819703223fac72e877503861e0415c815d14f606b430c896d02f605fc0dd83d51f9635da044c089000e07cc1018d50811b13ac0f984ab000e185c87a82b9049201a40b280a9007602943ba8821011a264c4198db303760b6413d82990baa04aa054c0a91b7d09260f9800701520b640e18d70847313ac0b282c904f502a60f9827b000e05942758693057602a4242877513261e04410883320c6175411c80691f9606ec15c86170f6e43d425e84c1011a172c12482998572057453d85990c3225b40a08a4307ba255a124ce5d243a3c3211cc16504f602a43bc878f09d60aec24281f3000e0ae430b90f50a7e0b64124803b02ba0a6411c8a7a853313ac0b2827b057602a43ba89931066001c0e186170f6e12f424290f50572418c2ea882102ba29ec02e808d2096175c6c8408d8aaa15bc0464249800e070c6a842478272397211cc06b215208e46ab41c7838e18aa0f9c2471d2e07cc044c27b01120592123c1f30bd605920f9c2491d2e09240f98007001e152414c8485048d0a6613d816509d60de401d8dc8849309ec335816509d61414243829883e7059415081f31d2e0924150c00705421214243824705b309ec0b284eb05973974164c11f01510a8613d84eb02ca0aec1508e9685771a4c3cf42a18cd613ac2828299807e022c1bc8d70852327ec72e427b84f63c3c003837b05210a567e690fa85233b8c1b88164851706446f0427b848a09ec78742858aa2055c088427b86f6001a13ac1951d9909c663d8f6c84b70ae402584b302ba29ec832806f08720d2c5fb4245848a3b8a124caed02c9091e7dc8d7c848b3abc34a91e302c9084e2d083ae839b32342bf8ace838712ac7dc418b802a428a0c3c667244505a6644850b19f1039e8ce8d56819f10a46ca4007800e) (ReplayFast.packedGroup 6 0x13b434a8ee31ff202a46a440df9e06002c06f80e081ef16a444240018682168c230839f031a256c3d380010f4503860708ee31d5e039c1218d49124240c416b8f8b002247f41d58ecd1c4237848fc839f068205dc61540e181c23abc07380f709ca1d4c74440e78a1613b42eb8ceb091a1ff206fc00b0bae039c07f8eaf05aa10ec7b782ff06023e6c19d828f0a16037c11b91f921222af466f8ac1090e1f6206fc48d01be0aea07fce9d05aa10ec7b78f9b168a2d6439d8b5281cf002c0738eae81ef443468f40e7a21a3a22070ce9d221a39d2005cf0300163c32009c2972249002e00580131b2a3abc34a84ed1ff23b34179832280173c34009800b1dc63a246ca8d49017b01142eb82031d5d004e781801300163a247718f0d09ca34f40ce8f810bae36548298ceb09da112c246805f1ffa14340e4829d1b49004e4fd8f031dc6004c6a440a9947a1442009c82b19d5002e7bc919501ce042c308800b05b602a47de8aa900260d1415d8225043e1fc417891510cb202f434a8b83164a059c8ff8d08817b08c421080bc802719fc18286cb0e2a3c0c00983810a06126c757869517762d9c5cc8b3f091a116c67681311745037e1a58589043102a6085800b05b619fc30880e71f7a2aa4054834505ee0aec2ea8225043e089c49787f105e20a440bc828f1d5e1a540ed8172815307cc33c83051552090c0fc86cb14861c542a986f90dee0e0428180a90722126c220841101be05f40c08183044a088407f828f01c23c0c0b78ced091a0dba070cb2315f62e845948b7481bf0c140db825516122c4c5878127161902a61fb80df03aa09bc0a0811c8017039c0858fbd01c23ef4308900b1552045c3f88f0701ee0d142ea821f01520c4c0038121001602f624d80bc8243108434a8b5281ef184480581170fe23c1c7de8ac115521b2c1c880a90cf2110460b871506d2104435680f7051e193c31d81211e05049e22d8b3e81ef0c14599896d06aa105c093856b0c5603dc0058655000e162412f8ea8824f126c09382ef1761045e02a83050c222b0455482bb0d9602a438a86ad022e0a3c327863b1e060aec090c00707c211ec2ba820c822f0aec599896d05620d541a5858905de4682070c6111582402c073810b1552038415d8345125e1fc4112821f04ce05f414782b70552048408b843304aa0bc2090c12107523a9a08bc49b068503863088ac101ce042c36586e7022e24bc1339035051e0aa4327863b08fe061c07086790882154c1b4856b07c2001c1488b07044a08842c940e18e1e10cc359836d01c2087c09083a906aa062c5cb4121800e0f8208bc10b0d961844560811714861c5413390350df2193c31d847f032a0b1208bc61102161b2c560900b01ce0c14554870f022e193c31d8219030e1acc09083bf000e0ea40c5c0f71d2904862b0847a822f1b2c5998267196625b41aa811707da05fc1a58cdd0b120bbc4ce80f7043104760c58e9081cf3ef407341178df20f5c38a40e782160b4430880e7056a47c421d843d086a045c11e830b0669039e08582d1056a47c4308920b201640cc1ba83331086047464f811711e63c1c09082b506660bb40d7884323e2045c11e830b08361c54356896d01cd06be76382851a8608b405281af0ee908b6019803f19a1039e003833f1552195431582ef045a060c073828906ee175c6a2437798be312c39d8c60851334bc2468c8681cf47ec07380331b55039e05287750f020a240738d768513254c05f8ca70392339a08ec2b505a2184490583751bb20a2428e848509360ddc6a0811d07850dde00383cc85130ad4199896d06ee350408e8289090a126c1e14377856a001c144833f89360f32144c65505120c2c20d83cd045b0bbc23e857d04590c4e1a28225043e05f432c82f1962e2c543998b1a85b335248ec8bdd1bc105be2eb8ede826316045d9410b9f7a436c8f782dd021604c40b7823107520c1400383b90d2a14441898b66826347bc3088eaf02621a5478141318f760c145dd8bc516ce2f1c59f872b0e5e2f0c5d985811746126c22d8b988217436c16e837723de0cfc30891ef060a042c34089b10c220b641bb91ef21b60bc41db834b02620d5412b8140876f134c2c0857505de1b9400e8848867f0b140b78231067e0ea677884031db90cfe2138305000e0ee434a851118820c4e4198b3f1326362469c42c59d8e08ee0038ec484633a9c0f6c0071d41042e26190db23de0c1416e861105b20ddc08181ed080a042a0a0c313081a22f4162410b860a042c456849b046205041db423185e2314c31d829908f63b1c74882a50aea08ea0a0c1411d8e3a9c1fc833e8283103c38b8e9c82170bc424d86e7068608c42c38581046604c4085814084630bc4372849b0982313411886b30ac235e2118c49b04320bc426184c10e0a0ea43f483f702a608c42ba847b0c76108c7638edb1d4e116c2138b8a88470c1420784218e2e105e1828b3f1ade2c7a207c3130d2a10365c6830f16cd101624f804b057240f428e44039a8634c46c7427b84f60eac050837c826304c41a542ef8aea162423e42d9897a3192098c2d905de0d52070c0e1200604c21a2c403068a2f0c39a8bc688072ee45da8733176502f65cc80bd17350ffe246842084eb09d472e43af802a0eba16cc74505b10c862028e38838713ac0e141878c16)))) (q (q (q (ReplayFast.packedGroup 6 0xe2c77b40619e06087c7da8f0d017a3a2202bc69f0017002c63f80568017018402b8fb50015018603081ed00c23a9a056c03b032e3da2030c05718fe015c0058d0d00c21a540038305113e2d9a030c057001602b47bc8060815b02b402b800b1a1a011c2728fc5063a42747638d8d1d063bc470d83491bb502b602b800b00c334341d4405780c2015c7564061815a01840a280570502364c026838b051e3ed41a3869509de03d20a2c0ad00ae061a056cf0100af018402b8259028a0184056805703da057402681d4828b3a9c056c0610f8205740568057009a001c0ea822d031502b603087c11b1a05a47da817880af018411a8061028a0a0405680571f6a0d54691868f1cd200f45f58d70828b02b402b81ec815b3a9c02bc0571a9101b627784ed19ed015e03087c102ba3c0c348800700da02b407e807121aa3ed40a28a970aa2015c25e88910c620b2a0a2ce851b7200ec5f340fd800e39da056c7c102ba1a4401e8be7015a43547da828f17c23642056c0070f8208b2036c1a70e1639b401e80ac80c303f475680fd1d2e01b407e8061028a404c38d868f2026384c748414580da1a3c07e80611be239a41d98ea081fb03f4030806d1be2061a07ec06101fa404c0368df1028903f6036806101fa37c40544145800e1a5438d8bc50e163afa07ecfdb0d2a37c407e8f27051e05142438d690cc237020a2c1451acd03f6793828f17ea017411c406180da01841138e9b01fa001c7518d25007e3ed475885d704da2faa113c0611d3a01846938fdb00da01846ba803f0d1e2fac00385d71d6607ce7da8ea081eb144441c88e52245018603080f50096057403681d5030d03d6030806d0d2a03d46998e73000e3b5c7da81f71dc903d60308d4d00c23f6c0368695030e3ed40f980f51b2e07de27685d717d107ce7da869509de0d1c5f48e8e80c307dc697806d000e07dc0ae81f300c2012c0ea8ed880c3089c7da80610451089e0038d7b1cde343401e8be71da907ce0ae80b709de089c02581d503e5089e34a82271f6a3b9c73a85d717dd08a66b28d7f007a2f9a113c4ef016e07ce00381f283ef3524036803f17ce07dc7da8f0c83ef01b40038fdb1b0a089c03641a785d61c6c61f40ad9d7e35dc7da82a517d501b67538f011db609bc13a81ab202601b40ae86911e4e0a3c0568afd162a03ac0768b7903fa2e8a056c1451b6d01b67ed815d04de011c7c081a7098202b413a828517ea0074036810f021a0f741ea820304523ce42f0858103ee107c0554285808e069c056815d07d60f94088810d040615fc531426f84de36340458eda84df3c041378fb5016e05e60bc8efe84eb1a4476384270e162e345a990ef178909be05b816884bf1c6c1d38712848b30c436a92148463001c6c2422d9b0a089e2778004844b067c11741699e023a9c7758d8d09e605a210fc0071ded08662778d98831f3ae40c78e0680af123c0d48f7b00ae054c2a88905097a11a42cd801d0c5e11fa106c0071a41080e0a981a9046507ce0028d7a83b7012c0eac2b916c107365ec843e83931dac43680091ecd06be47683110041066e7db8d80825f166c0978598830b0614833412f8a6a04ba0c6c19b0455061e0038ef482df01c42498a7702de48cc2b881871445062e0038d38830f12f423e417989ea05a20b9c2f30f5d05a60b48d40818b03143bf416fa2c612f40268493224e11a20b4c0051b19059e27a8004826300a41d74127893e465a08ec05f0ed5042e2fe8f46819f129c72a91771436374473c85f3006a1f12047c49120ed000e00380cd023a033c04785e70c1e2aa400184ed0bae07340938c6b094e357c56a85810ca2042c00a8627025a087c15d40cf8006033a093ce7d17d234fa090ce7d1d8a0d046ea408f811e19f47ba408f80a6023c2bf8a1a823b033408bc1171e69000e00183ba822f2ab463540ff82ca2af2001c11701fe000c06640f993622aa479a400385a2175c3078ad918d6129c6af853f1a92183c2708467006231fc27687ef014e1df43bc87c30f1e3b347448ceb1bc2000c04180f8822f2a2c066410b9a9213b416c803d1d1103fe5ca80cc81cf00e424691c0819b3c340668f0281c326c439186fd06f9033606686950bae002c2f38bb2819f175c5d940cd8016179c06680e11dc63abc2eb8e5d016e033c073816905ae2d32073c5d71cba0ffc2f98d4909ca0b5c4b889ad068a0cdc655834a819f02dc06782d50bae0ffc2f9868315521c4438780e721da0f9c1a540e7800e34fc82a849b0c4e2d2a070cee31d5e397407384ed0bae0382073cbe519d5038685588310f0245f46ca40cd819a3b8c0738eae819b002c2eb80e11dc609d47c4877b074239746ca80cd1d9903867718eaf05aa20ac06e848719d63bdc03882bf1ba613b472e828b1f121dd43bd8781074236540e280bf041e0bb4724400b80163c3206fc00719b102a60038ed280c3127483b400b9e06037c00585d709da1a5407080a917d2042c27685d703f203fc818921304861a54246829717660f1c2058b99166e1624030858b21fe2f0c57e852716f1042e75d8d35084e2484705839f17063ebc5c640a989da175c08585d709da1a540548e891ef23522085c6951cea3aec2138f791a6a144441988391326239449b8feb0636335c1228dcc81ff13b434a85d717d23522070c0df0bae) (ReplayFast.packedGroup 6 0x32ec6768bee81f303e401340bda236000400b8cd2811b005c046408f983630d2046c08f004f000466b40178002000c07380171b260c3428283050d2a0bcc0464017815e446c057848f191a38240008003061a039c1828ad50c1e459c0088813002e1a34013810105e633d405e8d6882032d8c59681fd0c6e192c5ad8b650abe2da2013c2971d11005e8b3854f0c1e2b5400b8539091e152c3598c8d09c2045c0138cfa81ff0c3411a84e309fe027c2488a1b209e42c486486070c5e18b40fa83810ada0dec070830881cf02bc047c00100060c3404740d585b60d6204dc0010006026c1868b3f1b02092469a409b8166000469a8033014e264c419809b21ee141c773409b816e000404d40b380021a5400140af80023b8a04dcf951b010106347813910661d9c7a3400199d6010404d848d000237dc78740ad8bba0a4a04dc0010a0a0104186808b1b29023634f8b66800300046754077884e02b2000c21f000201046ca80d50d2a12348074001811a01dc000809b1a920b7c282848d158a0dc4562849b1081026e000808d1ff23522000c077011a01040008d491d9a397404d9229084a123428780e7107217cc472831b06320a3c14b82ed1d1222746a782dd04ce126c0c48c3281371a540204001811a00e42258d491d9a40c486c8f7912423c346f08e8900023882046c21f0082023401c848d126e1dd43bc87810ee2365491a821d206d02367ca804123f61a5446c406389de13b464a4061890618d423e40419d5e018405780410006018c003848d011a026c77a8e5d1de6139416b8f8b0bb20ffc8af80b30022013c2f9883b0306373c3dc813b241645ec105409b811a018c246888503763c3c72e8f0d09ca0b5c7c585d922be02cc027883b030637843dc8f3a811b106404d808d1e1d026e49080630072112c7878e211d123b34786903100023782031c1e90a02001c0318f951dea139416b8f8b016600440278dff190247940d984370d3245fa031d0d91ffe3bd40088f8a80c302bc020800300c603fc03082d30136046c53f81a50201046e2468101034a3d9474441019c423c3472e81bf1bc10186246844b078229fc167818300c206847868e5d1bc2176409d8b47169a162c57a4061a3f6001c03040ff808203c60038c9080c702bc020800313aa123403182d3220206ac80980b3002212f48fe80ff23f647e434680e70bfa3a22031d1fb1242001c22583c114fe0b3c0c1806180c238842d184bb1d99018670e8ef31d920e7c44287e9168501066ca8003091a010402f80af00c239749178f0c80c3018402f8039091a112c78784e505ae34f434c8b85033a117c2f986850cba3c344178e2080c31234078821f09363a241678b468083000c057804100c2040404e8f0f09ca1a646a790330c2247bc6ec86d712e2018a080cd951d12017c2da80d5091a112c72e85dd21563ff414e83cb1bc1018606a8061043e0ad41678039091a2b144b685f307bd01866ca8e89091a046a020c061000e112c0808d851dea017c7bc8d3d011a40c473b819d1d7e373c0208e0e82033c3c7d48f8a80c30354030821e81ab13bc6ca40618cd61234562849b0022440438d8b9d00c21a3c06a40f18072123422c82431ec636545c282d3078902be07880af00063c3c0038ef708b2141434c8f95019903c6001848d01ba352206ac039091a4104078853f0266180a057c0031b523522001ceaf000633aa00dc16b0f05000e10f801b000602bc771401b843e000c7718d95091e286c2f984e300a6119400d80d517523974766810122ee3a22080cf7b1bc2064c08040d58036138c7bd8e5d1bc21e2c710401b89c63dec06a801b1472060c6f08e2102da3c32095c037006a36d205dc037006a36e2001cee3043e000c05d84ff00ee12448588f0f025615a4501412b857a1a640c340bb9a9200cc8b891fb1e1a029c4c988330bae04aa001c21f000602ec78780f98922320a05dcd9509de352449b89931066006c1234003843e000c6ca868f1a9200cc5f585d71e19000e0d3817b1e1e1a3407a8e091a92459c29f89370eea1de43c087710f1e000c07c80bb0baa14245e081971f3204f409b8d95022e459c1de8ad5002a00cc704848f08da017c81b8db320de101c0dd828f04e604b40c381b717da2f4c2ae40bb9a922a2c70491670a9e2b5400a868d022e183c07a80f90e2a0ef437c8d95126e1dd43c0848f00be40dc05d82ed037604b410081b7162216042c1865b05420ca40e5417b82f6069e5ca8f0e82f73c3c6a4803301ea05ec1b891d91c120c820bdc17b1c1206dc12a8699162905ee27080a1091e186c646869915aa459c30780150a9e0d7408b80030e2a0ef433483810df204b40bd8217211d061e24891670c1e3d420bcc3ad0e0209ea0b4c7b103722c6200dc49109fa204c2b285e100f6006c0f08b6b0685040629f813b06820cb2057c491209e01dc04f84e300a646bc86480af1ee6040444240038a0a000c764401b89fa17844098565140e004400d88b9189d057627f80770ad215940f840c580d60ff40628090828b278c26a4101820200ba02bc00b18fe015a07bcfb51d3103d62768218817b07dc6cc400b801637c410f8f0280c31c2c6bb400b80c203dc0308d0d1e0601ac00591fb0d1a057453d8d49000e39dc1dc8be880c33b8c6a48d951e06001c030804b0572)) (q (ReplayFast.packedGroup 6 0x2e00d85050026000c000802719f2358c829800a807b006c00180011a6a066c76c40278a0a0004285802680371414000801b00a6001c01e80570fd6049c6ea8ea51cba00ec06b40538002006c02580b700261414029830d00ae184415c84b3060a019404e8d4f05ba01f44b682691966099c53d823f029e40a402c90db23be473c102866900c6195c3158fb500c20dc42bb808e80cb000400d8127031500f601e800080c71b942c3857d0761014e00d80131ef2014c003801b0002049c69040538002006c01ec01305660b443088699241644f411f80130c2225b4000807d009612cc8de401b8a0a000c009801b0d1a00f406640418dce269a00dc017007a1774277801b0a2220c43c084ef112e3c3200dc01b1d5d00f600380011f6a3bda00dc017000e13bc000801b007a00fc77b8fb51e1a17648ec82bf20e20a2a01ec0010026414c282800303163ed434c80cc803700040099053002e001c0018d351db239d47da8ee70bb22fba00bc0171cb9004e0098f0e8033178482440138032010400d803d007e00042828fdb0026014c15c82311f6a41c407a868f00c6476c6a94063832202b48ec40538002141400d8fdb003201040098d6d0bfa40644c988330efa230434790dd0271010600c801b1cba00f600180010a0a057c005401b8032000c000801b007a01043f580a91f6a014c6e64041807a000400180a91f6a43dc08f804080a7000c87b803b0fda176477340418032000c80c8e70807b1414000801b061a009e02b8e5c8037004c00180010036142c74b401b80063602009c01909de00140008041024e006400d803d007e014c013868f00263aca029c505008a000201ec5050002006c02b80410032000c7178e652032264c419908921f203da00dc0530032006c01e40538002010400c803d02be00fc03880e5019100f600c84ef00c600f40b88052807b019401e80e5000600044fd8e4280cb000400189fb1c4d018e0008fb50083006402080010a0a015c00180071d26006c7184041803202a40af8e5d003713bc08f8d888033000400d801900823edc6ca40418032000428280a91fb608c200cc0010a0a010402b801900c639740ff8f0c80c701047574053800639d2022c0571c650106000801b008e266c10f401b8002141400d8fdb19f21414000804100ae00643478d4b008a049c1068e5d21f248740e2883b00ba1ee40ad8a7a808b006400d80410a0a000402b8d4b0d1e397487c8d1f10661d9c08540418002141400d8fdb00320114029804119ea000402585d9057e01b4225807f038a001c03183b5031601c40ea9071026634043308ab51a121a3c09c921d106620c441d806500ce290410987810f72167c05f821105da0bec13c842b02061fd41af919f100221341d283a30ab6307c2bb8c1c80c71a3c0e285d90002487487c805d1076228453d87b90266082c5a88d2c8083006c00085051fb6011468f85fd003201b4020405380323512022c0531cb9006e0018d348033006404d850500023ed47578007011636145d680010a0a015c4e6401980021414031809d008e006c1598753059e12f4260804522ca48b40a78161003a007c037826500b20cc400c81990a6d01163a984bd059e29fc1598047013a44040698e81020e0244159801f12da099430a86410529006e05780630002011c15f84b3012a01744cd89fb1cba42fc225850b01fa17f402280bd090e361427780cf1d7e0cbc05d801b1c1d033e0008047133642fc6e780fd0966000c48d8133076a0d041b98c4916ee0fd43858b7a817b011400080471336112c7b18815103e1e0417e80bd065e08ea05ec0010a1602ec6ab8d5101a208dc3b040bb89de001c43b8e0e8123130415580910296088c110821506620d5c2e58129033102ce20e8356815f00040318047133602a600180a88137001c00180011f6a3b4a031c0011f6a062a029c9fb0001009e000800703e5005e00080030a0a27ec00540138bb22faa001c21f02de0006000801319a6004c0038cd9000613b40098ce7000613bc00991711925000e003801319b200040018027002e004c07380051925009e013801301bd009e009802700a6321c0098063002e00040018693015e123c50d85f3013502be0098c9281370bcc0e48f4680a7009c0098c87150e014a013c01322e2026c6434013804e004c6a4408f811e3092009c0b3015e004c05d80bd0002000c3708016817b000476f40bb800235f2059c0af0026000400180170d2602cc0e184a722ee286c2f9881b0002000c00380170d2604746b340b3802602bc24880f5143617cc0008003002e1a4c08e8d94815f02bc000800701ce3b4a057c0130002000c00380170d260c3433584a722ee395450d85f3013608d472e80cf21f220cc41a87bd0ee202ec73b8dcf052e093409d800904a1026e8bb80170002000c349866b0a0a03fa009c0271a92087c0098a87015d004e078809b043e126c86b805d0002000c00b86931b02004c73a409b843e03c4029c0010006005c3358a391eea014c24884e308ce0c3418282e307c6292c31686310281004e2778012804f028c10f80170002000c01380330ffe3652046c08315e1009e01380170002000c0198be71e19009e8b88001013602a200bc0071dee009c00b8ce8804f02f400b808d21a6009a046c017011a03e40598c93190e) (ReplayFast.packedGroup 6 0x1600380091d5e00147714009804e000403488531e1d001e0008cea800b12240d780208003009c000803b000a028485f8dce800b000401d8007000a000401d90bf0d3a372433689d31bb9001e08c8f291b590016000804d20562f5c031400180ee00140a38017000a00046988060800b03040028001000e214c0048d311b121dd43c08fcb1d66071471a40099b121dd43c08efb1d4a03947284007800a13742578157000e0304051807120e2443c05c82871ee61584044869717be189c0aa863b0ada002417081b502ee0442004c00919fa1acc387868080130d4c1cd4007800e01c44508007000a022c01d8052800f00ec3f580530fd6012c00284af0d2e0ae4308865b0caa001c37386e505b6035401280290bde071a003c61105721a5c257804b12da0ac45ed8ac10cce46f2002c07f000a0464009400580ee000400480051c6a38b40ab803f03b6006a002c001001600f4786800100ee00240058d890eea1e040028ea51cfa228402e80071c2a06f41ce400780ee002c0048001000a39f4450805d1d4a001c6c487750f0216fc0224005800201dc00480071b121dd43c0803f1b863f2c0dd80051d1e0114712400589e601dc004800700ae00147354057800236243ba87811f9606ec01f8dc309e601dc03c804582ae177c27c8efd00c9001e3f58006807b36243ba878113a63f841798ea48017002403b815703b63a22004c001001217f4787400980ee055c02480010146002c01e8d89055a3c943be87750a7e00240e887c31416092c19e811301b6388c7da809c807b002c000803f1c6a02b4731400b851e002a00dc8811ca1002e03b8157009200046c482ad0efa1de429f87c3103207ec24281ad021e060c11b82408003009c0008c7f1dc50006000800b1dce3a747748fb517fa3b62005c03b18a23782000c07b00ae006c03d803b00a6000403d805907920e0c02e8183019d000603d84f50076011401e8001038a0e141e48383001601740c1810880f716d4034807b019a00ec6ef8c7f1b9103366288ee280f713d4002807a817341c4318910e80f701ec6288e9680f700ec6df406980d23b8c675805f1e1a01ec5058e5c80f713d403d8eaf010b455c013407b85e6220a03cc0051bf501de01d8de080d300ec6f08c51004d00ee01d80cd19d500ee05c80770276017c01d88dd0ef21dc404281910eea1e047978595004e01a424a84f701ba15942ef90d700f201ec07b80f90982136c2e4841f0d3a03f4373836c81fb125414790bd0cb614fc2f983251dc503e62ef869d0a5d03de2ef80f5a49a388206ec0dd1e1902e606e8f0d004e01a403b813b00be00ec46e87790ee202143bd83a10eea1e0424a81910bbe2fc44bf81bb017208241878eae81bb017c41b8076819b01dc46e877b0742009c03480a11f6a064475780cd1e19028634e80a10fcd035613480d504d5022e24c808a80ef01dc72e40a1850e15dc48d406980ee39740508ef700d220dc78640a1804e028426d80dd094242ea050c0a11dc503760c88eaf15da3bda067c0cd1bca371a050cef718c6028467580b701ba121446e87750f02289c17681910ef60e84013869d057e1f9c2ea80ce81cb0bcc7f04077804e03e4072830d00ee179425680f1203a2f7c27480fd12a61e0c4c980f51e1a3b3466a8e21033e028407b8ee281fb0bcc07240f99e1e03e40b380e481f33c3403bc07724923b8a03bc5e5095a149403b80e5a2ae3aba03bc459061a039404d807681cb13e42f2898e81370bcc75740778d1a179425680f10076028c03b8f0f01363b345fe80e511061df477b85f30bfa24ac47281d71496435c744831917ba18cc31b8011003e25043a4874317f103de26e901d0d2e183c8b484c909962b04340801507a503d60cb89f081e3009c074c11919d5004e02b801281cf0f646f581b081cb3fcc25b888281bf3d243be40d7852e05ca053c1a5219d0086279803f0896029c839875b00421dd436285f505ea208484f905b0a563c4c32f886312161fdc37688508183046402b400d8cc20bcc00687d70f060302069c1910cc2231433987450269033e04c833902663c42047c661011d010e11b85fd0086112c3de852904ee093c0748fce819b071448a40c989be179487040c58d223aba05fc975060e0df205ec6ab242902ee330890a815f1aac52940ad846e3fdc8c48fbe81530b5c7f340a19d5e34c477b409199d60244744409d9a9238840a68ef6813735246c48ee28123017c14b8d5b04a1023e385887081171a5c15c8bdf03b6163428e40658b5a22548e84003800612c4032406d834201b203ec039025501be1b181648047008c098406d8142048a033c3810e25019634e8525008e0afc88a406389460afc34e919901324444292400180023a52030c0011d4d01660008eda80a700046eb403d800236f2013c0011e05006e0008e52802f0004775401380023382005c0011ccd001e0008e828007137c023910523720cac79840018a0a004c00d8007000212cc03580031dee2b14827800b20e218dc066400b8016005c0038ef7003600040358ac523f61774013803d007e0a2c34a91d8807b000c771400b8002006c0058fb71a91002e0058027000e00f4000801b0a1612cc0fc8505002634fc02384e5229a3c146ac89a1234a03141b981211d8a10945b7402780020fec00dc01b1b29))) (q (q (ReplayFast.packedGroup 6 0x1420041018286000207fc005051903f6002894481f3001420440f797c6000207ac87d000103a6002863c81cb135c00040e3a3c20002070d0970001037e092800081bb37fc00040cb8196000206bc9bb00010356900800081a7414400040d1800a44b2067c069070103364428000819300144bd40c7901a0002062c8d10001030e7b6800081830794000407580ea0002030c00500c102ee0028e968173001418140b7800a111205ac005088d02ce0028440815f001417340ad800a0b0a035c06b000102a647e8000814f031c00040a594420002051c1d3000102860ec8000813f0774000409d8a020002048c4fb000100de01b87df0fc21ef48b94063800a01c43078ead00ce01c48b7803f005e33ac62880050be6348c6df80910276018a04dc0051d5d0246002901911ba36c2033c001000a01c43078613094600fc0fc84db09f63dd451c803520a2019c31f912d214e486c07d404d800a1004021caf7170e020c597403f8002136c01f800100d2001426d84a309f61484038863f22de00bc321860f0c2633ac03390a7008638cc0268e2a80cf01a4033402f894a00ba00cc0690031010600080051bfe2514020408580020014042408b8002001413590a9047a09c2042c2b112da09c201dc001000a00ea040c00100ea09f45104079800a0d8c1b3407780d20382038c001000a128423184db08ce004427d8a21058e160403880418082195a038c001000a128426d8467002228843d2902b00e101ce00282e4809b0a5c16640419bfe2432017c001009a01ac26d808120a2160c049400d8912392a002c085004e00044b08041001a026c03b80790082027472580010a1633ac03c809d001a010403980051bde480c04d80330912390c26285a3005d01ce72284891c9d01060068079013a022c02080010a1633ac037cef709123b8a020c0010a1633ac04d803309f602943bd83a10ef21dc407192030d3a486c2ea84ad00de01e404e8b99173e0244180804100e6031c0dd873b041d024600084fb0136142c6758f6d0122017481f408b8136028c03c84c50a86022c314409d800205740a14091800213ec03c80908137352404d80268123288419c88fd00e60542047c3651d8101e603c802681170004285835119d501e600084fb0112003403c806f011612b404880e312c21a7490d836d1e2a1b9c21b8c01242202aa045c4ad01c6000427d808900f201bc34e808b0aee050c020408b80021a7404f807909f60224048800d0e360274037836d1e2a1b9c04585ed054602bc36d86d90e4e0e642cb856b205a0c7c153408b813e17cc045809b001a1c6c04e808f0e163b32047c00100f213ec044806f06da1794045850b19d605a406d834d089241b42b681830286028469c8d2f007212240478d2a8143037c4f8409f800201e427d8089000213ec037869d1d8502764b0800081371f6c000408d961a02345824091800213ec0f38deb0bbe224c47e86ff1595022e0068f0e80830db478a80408113000403981e3018d01ee2c482ba80f3000427d830103ca23f2006c00d000101de72382e91cc501c6796894480db2bf457b831515e501a604f800080cb0a5c91240638efa1dec46083a101a5017e2fe867480b313ec04f80c70052288202bc1d30449014e348920e808b05e40f2841511f9002e00089d5004e47542f181df008a02cc005404583be140413f893c80871c8c07084db054500fe25091e0807b137c883403b86d601cc13840258e4a07ac012403589f6415a017c4f1028900a67d680c303e209c40ba8283005d009620e88fc8043009c00dc1ef0001006636a8066802f1a4405d400180023652009c01d00220432006c4fb2345002e27d81df0bc644648ea827f247a0c0c73d857b0031002627d88088007125c83b4001804e12b400084df0012000c0098f0d0bbe25a48c8868d1cba10b417987dd20d206ec0de80f51ded002600180271d5e480c7864003800600040139121001613d40098c511dc6397422581c5001a000c00080272242137c2da80b70b3a168c0048e2080170004001802703823aba001c00b1d5e005c0008027000603240058de1002619ac06284ad1dee006c38d8ecd0e160a6c5ce8e2109120a7a00dc01311f2035c7444017804e03a4001c0031cb9002e00180851cb9000e0138001002e3784001805f006a45f43c1801b0d3a002a00dd0e90026060c0c98fe714720b4c75c80431cd9000e0138001002e000c6754017804e00046f08eaf0042006c00b40219d5e07140fc8027000237842da8ecd032610940108ceb219e02dc18282f3163e07345ae4021838a04ec3c3917c8037137c865801a802f388417980168037029c675813b0121005e06881848027009c00b801302323972009c01700263c3c0138fd71961005e0098ceb03f23c3c00080b720a63be41828401088a026c5ae4013802e004c01b8f0f0002009c00d8eaf052e45ac42989591dc63c3477b848920c1006e00b8013006e3c3c0008027038202a434d894f1bc2060c0058f0c802f3c3c0138fd71cb9004e7448419000300046a4400b80be04fc09d84851d9e37b2004c04f034201b405a40078b561bec1be40058896113471f4001800a3bdc000802700d2177c27c803b092a15945f8897f0b92107c90f86e70b3205646f04005800201a40139249000e02dc00289971dc5) (ReplayFast.packedGroup 6 0x31c131803f162200f41c8835a8007001c0108067001e009c1f283ef0006177c063826316162c4439e874f16362c5c0288ca48007008400383eb07b60fbc1f28067001e009c002809100fa000c26084dd048a00540118cdd0576098c044817d018200b4256802a805b02041ca836c8057009c292858d0136010c036842d1b5a03b40154023804e024403e84c109ba005400282450a32145c1bf864b0046037c1cb807e804702342c98065004618cc0864015804e0244035811b017e029c06e8119002a01940bf8cdd05f203cc32580988007009c04880cf000e003c010806707ca01f402b867b005a0dfc001804b00e5000e04880cf0cf6006401689290a3619ec05e83eb00ce02440018073008200ec2b590a90066165a02bc02700ae02ea010c00f000e009c04880b70042021c7f4871b0bbe137403e805780f602aa010c0270122008402b84df1e3e01da02bc021001e02dc003802701221ec40dc803f00ee1374057403f804e177c1bc4021801e02dc01087b1037201a2010c021005100ce06f839300fd003e00380270bca003c0198037810e025c0374033801e009c00485e50016001c002809100ce015c4ce803f00fa0fbc0198b1b0e7a2c42019c0270bca08cc117809f1692400c03a80a505da163c292868d001200dc078803300b900fe013800f0bca002c048805300dd003e013800901e217940038005012203d404a803f079e019c007899d01ee0204070821b095a023204ec00b00a500fe04a8007004e024407a85e50166021c06483910146025c2188009000a120401f899c812f002c048807709ba137c0574095804e024407a85e50016001c1f18217044202cc06680a70722007e008801f095a0422049c32716760c545c8408f864e1d1c3968b92810f3fa438d84dd01750096379802480fb44e412e80a880df01bc5c98b910e5e2e22037c06f179a1d245dc406f8e621cf45db406996362c2c3988b1880cf0b7c01440658306025a024c0db0092024a02ec0270012001469a404f831e34ba003c027000e2d640278b450e761cf439b8b53169a2d54325858d0a360172027c00716b2013c0138091007a00e41c7839100ba2d54399873516a6146c5a64007804e001c0278027012201945a9851700ce2d14034803d071e0172033c02700ca2d4c28c8b4d09ba1d3c3a4806680cb009c26e8065168a1d343a3806796aa32945ab4065809e009c04880e900d200f41c78b5500ba1d2c28a8b4c80bb2bd45958b4701060262003c091000d014604884dd000d013e0138009000a3b8a007c0a3001e035405184c9014d0136005809c806700cc7b44017806e005c7224047807a0e441f28aff0e562c02022c0e7022e0db201ec0f5016900e607a80668013006c01c80091a9100e6078809b001624dc3be88e5007a00e42f28fef095a2e5c3468b5f1f360c6439e8b9e807303c401e90730a7e24dc3bc87710072024417680a50152017403a808702661794256859b0dce031201ec0f1000a000c037402b96e603ac57c4029804e0026015809b007e137c048803b001200440278051014a037404a80fd00fe00a400380b5095a38ac14b803580862cf4398873716762ce4067802c805300ac004804f0022029404880dd01fa00fc01d809500fe02d4014842d013500a62568042801300ac01a802909be02c45418091007e3c3c01e80450012068405b810316fe261c766400989be00a45418f0f007e00ac0588035007a06cc78f8ecd0012378201ec09b0122030c03a80a9000a23e401e81a507c601f478f808f015a05043468e8900ca3b8a014c029006b00fc72e402989be02c454184ad006a034c0e7802900ea02e420e810b008e163407d4047895a00d40158a83012a00a403a810b09be02c40e780b9083a026c02388f9015a10b40214047809a192c07d40299506024401f80a71e3e00a2015c09100d6046c02380bf01c5002626f91290122022404d8425008a064c09d811f00fe0e3c1c48195161600240158298823f2bd457880d115ed04767e090a881c704640534085870e095c056406380aa018c0428253011502561b183610171012e02580e3017e025208dc09100d6030a08cc095142e024a03fc07f02c5016e03f805a815b01fc0564093812633aa04ac09519d5026604c8cea822f0b0467540e7855e33aa071c2b919d5036e0ab8cea817f12c46754047808e33aa024c04919d5012e0258cea80d701ac67540418082030a04ec0e70371018606d8060800f001c03b4045808a02fa012c09d0049036604e85c88177024429140ab81221482049c06b012502560358094807b00f40134071a242009a034c41300cf0e3405a406380aa0214135834f015d018600e80d9020d001e003802480b3028c0c64053a1263e6c054403f89be12b4071403781760014030402f87e60fc41a780728013024400480350b1201dc068871b015500160178ceb00c6001414b803704b601c201bc063005e33ac002829700ce01c4307803f0be6014c09d80371a8d014e628806719fd00de01b8052800b45bc74440018002001402c405780ae0002014c005000201a40144045808a0002012c0250001000e00280030001043e0028271000104364888000806b00d4000400780d2001a004c0090001039e0738000817f01a405f410b800a39ea084c069025d041e0f880008207)) (q (ReplayFast.packedGroup 5 0x21a002c091013900060068007004e024407a80f900061794000815300e2002c00281a9087208ac08880130142153405283d1021a15ac0048fef0036192c31f806300e500262f289c6800b0034013809101ea000c2f2800102a60164038800900160014059804f0722139c10b80cd003e029a006c0010006009c2f28007040600da001c027095a009c00d8029004e00040038091001a008c007801700c2000c06f858d0b0e01bc29286cb039e068c33d825f022a004408340038002009c048800d0046003c00b8061000e0064055852509ba160400180150225000e01380010006026c00389b70056020404240198002009c048800301360034011800f002e018400380050d1a192c0218427085a344c00c806f0b02146400e801b006a0a5c71e834f1c550076000802701220184001809b0222044c0c1801100aa27c4052877d05da239418b82971c55006634687070d96073c0d1867b04be02348368543098a017c71540178002001c01385df040e01bc5f881cf034603642b7857d0221003e013800d0002001c00785df00a2149400b864b012201cc31f834f00aa022a007c09100a500360138091001a014c0068001000e009c04885df00a2005c00780d101ea01e41ee8149002616642e380a6801f0004013800d00a2005c06585df001e024478e802f0032171c2cc81050b21006607280ff0151005e0578006801f0244012807c801b009c000800701220034007837f0576177c0e781a30cf614640308019022a005602a8072801f0f9405b400d804e0004001800701220b2407d80f5016e01e401c8149002e0b32001c0bf0091000600a80270122014c0008003000e0084033800f004e024407d80d100f200e41e783dd001a22d200bc083008e2c0a006c2630122043c00e80650b6216bc00d811d00e5000600a8003000e0084033800f004e024401186e7001a00b403780690b1a16242c083d907d206c400080c101ba007403581810136331c3258043085a36b40198731174a38a45804001804e024403381b101120fa4002836d00ea020404c80430002026c216803100b6098468982db1b5a00cc3988bbd174a2e7422d801680672df458180ef174d00b60138091002a014a006c015004e024402980270122001c0108067001e098c0448023000601bc2c68589001a01ac04c80dd008900360138091000e0084033800f04c602240c186e70046000c0068081010a035c1b683f1082a02a2006c09b004e02440078023000601bc2ba81010b12163400280070042019c2a48043085a00345ce8731173d00ae047809280470e4401e40158006001c0108067001e009c04885df009a) (ReplayFast.packedGroup 0 0x9c00380030bca0034002800107ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29036 : (runProg 6 (evenMask 217) (s29036,get4 s29036 0) p29036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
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
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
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
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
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
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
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
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h38 h46 h52 h55 h72 h85 h108 h110 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6665 u46 46) u55 55) u110 110) u119 119)
  have u89 := (R (R (R (R Z6666 u46 46) u55 55) u110 110) u119 119)
  have u59 := (R (R (R (R Z6667 u46 46) u55 55) u110 110) u119 119)
  have u123 := (R (R (R (R Z6668 u46 46) u55 55) u110 110) u119 119)
  have u64 := (R (R (R (R (R Z7842 u46 46) u55 55) u110 110) u119 119) u128 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s29036 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3593,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z783,Z4448,Z783,Z783⟩,⟨(R u27 Z1564 27),Z5187,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2562 u52 52),(R (R Z7347 u46 46) u110 110),(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z149,Z3840,Z149,Z149⟩,⟨(R u91 Z971 91),Z4608,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1815,Z6721,Z1815,Z1815⟩,⟨Z2800,Z7543,Z2800,Z2800⟩⟩,⟨⟨Z492,Z4078,Z492,Z492⟩,⟨Z1182,(R (R Z4749 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u101 Z1999 101),(R (R Z6915 u55 55) u119 119),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z3149 121),(R (R Z7805 u46 46) u110 110),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z670,Z4250,Z670,Z670⟩,⟨(R u27 Z1403 27),(R (R Z4842 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2261 108),(R (R Z7135 u55 55) u119 119),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z815,Z4490,Z815,Z815⟩,⟨Z1603,Z5401,Z1603,Z1603⟩,⟨(R (R (R Z2616 u52 52) u55 55) u59 59),(R (R (R (R Z7386 u46 46) u55 55) u110 110) u119 119),(R (R (R Z2616 u52 52) u55 55) u59 59),(R (R (R Z2616 u52 52) u55 55) u59 59)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3888,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1014 u52 52),Z4644,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u108 Z1855 108),Z6764,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z2917 57),(R (R Z7654 u46 46) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4118,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1231,(R (R Z4776 u8 8) u72 72),Z1231,Z1231⟩,⟨(R Z2060 u72 72),Z6973,(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R (R Z3237 u55 55) u59 59)⟩,⟨⟨Z702,Z4290,Z702,Z702⟩,⟨Z1457,(R (R Z4869 u8 8) u72 72),Z1457,Z1457⟩,⟨(R u37 Z2290 37),Z7179,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z878 u85 85) u89 89),Z4534,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R Z1654 u128 128),Z5538,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2685 116),(R (R Z7447 u46 46) u110 110),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z4002 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u116 Z1035 116),Z4678,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1891 101),Z6820,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2952 57),Z7700,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z588 u44 44),Z4154,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1324,(R (R (R Z4800 u8 8) u22 22) u72 72),Z1324,Z1324⟩,⟨Z2126,(R (R Z7010 u46 46) u110 110),Z2126,Z2126⟩,(R u64 Z3276 64)⟩,⟨⟨Z729,(R Z4340 u22 22),Z729,Z729⟩,⟨Z1512,(R (R Z4896 u8 8) u72 72),Z1512,Z1512⟩,⟨Z2406,(R (R Z7236 u55 55) u119 119),Z2406,Z2406⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3784,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z928,Z4572,Z928,Z928⟩,⟨(R Z1737 u38 38),Z5773,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7481 u55 55) u119 119),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4034 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1142 u85 85),Z4718,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1937 101),(R (R Z6857 u46 46) u110 110),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z3052,(R (R Z7756 u46 46) u110 110),Z3052,Z3052⟩⟩,⟨⟨(R u108 Z611 108),Z4202,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1379 91),(R (R Z4819 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2198 108),Z7077,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3327⟩,⟨⟨Z760,Z4404,Z760,Z760⟩,⟨Z1539,(R Z5099 u22 22),Z1539,Z1539⟩,⟨(R u108 Z2468 108),(R (R (R (R Z7281 u46 46) u55 55) u110 110) u119 119),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3602,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z798 u8 8),Z4456,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1571 27),Z5191,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2571 116),Z7357,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R Z164 u8 8),Z3859,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z980 91),Z4616,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1822,(R (R Z6729 u55 55) u119 119),Z1822,Z1822⟩,⟨Z2804,(R (R (R (R Z7555 u46 46) u55 55) u110 110) u119 119),Z2804,Z2804⟩⟩,⟨⟨Z501,Z4088,Z501,Z501⟩,⟨(R Z1199 u119 119),(R (R Z4754 u8 8) u72 72),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2028,(R (R Z6930 u55 55) u119 119),Z2028,Z2028⟩,⟨Z3167,(R (R Z7815 u55 55) u119 119),Z3167,Z3167⟩⟩,⟨⟨Z674,Z4260,Z674,Z674⟩,⟨(R u91 Z1423 91),(R (R Z4852 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2266 108),Z7142,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z824 u72 72),Z4504,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u64 Z1622 64),(R Z5430 u22 22),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u116 Z2630 116),Z7403,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R Z3978 u8 8) u72 72),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u116 Z1019 116),Z4654,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u108 Z1859 108),Z6774,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2932 121),Z7662,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4126,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1238,(R (R Z4783 u8 8) u72 72),Z1238,Z1238⟩,⟨Z2064,Z6983,Z2064,Z2064⟩,(R (R (R Z3262 u119 119) u123 123) u128 128)⟩,⟨⟨Z709,Z4300,Z709,Z709⟩,⟨Z1489,(R (R Z4876 u8 8) u72 72),Z1489,Z1489⟩,⟨(R Z2299 u46 46),Z7193,(R Z2299 u46 46),(R Z2299 u46 46)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z904 u22 22),Z4544,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1658 u128 128),Z5691,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2690 116),Z7453,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4010 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4688,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1895 101),Z6830,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2956 57),(R (R Z7718 u46 46) u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4162,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1331 u25 25),(R (R (R Z4804 u8 8) u22 22) u72 72),(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R (R Z2143 u44 44) u46 46),(R (R (R (R Z7025 u46 46) u55 55) u110 110) u119 119),(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,(R u64 Z3280 64)⟩,⟨⟨Z739,(R Z4348 u22 22),Z739,Z739⟩,⟨(R Z1524 u22 22),(R (R Z4901 u8 8) u72 72),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2429,(R (R Z7251 u46 46) u110 110),Z2429,Z2429⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3791,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z932,Z4580,Z932,Z932⟩,⟨Z1762,Z5816,Z1762,Z1762⟩,⟨(R u101 Z2734 101),(R (R Z7506 u46 46) u110 110),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z469,(R (R Z4042 u8 8) u72 72),Z469,Z469⟩,⟨(R Z1146 u85 85),Z4726,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1958,(R (R Z6871 u46 46) u110 110),Z1958,Z1958⟩,⟨Z3105,(R (R Z7766 u55 55) u119 119),Z3105,Z3105⟩⟩,⟨⟨Z634,Z4218,Z634,Z634⟩,⟨(R u91 Z1388 91),(R (R Z4823 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2205 108),(R (R Z7089 u46 46) u110 110),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3339⟩,⟨⟨Z768,Z4414,Z768,Z768⟩,⟨Z1543,Z5145,Z1543,Z1543⟩,⟨(R u57 Z2490 57),Z7297,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z802 u8 8),Z4464,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1585 91),(R Z5213 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2580 116),Z7365,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R Z188 u72 72),Z3863,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z992,Z4624,Z992,Z992⟩,⟨(R u116 Z1847 116),Z6739,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u64 Z2874 64),(R (R Z7637 u46 46) u110 110),(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z508,Z4098,Z508,Z508⟩,⟨Z1208,(R (R Z4761 u8 8) u72 72),Z1208,Z1208⟩,⟨(R (R Z2035 u8 8) u38 38),Z6938,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z3202,(R (R Z7846 u55 55) u119 119),Z3202,Z3202⟩⟩,⟨⟨Z682,Z4272,Z682,Z682⟩,⟨(R u91 Z1427 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2270 108),(R (R Z7158 u46 46) u110 110),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3417⟩⟩,⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨(R Z828 u72 72),Z4516,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1634,(R Z5445 u22 22),Z1634,Z1634⟩,⟨(R u116 Z2677 116),Z7425,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z3986 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1026,Z4662,Z1026,Z1026⟩,⟨(R u116 Z1863 116),(R (R Z6787 u46 46) u110 110),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2942 121),Z7679,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z560,Z4136,Z560,Z560⟩,⟨(R Z1248 u72 72),(R (R Z4789 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u57 Z2076 57),Z6996,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u64 Z3268 64)⟩,⟨⟨(R Z719 u110 110),Z4310,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z4883 u8 8) u72 72),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u101 Z2322 101),Z7203,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z909 u22 22),Z4552,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5724,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2694 116),(R (R Z7459 u55 55) u119 119),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4018 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1134,Z4696,Z1134,Z1134⟩,⟨(R u101 Z1899 101),Z6840,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2976 121),Z7733,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z602,Z4174,Z602,Z602⟩,⟨Z1351,(R (R (R Z4808 u8 8) u22 22) u72 72),Z1351,Z1351⟩,⟨(R u108 Z2158 108),(R (R Z7047 u46 46) u110 110),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u64 Z3284 64)⟩,⟨⟨Z751,(R Z4360 u22 22),Z751,Z751⟩,⟨Z1529,(R Z4953 u22 22),Z1529,Z1529⟩,⟨Z2433,Z7260,Z2433,Z2433⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z936,Z4590,Z936,Z936⟩,⟨Z1787,Z5849,Z1787,Z1787⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7525 u46 46) u110 110),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z478,Z4052,Z478,Z478⟩,⟨(R u21 Z1150 21),(R (R Z4733 u8 8) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1969 37),(R (R Z6881 u55 55) u119 119),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z3118 57),(R (R Z7774 u55 55) u119 119),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4230,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1395 27),(R (R Z4828 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2253 108),(R (R Z7112 u46 46) u110 110),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3353⟩,⟨⟨Z773,Z4430,Z773,Z773⟩,⟨Z1549,Z5165,Z1549,Z1549⟩,⟨Z2537,Z7302,Z2537,Z2537⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z807,Z4476,Z807,Z807⟩,⟨(R u91 Z1592 91),(R Z5318 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2586,Z7374,Z2586,Z2586⟩⟩,⟨⟨(R Z192 u72 72),Z3875,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1003,Z4636,Z1003,Z1003⟩,⟨Z1851,Z6749,Z1851,Z1851⟩,⟨(R u116 Z2898 116),Z7647,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z512,Z4108,Z512,Z512⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z4766 u8 8) u72 72),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2051,Z6948,Z2051,Z2051⟩,(R Z3209 u110 110)⟩,⟨⟨(R Z694 u46 46),Z4280,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1446,(R (R Z4864 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u108 Z2274 108),(R (R Z7165 u55 55) u119 119),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3694,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4526,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1644,(R Z5473 u22 22),Z1644,Z1644⟩,⟨(R u116 Z2681 116),(R (R Z7438 u46 46) u110 110),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z3994 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u116 Z1031 116),Z4670,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z1885 37),Z6797,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2948 57),(R (R Z7691 u46 46) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z570,Z4144,Z570,Z570⟩,⟨(R Z1252 u72 72),(R (R Z4796 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u121 Z2100 121),(R (R Z7003 u46 46) u110 110),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u64 Z3272 64)⟩,⟨⟨(R Z723 u110 110),(R Z4320 u22 22),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1504,(R (R Z4888 u8 8) u72 72),Z1504,Z1504⟩,⟨Z2389,(R (R Z7209 u46 46) u110 110),Z2389,Z2389⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z922,Z4562,Z922,Z922⟩,⟨Z1712,Z5750,Z1712,Z1712⟩,⟨(R u116 Z2698 116),(R (R Z7474 u46 46) u110 110),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4026 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1138,Z4710,Z1138,Z1138⟩,⟨(R u101 Z1904 101),(R (R Z6850 u46 46) u110 110),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2980 121),(R (R Z7739 u55 55) u119 119),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4186,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1356 u89 89),(R (R (R Z4812 u8 8) u22 22) u72 72),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R (R Z2193 u44 44) u59 59),Z7072,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z3321⟩,⟨⟨Z755,Z4372,Z755,Z755⟩,⟨Z1534,Z5072,Z1534,Z1534⟩,⟨Z2444,Z7269,Z2444,Z2444⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z953 27),Z4600,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1811,Z5870,Z1811,Z1811⟩,⟨Z2792,Z7534,Z2792,Z2792⟩⟩,⟨⟨Z484,Z4066,Z484,Z484⟩,⟨(R u21 Z1160 21),(R (R Z4742 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1986 101),(R (R Z6899 u55 55) u119 119),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z3138 121),Z7788,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z665,Z4240,Z665,Z665⟩,⟨(R u27 Z1399 27),(R (R Z4834 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2257 108),(R (R Z7126 u55 55) u119 119),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3375⟩,⟨⟨Z777,Z4438,Z777,Z777⟩,⟨Z1553,Z5175,Z1553,Z1553⟩,⟨Z2551,(R (R Z7337 u46 46) u110 110),Z2551,Z2551⟩,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z784,Z4450,Z784,Z784⟩,⟨(R u27 Z1565 27),Z5188,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2563 u52 52),Z7348,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z161,Z3841,Z161,Z161⟩,⟨(R u91 Z973 91),Z4610,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1817,Z6722,Z1817,Z1817⟩,⟨Z2801,(R (R Z7544 u55 55) u119 119),Z2801,Z2801⟩⟩,⟨⟨Z497,Z4080,Z497,Z497⟩,⟨(R (R Z1196 u85 85) u119 119),(R (R Z4750 u8 8) u72 72),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R Z2009 u119 119),Z6923,(R Z2009 u119 119),(R Z2009 u119 119)⟩,⟨(R u121 Z3150 121),(R (R (R (R Z7806 u46 46) u55 55) u110 110) u119 119),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z671,Z4252,Z671,Z671⟩,⟨(R u27 Z1404 27),(R (R Z4845 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2262 108),Z7137,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z816,Z4498,Z816,Z816⟩,⟨Z1606,(R Z5418 u22 22),Z1606,Z1606⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R Z7390 u55 55) u119 119),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨Z247,Z3891,Z247,Z247⟩,⟨(R Z1015 u52 52),Z4646,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1856 116),Z6770,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z2926 57),Z7657,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4120,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1232,(R (R Z4777 u8 8) u72 72),Z1232,Z1232⟩,⟨(R Z2061 u72 72),(R (R Z6976 u46 46) u110 110),(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R (R (R Z3258 u119 119) u123 123) u128 128)⟩,⟨⟨Z703,Z4292,Z703,Z703⟩,⟨(R Z1470 u25 25),(R (R Z4872 u8 8) u72 72),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u37 Z2291 37),(R (R Z7182 u46 46) u110 110),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,Z4538,Z883,Z883⟩,⟨(R Z1655 u128 128),Z5570,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 Z2686 116),Z7448,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z343,(R (R Z4004 u8 8) u72 72),Z343,Z343⟩,⟨Z1036,Z4680,Z1036,Z1036⟩,⟨(R u101 Z1892 101),Z6821,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2953 57),Z7702,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4156,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1325,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1325,Z1325⟩,⟨(R (R Z2138 u44 44) u46 46),(R (R Z7014 u55 55) u119 119),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,(R u64 Z3277 64)⟩,⟨⟨Z732,(R Z4342 u22 22),Z732,Z732⟩,⟨Z1513,(R (R Z4898 u8 8) u72 72),Z1513,Z1513⟩,⟨Z2414,Z7239,Z2414,Z2414⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3786,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z929,Z4574,Z929,Z929⟩,⟨Z1759,Z5801,Z1759,Z1759⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7486 u55 55) u119 119),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R Z455 u89 89),(R (R Z4036 u8 8) u72 72),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R Z1143 u85 85),Z4720,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1938 101),Z6860,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R (R Z7757 u46 46) u55 55) u110 110) u119 119),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z612,Z4204,Z612,Z612⟩,⟨(R u91 Z1380 91),(R (R Z4820 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2200 108),(R (R Z7080 u55 55) u119 119),(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3331⟩,⟨⟨Z761,Z4406,Z761,Z761⟩,⟨Z1540,(R Z5100 u22 22),Z1540,Z1540⟩,⟨Z2470,Z7284,Z2470,Z2470⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3603,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z799 u8 8),Z4458,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1572 27),Z5192,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2574,(R (R Z7360 u55 55) u119 119),Z2574,Z2574⟩⟩,⟨⟨(R Z166 u8 8),Z3860,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z982 91),Z4618,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1825,Z6731,Z1825,Z1825⟩,⟨Z2805,Z7558,Z2805,Z2805⟩⟩,⟨⟨Z504,Z4090,Z504,Z504⟩,⟨(R (R Z1200 u85 85) u119 119),(R (R Z4757 u8 8) u72 72),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R Z2032 u38 38),Z6935,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u64 Z3173 64),(R (R Z7834 u46 46) u110 110),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z676,Z4262,Z676,Z676⟩,⟨(R u91 Z1424 91),(R (R Z4853 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2267 108),(R (R Z7143 u55 55) u119 119),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z825 u72 72),Z4510,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u64 Z1625 64),(R Z5431 u22 22),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R Z2646 u119 119) u123 123),(R (R Z7405 u46 46) u110 110),(R (R Z2646 u119 119) u123 123),(R (R Z2646 u119 119) u123 123)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R Z3980 u8 8) u72 72),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1021,Z4656,Z1021,Z1021⟩,⟨(R u116 Z1860 116),(R (R Z6777 u55 55) u119 119),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2933 121),(R (R Z7673 u46 46) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4130 u22 22),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1240,(R (R (R Z4784 u8 8) u22 22) u72 72),Z1240,Z1240⟩,⟨(R u57 Z2067 57),(R (R Z6986 u46 46) u110 110),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u64 Z3265 64)⟩,⟨⟨Z711,Z4304,Z711,Z711⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z4879 u8 8) u72 72),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u101 Z2316 101),Z7194,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3721,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z905 u22 22),Z4546,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5710,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2691 116),(R (R Z7455 u46 46) u110 110),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z4012 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4690,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u101 Z1896 101),(R (R Z6833 u46 46) u110 110),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2973 121),(R (R Z7720 u46 46) u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z596,Z4164,Z596,Z596⟩,⟨Z1344,(R (R (R Z4805 u8 8) u22 22) u72 72),Z1344,Z1344⟩,⟨(R u108 Z2145 108),(R (R Z7029 u55 55) u119 119),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u64 Z3281 64)⟩,⟨⟨Z742,(R Z4352 u22 22),Z742,Z742⟩,⟨(R Z1526 u22 22),(R (R Z4902 u8 8) u72 72),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2430,Z7252,Z2430,Z2430⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3792,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z933,Z4584,Z933,Z933⟩,⟨Z1763,Z5842,Z1763,Z1763⟩,⟨Z2753,(R (R Z7510 u55 55) u119 119),Z2753,Z2753⟩⟩,⟨⟨Z471,(R (R Z4044 u8 8) u72 72),Z471,Z471⟩,⟨Z1147,Z4728,Z1147,Z1147⟩,⟨(R u37 Z1959 37),(R (R (R (R Z6872 u46 46) u55 55) u110 110) u119 119),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z3106 57),(R (R Z7770 u46 46) u110 110),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z637,Z4220,Z637,Z637⟩,⟨(R u91 Z1390 91),(R (R Z4824 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2222 u123 123),Z7092,(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3341⟩,⟨⟨Z770,Z4416,Z770,Z770⟩,⟨Z1544,Z5147,Z1544,Z1544⟩,⟨(R u57 Z2493 57),Z7298,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z803 u8 8),Z4466,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1586 91),(R Z5216 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2581 116),Z7367,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R Z189 u72 72),Z3864,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z995,Z4626,Z995,Z995⟩,⟨Z1848,(R (R Z6742 u46 46) u110 110),Z1848,Z1848⟩,⟨Z2875,Z7643,Z2875,Z2875⟩⟩,⟨⟨Z509,Z4100,Z509,Z509⟩,⟨Z1210,(R (R Z4762 u8 8) u72 72),Z1210,Z1210⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6940 u46 46) u110 110),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z683,Z4274,Z683,Z683⟩,⟨(R u91 Z1428 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2271 108),(R (R Z7160 u46 46) u110 110),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z829 u72 72),Z4518,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1635,(R Z5454 u22 22),Z1635,Z1635⟩,⟨(R u116 Z2678 116),(R (R Z7428 u46 46) u110 110),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z3988 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1027,Z4664,Z1027,Z1027⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6788,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7680 u55 55) u119 119),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z565,Z4138,Z565,Z565⟩,⟨Z1249,(R (R Z4790 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u57 Z2083 57),Z6998,(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u64 Z3269 64)⟩,⟨⟨(R Z720 u110 110),Z4312,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z4885 u8 8) u72 72),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R Z2325 u110 110),Z7204,(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3750,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z914,Z4554,Z914,Z914⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5747,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2695 116),(R (R Z7462 u46 46) u110 110),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4020 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1135,Z4704,Z1135,Z1135⟩,⟨(R u101 Z1901 101),(R (R Z6842 u46 46) u110 110),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2977 121),(R (R Z7735 u46 46) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 Z604 108),Z4178,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1352,(R (R (R Z4809 u8 8) u22 22) u72 72),Z1352,Z1352⟩,⟨(R Z2168 u110 110),Z7048,(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R u64 Z3288 64)⟩,⟨⟨Z752,(R Z4362 u22 22),Z752,Z752⟩,⟨Z1530,Z5065,Z1530,Z1530⟩,⟨Z2434,Z7262,Z2434,Z2434⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3814,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z941 27),Z4592,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1788,Z5851,Z1788,Z1788⟩,⟨(R (R Z2778 u22 22) u38 38),Z7528,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z480,Z4054,Z480,Z480⟩,⟨(R u21 Z1151 21),(R (R Z4735 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1971 37),Z6892,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z3132 121),(R (R Z7782 u46 46) u110 110),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4232,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1396 27),(R (R Z4829 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2254 108),Z7115,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3359⟩,⟨⟨Z774,Z4432,Z774,Z774⟩,⟨Z1550,Z5169,Z1550,Z1550⟩,⟨Z2541,Z7309,Z2541,Z2541⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z809,Z4482,Z809,Z809⟩,⟨(R u91 Z1596 91),(R Z5320 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2587,(R (R Z7375 u55 55) u119 119),Z2587,Z2587⟩⟩,⟨⟨(R Z193 u72 72),Z3876,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1006,Z4638,Z1006,Z1006⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6755,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2901,Z7649,Z2901,Z2901⟩⟩,⟨⟨(R u27 Z518 27),Z4110,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z4767 u8 8) u72 72),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2054,Z6950,Z2054,Z2054⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z698,Z4282,Z698,Z698⟩,⟨Z1447,(R (R Z4865 u8 8) u72 72),Z1447,Z1447⟩,⟨(R u108 Z2275 108),(R (R Z7170 u55 55) u119 119),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4528,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1646,(R Z5478 u22 22),Z1646,Z1646⟩,⟨(R u116 Z2682 116),Z7439,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z3996 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1032,Z4672,Z1032,Z1032⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6800 u46 46) u110 110),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u57 Z2949 57),(R (R Z7695 u55 55) u119 119),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z576,Z4146,Z576,Z576⟩,⟨(R Z1253 u72 72),(R (R Z4797 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u121 Z2106 121),Z7004,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u64 Z3273 64)⟩,⟨⟨Z724,(R Z4326 u22 22),Z724,Z724⟩,⟨Z1506,(R (R Z4890 u8 8) u72 72),Z1506,Z1506⟩,⟨Z2392,Z7210,Z2392,Z2392⟩,Z3488⟩⟩,⟨⟨⟨Z87,Z3776,Z87,Z87⟩,⟨Z923,Z4564,Z923,Z923⟩,⟨Z1726,Z5751,Z1726,Z1726⟩,⟨(R u116 Z2699 116),(R (R Z7476 u46 46) u110 110),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4028 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1139,Z4712,Z1139,Z1139⟩,⟨(R u101 Z1932 101),Z6851,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2981 121),(R (R Z7742 u46 46) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z608,Z4190,Z608,Z608⟩,⟨(R Z1357 u89 89),(R (R Z4813 u8 8) u72 72),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R (R Z2194 u44 44) u59 59),Z7073,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,Z3322⟩,⟨⟨Z757,Z4378,Z757,Z757⟩,⟨Z1535,(R Z5073 u22 22),Z1535,Z1535⟩,⟨(R u64 Z2445 64),(R (R Z7270 u55 55) u119 119),(R u64 Z2445 64),(R u64 Z2445 64)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z954 27),Z4602,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1812,Z5871,Z1812,Z1812⟩,⟨Z2794,Z7536,Z2794,Z2794⟩⟩,⟨⟨Z485,Z4068,Z485,Z485⟩,⟨(R u21 Z1162 21),(R (R Z4744 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1988 101),Z6907,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z3142 121),(R (R Z7789 u55 55) u119 119),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z666,Z4242,Z666,Z666⟩,⟨(R u27 Z1400 27),(R (R Z4836 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2258 108),Z7128,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3376⟩,⟨⟨Z778,Z4442,Z778,Z778⟩,⟨(R u27 Z1554 27),Z5176,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2558,(R (R Z7341 u55 55) u119 119),Z2558,Z2558⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3598,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z789,Z4452,Z789,Z789⟩,⟨(R u27 Z1566 27),Z5189,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2568 116),Z7353,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R Z162 u8 8),Z3854,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z977 91),Z4612,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1818,Z6723,Z1818,Z1818⟩,⟨Z2802,(R (R Z7552 u46 46) u110 110),Z2802,Z2802⟩⟩,⟨⟨Z498,Z4082,Z498,Z498⟩,⟨(R (R Z1197 u85 85) u119 119),(R (R Z4752 u8 8) u72 72),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2011,Z6924,Z2011,Z2011⟩,⟨Z3155,Z7809,Z3155,Z3155⟩⟩,⟨⟨Z672,(R Z4256 u22 22),Z672,Z672⟩,⟨(R u91 Z1421 91),(R (R Z4847 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2263 108),(R (R Z7139 u46 46) u110 110),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z819,Z4500,Z819,Z819⟩,⟨Z1620,(R Z5424 u22 22),Z1620,Z1620⟩,⟨(R (R (R Z2619 u52 52) u55 55) u59 59),(R (R Z7395 u55 55) u119 119),(R (R (R Z2619 u52 52) u55 55) u59 59),(R (R (R Z2619 u52 52) u55 55) u59 59)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z3974 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1016,Z4648,Z1016,Z1016⟩,⟨Z1857,Z6771,Z1857,Z1857⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7658 u55 55) u119 119),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R u91 Z546 91),Z4122,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1234,(R (R Z4780 u8 8) u72 72),Z1234,Z1234⟩,⟨(R Z2062 u72 72),Z6979,(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R (R (R Z3259 u119 119) u123 123) u128 128)⟩,⟨⟨Z705,Z4296,Z705,Z705⟩,⟨Z1476,(R (R Z4874 u8 8) u72 72),Z1476,Z1476⟩,⟨(R u37 Z2294 37),(R (R Z7186 u55 55) u119 119),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z887,Z4540,Z887,Z887⟩,⟨(R Z1656 u128 128),Z5604,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u116 Z2687 116),Z7450,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4006 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4682,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1893 101),(R (R Z6823 u46 46) u110 110),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2954 57),(R (R Z7703 u55 55) u119 119),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z590 u44 44),Z4158,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1329 u25 25),(R (R (R Z4802 u8 8) u22 22) u72 72),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2140 u44 44) u46 46),(R (R Z7022 u46 46) u110 110),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R u64 Z3278 64)⟩,⟨⟨Z733,(R Z4344 u22 22),Z733,Z733⟩,⟨Z1516,(R (R Z4899 u8 8) u72 72),Z1516,Z1516⟩,⟨Z2418,(R (R Z7242 u46 46) u110 110),Z2418,Z2418⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3787,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z930,Z4576,Z930,Z930⟩,⟨Z1760,Z5812,Z1760,Z1760⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7502,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z459,(R (R Z4038 u8 8) u72 72),Z459,Z459⟩,⟨(R Z1144 u85 85),Z4722,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1941 101),(R (R Z6861 u55 55) u119 119),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7760,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z618,Z4210,Z618,Z618⟩,⟨(R u91 Z1381 91),(R (R Z4821 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2201 108),Z7085,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3335⟩,⟨⟨Z764,Z4408,Z764,Z764⟩,⟨Z1541,(R Z5101 u22 22),Z1541,Z1541⟩,⟨(R u108 Z2479 108),(R (R Z7285 u55 55) u119 119),(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z800,Z4460,Z800,Z800⟩,⟨(R u91 Z1580 91),(R Z5208 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2577,Z7362,Z2577,Z2577⟩⟩,⟨⟨(R Z167 u8 8),Z3861,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z985,Z4620,Z985,Z985⟩,⟨Z1831,Z6733,Z1831,Z1831⟩,⟨Z2859,(R (R Z7559 u55 55) u119 119),Z2859,Z2859⟩⟩,⟨⟨Z506,Z4094,Z506,Z506⟩,⟨Z1201,(R (R Z4758 u8 8) u72 72),Z1201,Z1201⟩,⟨(R (R Z2033 u8 8) u38 38),Z6936,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R Z3183 u46 46),(R (R (R (R Z7835 u46 46) u55 55) u110 110) u119 119),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z677,Z4266,Z677,Z677⟩,⟨(R u91 Z1425 91),(R (R Z4855 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2268 108),(R (R Z7146 u46 46) u110 110),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z826,Z4512,Z826,Z826⟩,⟨(R u64 Z1626 64),(R Z5436 u22 22),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u116 Z2674 116),(R (R Z7409 u55 55) u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z3982 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u116 Z1022 116),Z4658,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6784,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u121 Z2939 121),(R (R Z7675 u46 46) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4132 u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1242,(R (R Z4785 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u57 Z2070 57),(R (R Z6990 u55 55) u119 119),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u64 Z3266 64)⟩,⟨⟨Z714,Z4306,Z714,Z714⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z4881 u8 8) u72 72),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u101 Z2317 101),(R (R Z7196 u46 46) u110 110),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z906 u22 22),Z4548,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5721,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2692 116),Z7456,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z352,(R (R Z4014 u8 8) u72 72),Z352,Z352⟩,⟨Z1132,Z4692,Z1132,Z1132⟩,⟨(R u101 Z1897 101),(R (R Z6837 u55 55) u119 119),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2974 121),(R (R (R (R Z7721 u46 46) u55 55) u110 110) u119 119),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4166,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1347,(R (R (R Z4806 u8 8) u22 22) u72 72),Z1347,Z1347⟩,⟨(R u108 Z2147 108),(R (R Z7034 u55 55) u119 119),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u64 Z3282 64)⟩,⟨⟨Z747,(R Z4354 u22 22),Z747,Z747⟩,⟨Z1527,(R (R Z4903 u8 8) u72 72),Z1527,Z1527⟩,⟨Z2431,(R (R Z7255 u55 55) u119 119),Z2431,Z2431⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z934,Z4586,Z934,Z934⟩,⟨Z1765,Z5847,Z1765,Z1765⟩,⟨Z2764,(R (R Z7516 u46 46) u110 110),Z2764,Z2764⟩⟩,⟨⟨Z472,(R (R Z4046 u8 8) u72 72),Z472,Z472⟩,⟨Z1148,Z4730,Z1148,Z1148⟩,⟨(R u37 Z1960 37),Z6875,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z3111 57),Z7771,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4222,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z4826 u8 8) u72 72),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2250 108),(R (R Z7093 u55 55) u119 119),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3351⟩,⟨⟨Z771,Z4420,Z771,Z771⟩,⟨Z1545,Z5149,Z1545,Z1545⟩,⟨(R u121 Z2516 121),Z7299,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z804,Z4468,Z804,Z804⟩,⟨(R u91 Z1590 91),(R Z5217 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2582 116),(R (R Z7368 u55 55) u119 119),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R Z190 u72 72),Z3866,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1000,Z4628,Z1000,Z1000⟩,⟨(R u108 Z1849 108),Z6743,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u64 Z2879 64),Z7644,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z510,Z4102,Z510,Z510⟩,⟨Z1219,(R (R Z4764 u8 8) u72 72),Z1219,Z1219⟩,⟨Z2048,(R (R Z6944 u55 55) u119 119),Z2048,Z2048⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z685,Z4276,Z685,Z685⟩,⟨(R u91 Z1429 91),(R (R Z4860 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2272 108),(R (R (R (R Z7161 u46 46) u55 55) u110 110) u119 119),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z830,Z4520,Z830,Z830⟩,⟨Z1640,(R Z5457 u22 22),Z1640,Z1640⟩,⟨(R u116 Z2679 116),(R (R Z7432 u55 55) u119 119),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z298,(R (R (R Z3990 u8 8) u22 22) u72 72),Z298,Z298⟩,⟨(R u116 Z1028 116),Z4666,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 Z1879 37),Z6790,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2946,(R (R Z7685 u55 55) u119 119),Z2946,Z2946⟩⟩,⟨⟨Z566,Z4140,Z566,Z566⟩,⟨(R Z1250 u72 72),(R (R Z4793 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u121 Z2093 121),(R (R Z6999 u55 55) u119 119),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u64 Z3270 64)⟩,⟨⟨(R Z721 u110 110),(R Z4316 u22 22),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1500,(R (R Z4886 u8 8) u72 72),Z1500,Z1500⟩,⟨Z2382,Z7205,Z2382,Z2382⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z918,Z4556,Z918,Z918⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5748,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2696 116),Z7465,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4022 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1136,Z4706,Z1136,Z1136⟩,⟨(R u101 Z1902 101),Z6843,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2978 121),Z7736,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z605,Z4180,Z605,Z605⟩,⟨(R Z1354 u89 89),(R (R (R Z4810 u8 8) u22 22) u72 72),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2170,(R (R Z7051 u55 55) u119 119),Z2170,Z2170⟩,Z3317⟩,⟨⟨Z753,(R Z4366 u22 22),Z753,Z753⟩,⟨Z1531,Z5066,Z1531,Z1531⟩,⟨Z2435,(R (R Z7263 u55 55) u119 119),Z2435,Z2435⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z945 27),Z4596,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1791,Z5852,Z1791,Z1791⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7529 u55 55) u119 119),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z481,Z4058,Z481,Z481⟩,⟨Z1154,(R (R (R Z4736 u8 8) u22 22) u72 72),Z1154,Z1154⟩,⟨(R u37 Z1973 37),(R (R Z6895 u46 46) u110 110),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z3136 121),(R (R Z7784 u46 46) u110 110),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z645,Z4234,Z645,Z645⟩,⟨(R u27 Z1397 27),(R (R Z4831 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2255 108),(R (R Z7116 u55 55) u119 119),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3372⟩,⟨⟨Z775,Z4434,Z775,Z775⟩,⟨Z1551,Z5171,Z1551,Z1551⟩,⟨Z2547,(R (R Z7314 u46 46) u110 110),Z2547,Z2547⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z810,Z4486,Z810,Z810⟩,⟨(R u91 Z1597 91),Z5355,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2592,(R (R Z7383 u46 46) u110 110),Z2592,Z2592⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3881,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1011 u52 52),Z4640,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u108 Z1853 108),(R (R Z6758 u46 46) u110 110),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2904 116),(R (R Z7650 u55 55) u119 119),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u27 Z522 27),Z4112,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1228,(R (R (R Z4769 u8 8) u22 22) u72 72),Z1228,Z1228⟩,⟨Z2058,(R (R Z6953 u46 46) u110 110),Z2058,Z2058⟩,Z3211⟩,⟨⟨Z699,Z4286,Z699,Z699⟩,⟨Z1450,(R (R Z4866 u8 8) u72 72),Z1450,Z1450⟩,⟨Z2276,Z7173,Z2276,Z2276⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z859 65),Z4530,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1649,(R Z5480 u22 22),Z1649,Z1649⟩,⟨(R u116 Z2683 116),(R (R Z7442 u55 55) u119 119),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z3998 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u116 Z1033 116),Z4674,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1889 101),(R (R Z6804 u55 55) u119 119),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2950 57),Z7697,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z579,Z4150,Z579,Z579⟩,⟨Z1307,(R (R Z4798 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2112,Z7006,Z2112,Z2112⟩,(R u64 Z3274 64)⟩,⟨⟨Z726,(R Z4332 u22 22),Z726,Z726⟩,⟨Z1507,(R (R Z4892 u8 8) u72 72),Z1507,Z1507⟩,⟨Z2401,Z7230,Z2401,Z2401⟩,Z3489⟩⟩,⟨⟨⟨Z88,Z3780,Z88,Z88⟩,⟨Z924,Z4566,Z924,Z924⟩,⟨(R Z1734 u38 38),Z5752,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2700,(R (R (R (R Z7477 u46 46) u55 55) u110 110) u119 119),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4030 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1140,Z4714,Z1140,Z1140⟩,⟨(R u101 Z1934 101),Z6853,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2982 121),(R (R Z7746 u55 55) u119 119),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4196 u22 22),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1358 u89 89),(R (R Z4815 u8 8) u72 72),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R (R Z2195 u44 44) u59 59),Z7074,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,Z3325⟩,⟨⟨Z758,Z4380,Z758,Z758⟩,⟨Z1537,(R Z5092 u22 22),Z1537,Z1537⟩,⟨(R u64 Z2455 64),(R (R Z7278 u46 46) u110 110),(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3545⟩⟩,⟨⟨⟨Z139,Z3833,Z139,Z139⟩,⟨(R u91 Z967 91),Z4604,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1813,Z5872,Z1813,Z1813⟩,⟨Z2797,(R (R Z7537 u55 55) u119 119),Z2797,Z2797⟩⟩,⟨⟨Z488,Z4070,Z488,Z488⟩,⟨(R Z1173 u55 55),(R (R Z4747 u8 8) u72 72),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u101 Z1995 101),Z6908,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z3143 121),(R (R Z7794 u55 55) u119 119),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z668,Z4244,Z668,Z668⟩,⟨(R u27 Z1401 27),(R (R Z4837 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2259 108),(R (R Z7131 u46 46) u110 110),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3378⟩,⟨⟨Z780,Z4444,Z780,Z780⟩,⟨(R u27 Z1558 27),Z5177,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2560,Z7343,Z2560,Z2560⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3599,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z790,Z4454,Z790,Z790⟩,⟨(R u27 Z1570 27),Z5190,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2570 116),(R (R Z7356 u46 46) u110 110),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R Z163 u8 8),Z3858,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z979 91),Z4614,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1819,(R (R Z6725 u46 46) u110 110),Z1819,Z1819⟩,⟨Z2803,(R (R Z7554 u46 46) u110 110),Z2803,Z2803⟩⟩,⟨⟨Z499,Z4084,Z499,Z499⟩,⟨(R (R Z1198 u85 85) u119 119),(R (R (R Z4753 u8 8) u22 22) u72 72),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2016,(R (R Z6926 u46 46) u110 110),Z2016,Z2016⟩,⟨Z3158,(R (R Z7810 u55 55) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z673,Z4258,Z673,Z673⟩,⟨(R u91 Z1422 91),(R (R Z4849 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2265 108),Z7140,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z822,Z4502,Z822,Z822⟩,⟨(R u64 Z1621 64),(R Z5428 u22 22),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u116 Z2623 116),Z7401,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R Z3976 u8 8) u72 72),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1018,Z4652,Z1018,Z1018⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z6773 u46 46) u110 110),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z2931 121),(R (R Z7661 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4124,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1236,(R (R Z4782 u8 8) u72 72),Z1236,Z1236⟩,⟨(R Z2063 u72 72),(R (R Z6980 u55 55) u119 119),(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z708,Z4298,Z708,Z708⟩,⟨Z1483,(R (R Z4875 u8 8) u72 72),Z1483,Z1483⟩,⟨(R u37 Z2296 37),Z7192,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z898,Z4542,Z898,Z898⟩,⟨(R Z1657 u128 128),Z5659,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2688 116),(R (R Z7451 u55 55) u119 119),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4008 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4684,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u101 Z1894 101),(R (R Z6827 u55 55) u119 119),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2955 57),(R (R Z7706 u46 46) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z591 u44 44),Z4160,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1330 u25 25),(R (R (R Z4803 u8 8) u22 22) u72 72),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2141 u44 44),(R (R Z7024 u46 46) u110 110),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u64 Z3279 64)⟩,⟨⟨Z735,(R Z4346 u22 22),Z735,Z735⟩,⟨(R Z1521 u22 22),(R (R Z4900 u8 8) u72 72),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2427,Z7243,Z2427,Z2427⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3789,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z931,Z4578,Z931,Z931⟩,⟨Z1761,Z5813,Z1761,Z1761⟩,⟨(R u101 Z2732 101),Z7504,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z463,(R (R Z4040 u8 8) u72 72),Z463,Z463⟩,⟨(R Z1145 u85 85),Z4724,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z1957 u110 110),(R (R Z6869 u46 46) u110 110),(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z7761 u55 55) u119 119),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z621,Z4214,Z621,Z621⟩,⟨(R u91 Z1387 91),(R (R Z4822 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2203 108),Z7086,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3337⟩,⟨⟨Z765,Z4412,Z765,Z765⟩,⟨Z1542,Z5141,Z1542,Z1542⟩,⟨(R (R Z2485 u110 110) u128 128),(R (R Z7290 u55 55) u119 119),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3614,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z801 u8 8),Z4462,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1584 91),(R Z5209 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2579 116),(R (R Z7364 u46 46) u110 110),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z181,Z3862,Z181,Z181⟩,⟨Z989,Z4622,Z989,Z989⟩,⟨(R u108 Z1846 108),Z6738,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u64 Z2873 64),(R (R Z7564 u55 55) u119 119),(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨Z507,Z4096,Z507,Z507⟩,⟨Z1206,(R (R Z4759 u8 8) u72 72),Z1206,Z1206⟩,⟨(R (R Z2034 u8 8) u38 38),Z6937,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z3193,(R (R (R (R Z7840 u46 46) u55 55) u110 110) u119 119),Z3193,Z3193⟩⟩,⟨⟨Z679,Z4270,Z679,Z679⟩,⟨(R u91 Z1426 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2269 108),(R (R Z7150 u55 55) u119 119),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z827 u72 72),Z4514,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1627,(R Z5440 u22 22),Z1627,Z1627⟩,⟨(R u116 Z2675 116),Z7424,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z3984 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u116 Z1025 116),Z4660,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u108 Z1862 108),Z6785,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2940 121),(R (R (R (R Z7676 u46 46) u55 55) u110 110) u119 119),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4134,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1245,(R (R Z4788 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u57 Z2074 57),(R (R Z6995 u46 46) u110 110),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u64 Z3267 64)⟩,⟨⟨Z718,Z4308,Z718,Z718⟩,⟨(R Z1496 u89 89),(R (R Z4882 u8 8) u72 72),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u101 Z2320 101),Z7199,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z908 u22 22),Z4550,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5723,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2693 116),Z7458,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z406,(R (R Z4016 u8 8) u72 72),Z406,Z406⟩,⟨Z1133,Z4694,Z1133,Z1133⟩,⟨(R u101 Z1898 101),Z6839,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2975 121),(R (R Z7725 u55 55) u119 119),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4168,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1350,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1350,Z1350⟩,⟨(R u108 Z2157 108),Z7043,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u64 Z3283 64)⟩,⟨⟨Z749,(R Z4358 u22 22),Z749,Z749⟩,⟨Z1528,(R Z4922 u22 22),Z1528,Z1528⟩,⟨Z2432,(R (R Z7259 u46 46) u110 110),Z2432,Z2432⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z935,Z4588,Z935,Z935⟩,⟨Z1773,Z5848,Z1773,Z1773⟩,⟨(R (R Z2776 u22 22) u38 38),Z7522,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z475,(R (R Z4048 u8 8) u72 72),Z475,Z475⟩,⟨(R u21 Z1149 21),Z4732,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z1962 37),(R (R Z6876 u55 55) u119 119),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z3112 57),Z7773,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4228,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1394,(R (R Z4827 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u108 Z2252 108),Z7108,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3352⟩,⟨⟨Z772,Z4426,Z772,Z772⟩,⟨Z1546,Z5162,Z1546,Z1546⟩,⟨(R u121 Z2529 121),(R (R Z7301 u46 46) u110 110),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z806,Z4470,Z806,Z806⟩,⟨(R u91 Z1591 91),(R Z5221 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2583 116),(R (R Z7371 u46 46) u110 110),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z191,Z3868,Z191,Z191⟩,⟨Z1001,Z4634,Z1001,Z1001⟩,⟨(R u116 Z1850 116),Z6748,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2897 116),(R (R Z7646 u46 46) u110 110),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z511,Z4106,Z511,Z511⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z4765 u8 8) u72 72),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2049,Z6947,Z2049,Z2049⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z688,Z4278,Z688,Z688⟩,⟨(R u91 Z1430 91),(R (R Z4861 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2273 108),Z7164,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3692,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4522,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1643,(R Z5466 u22 22),Z1643,Z1643⟩,⟨(R u116 Z2680 116),Z7435,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z300,(R (R (R Z3992 u8 8) u22 22) u72 72),Z300,Z300⟩,⟨(R u116 Z1030 116),Z4668,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1880 37),(R (R Z6791 u55 55) u119 119),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2947 57),Z7688,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z567,Z4142,Z567,Z567⟩,⟨(R Z1251 u72 72),(R (R Z4795 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u121 Z2096 121),Z7001,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u64 Z3271 64)⟩,⟨⟨(R Z722 u110 110),(R Z4318 u22 22),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1501,(R (R Z4887 u8 8) u72 72),Z1501,Z1501⟩,⟨Z2388,Z7207,Z2388,Z2388⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z920,Z4560,Z920,Z920⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5749,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2697 116),(R (R Z7466 u55 55) u119 119),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4024 u8 8) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1137,Z4708,Z1137,Z1137⟩,⟨(R u101 Z1903 101),(R (R Z6846 u55 55) u119 119),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2979 121),Z7738,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4182,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1355 u89 89),(R (R (R Z4811 u8 8) u22 22) u72 72),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2191 u44 44) u59 59),(R (R Z7062 u46 46) u110 110),(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,Z3319⟩,⟨⟨Z754,(R Z4368 u22 22),Z754,Z754⟩,⟨Z1533,Z5070,Z1533,Z1533⟩,⟨(R u64 Z2443 64),(R (R Z7266 u46 46) u110 110),(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z947 27),Z4598,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1801,Z5869,Z1801,Z1801⟩,⟨Z2790,(R (R Z7533 u46 46) u110 110),Z2790,Z2790⟩⟩,⟨⟨Z482,(R Z4064 u22 22),Z482,Z482⟩,⟨Z1156,(R (R Z4740 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u101 Z1985 101),Z6896,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z3137 121),(R (R (R (R Z7785 u46 46) u55 55) u110 110) u119 119),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z647,Z4238,Z647,Z647⟩,⟨(R u27 Z1398 27),(R (R Z4832 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2256 108),(R (R Z7122 u46 46) u110 110),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3373⟩,⟨⟨Z776,Z4436,Z776,Z776⟩,⟨Z1552,Z5174,Z1552,Z1552⟩,⟨Z2548,Z7333,Z2548,Z2548⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z813,Z4488,Z813,Z813⟩,⟨(R u91 Z1598 91),Z5356,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,(R (R Z7385 u46 46) u110 110),Z2594,Z2594⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3883,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1013 u52 52),Z4642,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u116 Z1854 116),Z6759,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2909 u119 119) u128 128),Z7652,(R (R Z2909 u119 119) u128 128),(R (R Z2909 u119 119) u128 128)⟩⟩,⟨⟨(R u27 Z531 27),Z4116,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1229,(R (R Z4770 u8 8) u72 72),Z1229,Z1229⟩,⟨(R Z2059 u72 72),(R (R Z6957 u55 55) u119 119),(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u64 Z3221 64)⟩,⟨⟨Z700,Z4288,Z700,Z700⟩,⟨(R u21 Z1455 21),(R (R Z4867 u8 8) u72 72),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u37 Z2287 37),Z7178,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z866 65),Z4532,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1653,(R Z5504 u22 22),Z1653,Z1653⟩,⟨(R u116 Z2684 116),Z7444,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4000 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u116 Z1034 116),Z4676,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1890 101),Z6819,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2951 57),(R (R Z7699 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z582,Z4152,Z582,Z582⟩,⟨Z1318,(R (R (R Z4799 u8 8) u22 22) u72 72),Z1318,Z1318⟩,⟨Z2117,(R (R Z7007 u55 55) u119 119),Z2117,Z2117⟩,(R u64 Z3275 64)⟩,⟨⟨Z728,(R Z4336 u22 22),Z728,Z728⟩,⟨Z1510,(R (R Z4894 u8 8) u72 72),Z1510,Z1510⟩,⟨Z2402,(R (R Z7232 u46 46) u110 110),Z2402,Z2402⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3782,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z927,Z4568,Z927,Z927⟩,⟨(R Z1735 u38 38),Z5770,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 Z2708 37),Z7480,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4032 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1141,Z4716,Z1141,Z1141⟩,⟨(R u101 Z1935 101),(R (R Z6854 u55 55) u119 119),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2998,(R (R Z7754 u46 46) u110 110),Z2998,Z2998⟩⟩,⟨⟨(R u108 Z610 108),Z4198,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z4816 u8 8) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2197 108),(R (R Z7076 u46 46) u110 110),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3326⟩,⟨⟨Z759,Z4396,Z759,Z759⟩,⟨Z1538,(R Z5095 u22 22),Z1538,Z1538⟩,⟨(R u108 Z2466 108),(R (R Z7280 u46 46) u110 110),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3546⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨(R u91 Z970 91),Z4606,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1814,Z6714,Z1814,Z1814⟩,⟨Z2799,(R (R Z7540 u46 46) u110 110),Z2799,Z2799⟩⟩,⟨⟨Z491,Z4072,Z491,Z491⟩,⟨Z1180,(R (R Z4748 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u101 Z1997 101),(R (R Z6911 u46 46) u110 110),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z3144 121),(R (R Z7803 u46 46) u110 110),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z669,Z4246,Z669,Z669⟩,⟨(R u27 Z1402 27),(R (R Z4838 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2260 108),Z7132,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3380⟩,⟨⟨Z781,Z4446,Z781,Z781⟩,⟨(R u27 Z1559 27),Z5180,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2561,Z7344,Z2561,Z2561⟩,Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29036 ok29036)
