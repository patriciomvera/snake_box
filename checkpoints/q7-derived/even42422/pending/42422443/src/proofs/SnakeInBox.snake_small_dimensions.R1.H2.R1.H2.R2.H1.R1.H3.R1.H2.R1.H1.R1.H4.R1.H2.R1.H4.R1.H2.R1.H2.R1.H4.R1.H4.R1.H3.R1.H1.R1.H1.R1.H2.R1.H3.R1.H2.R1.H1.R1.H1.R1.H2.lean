import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s35798 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 7231862351899992031258) (lf 57349)) (node (lf 55528894308389) (lf 116557561380948) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298010295745849426076) (lf 8486529204579442917448) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1099008066820260036) (lf 6493947543058389352456) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 110512261111943) (lf 3391803) (lf 8707854082677108604960) (lf 110512261111943)) (node (lf 33538393350157) (lf 98967321215016) (lf 33538393350157) (lf 33538393350157)) (node (lf 1026932878649892996) (lf 990890333708189708) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1957999) (lf 9445372553860781031436) (lf 1957999) (lf 1957999))) (node (node (lf 10330428900450345598984) (lf 3449251) (lf 8781587024572645507120) (lf 10330428900450345598984)) (node (lf 1080969475564880040) (lf 136352864600136) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 5839167571) (lf 990890334647713818) (lf 5839167571) (lf 5839167571)) (node (lf 16712114389) (lf 720654007852498958) (lf 16712114389) (lf 16712114389))) (node (node (lf 990895282651873420) (lf 86870747430942) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526425) (lf 9150368779262130241576) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218653) (lf 1153018270220443696) (lf 139103322218653) (lf 139103322218653)) (node (lf 9335178535360133824700) (lf 792718200033984532) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1138823) (lf 3178773) (lf 7231970438291049119770) (lf 1138823)) (node (lf 99517145063557) (lf 1117015862219309152) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819325087) (lf 1144052859924365436) (lf 12819325087) (lf 12819325087)) (node (lf 6912811049) (lf 9445453616455050592264) (lf 6912811049) (lf 6912811049))) (node (node (lf 1155085) (lf 3293509) (lf 7231970443788607258660) (lf 1155085)) (node (lf 130303739076749) (lf 116559775957036) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712329) (lf 1112492471583473678) (lf 1712329) (lf 1712329)) (node (lf 1144045712696983726) (lf 6936669403027247153164) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 87421711769747) (lf 10470121500) (lf 8781713142954398154832) (lf 87421711769747)) (node (lf 103916265447589) (lf 16107995236) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007206597) (lf 990890335050367008) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 8707556835206096961550) (lf 2039929) (lf 2039929))) (node (node (lf 105014166282383) (lf 1144006673658003496) (lf 105014166282383) (lf 105014166282383)) (node (lf 1548349) (lf 9371954888128416448552) (lf 1548349) (lf 1548349)) (node (lf 17047437470) (lf 1071971072536854608) (lf 17047437470) (lf 17047437470)) (node (lf 70927023841377) (lf 11006148628) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 8781713113267584204826) (lf 4630683653)) (node (lf 11342766243) (lf 98966247473176) (lf 11342766243) (lf 11342766243)) (node (lf 106115691421873) (lf 806234502379896840) (lf 106115691421873) (lf 106115691421873)) (node (lf 16846282987) (lf 7674638242969750470664) (lf 16846282987) (lf 16846282987))) (node (node (lf 96217938911367) (lf 3490135) (lf 107763951239216) (lf 96217938911367)) (node (lf 131403519221927) (lf 136351119769646) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679499) (lf 2023444) (lf 1679499) (lf 1679499)) (node (lf 1153054011597390000) (lf 90169349013516) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 33537319477275) (lf 17046790270) (lf 33537319477275) (lf 33537319477275)) (node (lf 93696104730989123072213014) (lf 9150341751067296202780) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123159531028632) (lf 936847139790258212) (lf 123159531028632) (lf 123159531028632)) (node (lf 16846250171) (lf 8117306060842591354894) (lf 16846250171) (lf 16846250171))) (node (node (lf 53330676293663) (lf 864790093830291508) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311901) (lf 7084387488397454164012) (lf 68723839311901) (lf 68723839311901)) (node (lf 17248821457) (lf 7674476113383164837896) (lf 17248821457) (lf 17248821457)) (node (lf 141304358772929) (lf 846773490995822612) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1122439) (lf 3359023) (lf 130852622024736) (lf 1122439)) (node (lf 92919941079177) (lf 123155772080156) (lf 92919941079177) (lf 92919941079177)) (node (lf 7121298999747529801888) (lf 1153019920025387016) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104396091621) (lf 8707854069482969071624) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 83418980840616371656237074) (lf 3244397) (lf 140750642741316) (lf 83418980840616371656237074)) (node (lf 35737416605737) (lf 16107651130) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449747535) (lf 140749501890580) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 8781442889593360089100) (lf 2056371) (lf 2056371))) (node (node (lf 51131384569877) (lf 810733704162213916) (lf 51131384569877) (lf 51131384569877)) (node (lf 1515577) (lf 9150539909450900865052) (lf 1515577) (lf 1515577)) (node (lf 16846119067) (lf 15839158380) (lf 16846119067) (lf 16846119067)) (node (lf 139105067180253) (lf 7231970431693979353102) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 123705863938201) (lf 1144016569262653498) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399599773) (lf 9150611976940543574062) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504007331) (lf 9445372551661757775880) (lf 15504007331) (lf 15504007331)) (node (lf 3162371) (lf 1153035862406725652) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 90119) (lf 3178765) (lf 9445471640749164757018) (lf 90119)) (node (lf 88255274378863047984037892) (lf 131955623551060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 1117024662405972040) (lf 4362592287) (lf 4362592287)) (node (lf 9003074083391570215076) (lf 8117261021547782684680) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 756688309476966532) (lf 3309885) (lf 96768029491236) (lf 756688309476966532)) (node (lf 59927477723173) (lf 11274993704) (lf 59927477723173) (lf 59927477723173)) (node (lf 1884360) (lf 1071933685114978316) (lf 1884360) (lf 1884360)) (node (lf 13503584176538181550126) (lf 9395404812) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10268893321) (lf 3375485) (lf 8781641074365243818044) (lf 10268893321)) (node (lf 483379) (lf 16107864148) (lf 483379) (lf 483379)) (node (lf 1744981) (lf 738678303241830432) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 846754799297921038) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022421519) (lf 774711504212951080) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711622809) (lf 1080969474959999016) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344028) (lf 1071960077420576828) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 14093889002893577470014) (lf 990876586591076372) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 1335435) (lf 3293461) (lf 7674728324857902694426) (lf 1335435)) (node (lf 125906229502117) (lf 131956697292900) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 135803645329459) (lf 17114325151) (lf 17114325151)) (node (lf 8120770601) (lf 8117306057544056471560) (lf 8120770601) (lf 8120770601))) (node (node (lf 9887652997285959254020) (lf 3293515) (lf 7674728330355460833316) (lf 9887652997285959254020)) (node (lf 1062946280693858444) (lf 16107536428) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912455598217) (lf 990890333842407438) (lf 114912455598217) (lf 114912455598217)) (node (lf 141303419363537) (lf 8707556834106585333772) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 120409073885339) (lf 11678081070) (lf 9445804943405474496604) (lf 120409073885339)) (node (lf 1098981675520925874) (lf 16644964472) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 188024407908374) (lf 1071944680231256096) (lf 188024407908374) (lf 188024407908374)) (node (lf 1153058410315284664) (lf 6493974567954688507918) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10671579287) (lf 1008900883859898412) (lf 10671579287) (lf 10671579287)) (node (lf 68723839311931) (lf 1080990365681238056) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010313249) (lf 1153042462899437660) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023611969) (lf 936838887815544852) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13221568645) (lf 3211553) (lf 7231862355198526914592) (lf 13221568645)) (node (lf 15503515811) (lf 16107372568) (lf 15503515811) (lf 15503515811)) (node (lf 141300197744817) (lf 806241099449761800) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930565189677) (lf 8117414143935113560072) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 783713206178758790) (lf 3244381) (lf 130853695766576) (lf 783713206178758790)) (node (lf 131403384938639) (lf 105565196386356) (lf 131403384938639) (lf 131403384938639)) (node (lf 128657491853450) (lf 107764152565780) (lf 128657491853450) (lf 128657491853450)) (node (lf 1007667) (lf 96766418878476) (lf 1007667) (lf 1007667))) (node (node (lf 51129237069845) (lf 864774700667502616) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515671) (lf 7084324429206577840156) (lf 1515671) (lf 1515671)) (node (lf 1794139) (lf 1153019921904435236) (lf 1794139) (lf 1794139)) (node (lf 70926889607261) (lf 96766553096206) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 53330676293657) (lf 1008905281906409524) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570745373) (lf 9298023798844391161900) (lf 68723570745373) (lf 68723570745373)) (node (lf 17248821469) (lf 9445363544462503018504) (lf 17248821469) (lf 17248821469)) (node (lf 141304224686273) (lf 1071953475719790612) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1237127) (lf 3211569) (lf 8707655924293503942688) (lf 1237127)) (node (lf 101716168319113) (lf 138548935098396) (lf 101716168319113) (lf 101716168319113)) (node (lf 9445602264933327044768) (lf 98415686090764) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104396091565) (lf 9445795890026731372552) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2080579607) (lf 3162479) (lf 140751448047696) (lf 2080579607)) (node (lf 1369129474381414440) (lf 116561118134336) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 53331750412361) (lf 10335182874) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056518695862450) (lf 8117450174931155845132) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506840682651) (lf 954848892238331932) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639541) (lf 9372062967922403770396) (lf 8120639541) (lf 8120639541)) (node (lf 51133398294557) (lf 17181335680) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719037) (lf 8117450176030667472910) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1008894837821505688) (lf 1008911878976176192) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557138589) (lf 9297996781644673400884) (lf 106115557138589) (lf 106115557138589)) (node (lf 7315693637) (lf 9126969352) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 1071986461069115412) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3293453) (lf 114359544709146) (lf 286739)) (node (lf 95119098552483) (lf 125353654517846) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523341883) (lf 9372063005305799114848) (lf 8523341883) (lf 8523341883)) (node (lf 15504007335) (lf 87970057289736) (lf 15504007335) (lf 15504007335))) (node (node (lf 900812294652502150) (lf 3408193) (lf 120957285662756) (lf 900812294652502150)) (node (lf 103915728511141) (lf 16107503656) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646665) (lf 806229005224329230) (lf 1646665) (lf 1646665)) (node (lf 132507192058031) (lf 936825693675880460) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12416393353) (lf 3539325) (lf 9445669822222513602628) (lf 12416393353)) (node (lf 1532083) (lf 1966166) (lf 1532083) (lf 1532083)) (node (lf 12544308438262509879364) (lf 10738393120) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9298276040562678857908) (lf 1071934784021889038) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10551816850933027094542) (lf 864783496760524840) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 105016045559963) (lf 8412616109902717845544) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114603739) (lf 1071964475467087940) (lf 17114603739) (lf 17114603739)) (node (lf 141304358887615) (lf 10737680404) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 872488965) (lf 3424537) (lf 9445615755937240875034) (lf 872488965)) (node (lf 8412490009117514285188) (lf 136355549110392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738221944865) (lf 1112467182413004808) (lf 35738221944865) (lf 35738221944865)) (node (lf 1621361843262521384) (lf 103363220307976) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 918828891447050372) (lf 3244369) (lf 8781587017975575740452) (lf 918828891447050372)) (node (lf 26941189316623) (lf 98967723868206) (lf 26941189316623) (lf 26941189316623)) (node (lf 876623) (lf 1112519959374577678) (lf 876623) (lf 876623)) (node (lf 141303419347121) (lf 6493974566855176880140) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6862900449933387776138) (lf 13422911560) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 516153) (lf 139654620758136) (lf 516153) (lf 516153)) (node (lf 16711852233) (lf 12013830180) (lf 16711852233) (lf 16711852233)) (node (lf 8523833403) (lf 8117288046444081840142) (lf 8523833403) (lf 8523833403))) (node (node (lf 12819095695) (lf 1135001673426501676) (lf 12819095695) (lf 12819095695)) (node (lf 33539064438813) (lf 9372080988917983051816) (lf 33539064438813) (lf 33539064438813)) (node (lf 1585337444088807456) (lf 630578715964833800) (lf 1585337444088807456) (lf 1585337444088807456)) (node (lf 70926620958785) (lf 1153011673150554132) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1105927) (lf 3359011) (lf 8781388857392947822624) (lf 1105927)) (node (lf 1384489) (lf 94568469331996) (lf 1384489) (lf 1384489)) (node (lf 141300197728441) (lf 936847137911209992) (lf 141300197728441) (lf 141300197728441)) (node (lf 1639370194860933164) (lf 8117450172732132589576) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14161240211) (lf 3375457) (lf 120958896275516) (lf 14161240211)) (node (lf 1071953480082833550) (lf 125356405981236) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027432077) (lf 120952453488660) (lf 14027432077) (lf 14027432077)) (node (lf 2007267) (lf 120955675049996) (lf 2007267) (lf 2007267))) (node (node (lf 18143888187405) (lf 1035911486507892760) (lf 18143888187405) (lf 18143888187405)) (node (lf 1466519) (lf 7084360458003596869660) (lf 1466519) (lf 1466519)) (node (lf 1810651) (lf 12616958003) (lf 1810651) (lf 1810651)) (node (lf 68726792364093) (lf 120955809267726) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10625756967207516209176) (lf 1135006071473012788) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95509714816837451367415836) (lf 8412724198492798189612) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 141302345474209) (lf 6051171642093026263048) (lf 141302345474209) (lf 141302345474209)) (node (lf 141303956119745) (lf 936856480001851412) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 9740061028098481635332) (lf 3424565) (lf 7674728328156437577760) (lf 9740061028098481635332)) (node (lf 792726454291169416) (lf 95668115193886) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 55531042054213) (lf 12013633548) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497500845) (lf 6051171644292049518604) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671562903) (lf 3482023) (lf 130857722298476) (lf 10671562903)) (node (lf 106114751766697) (lf 136352327729216) (lf 106114751766697) (lf 106114751766697)) (node (lf 184724396580942) (lf 846775146571595802) (lf 184724396580942) (lf 184724396580942)) (node (lf 8121131061) (lf 8117504218126684389388) (lf 8121131061) (lf 8121131061))) (node (node (lf 103914654638221) (lf 131951865454620) (lf 103914654638221) (lf 103914654638221)) (node (lf 3825541145) (lf 8412490009113151242280) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057693) (lf 936847140595564592) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527069) (lf 8117504219226196017166) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1008911880453062808) (lf 1116998270033264704) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139101174472861) (lf 9298023806540972556346) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930162274341) (lf 936823494652624904) (lf 59930162274341) (lf 59930162274341)) (node (lf 3514795) (lf 6936696432321592819738) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3244303) (lf 7231916395095520575514) (lf 1106053)) (node (lf 125906229436579) (lf 139647305891926) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575599) (lf 9372081021903331885156) (lf 12953575599) (lf 12953575599)) (node (lf 6913040457) (lf 7674566185375712411656) (lf 6913040457) (lf 6913040457))) (node (node (lf 221195) (lf 3178821) (lf 7674638258362913259556) (lf 221195)) (node (lf 130304812916909) (lf 98967589650476) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436416009) (lf 12013649934) (lf 5436416009) (lf 5436416009)) (node (lf 140203773452463) (lf 1152998479010889740) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 85231410240267290920763402) (lf 3441023) (lf 9445804930211334963268) (lf 85231410240267290920763402)) (node (lf 33538661720085) (lf 16107962464) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330785989) (lf 846764694902824992) (lf 121510330785989) (lf 121510330785989)) (node (lf 974935) (lf 6493947546356924235790) (lf 974935) (lf 974935))) (node (node (lf 105014166282395) (lf 1026913083346157608) (lf 105014166282395) (lf 105014166282395)) (node (lf 1126004373065261234) (lf 1080980470076440616) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 17047486682) (lf 990906279244038224) (lf 17047486682) (lf 17047486682)) (node (lf 17114718399) (lf 936836688792256532) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1409392645) (lf 3277083) (lf 9445669799132769419290) (lf 1409392645)) (node (lf 1368103) (lf 1144050654123114616) (lf 1368103) (lf 1368103)) (node (lf 70922862534689) (lf 806229004821676040) (lf 70922862534689) (lf 70922862534689)) (node (lf 16040960235) (lf 129751499767816) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448981879698046982) (lf 3424597) (lf 9445723847825856102436) (lf 9961448981879698046982)) (node (lf 11142112670088899641358) (lf 123156980039726) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 876635) (lf 87964353036308) (lf 876635) (lf 876635)) (node (lf 1153054011731837104) (lf 8117288045344570212364) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 8043618172539877081226) (lf 15301959780) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 516119) (lf 7084306414808068325404) (lf 516119) (lf 516119)) (node (lf 15101141145) (lf 846766893926080548) (lf 15101141145) (lf 15101141145)) (node (lf 16980598971) (lf 90169483231246) (lf 16980598971) (lf 16980598971))) (node (node (lf 35736342749213) (lf 1026916381881040942) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738221977629) (lf 6862999537914772619308) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101304993) (lf 76974940848136) (lf 15101304993) (lf 15101304993)) (node (lf 141304359002305) (lf 13959299092) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9666265043505212620807) (lf 3309861) (lf 107762877497376) (lf 9666265043505212620807)) (node (lf 2751766537) (lf 105563585773596) (lf 2751766537) (lf 2751766537)) (node (lf 106115288670369) (lf 1112510063367127048) (lf 106115288670369) (lf 106115288670369)) (node (lf 139104396091627) (lf 8117504215927661133832) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46731190542357) (lf 3514795) (lf 114362363281476) (lf 46731190542357)) (node (lf 1450033) (lf 105565599039546) (lf 1450033) (lf 1450033)) (node (lf 15906611405) (lf 129750358917140) (lf 15906611405) (lf 15906611405)) (node (lf 2023651) (lf 6936768482219049484300) (lf 2023651) (lf 2023651))) (node (node (lf 51129505521677) (lf 711654512359882780) (lf 51129505521677) (lf 51129505521677)) (node (lf 1368215) (lf 7822320292945868685340) (lf 1368215) (lf 1368215)) (node (lf 1794259) (lf 13960110160) (lf 1794259) (lf 1794259)) (node (lf 114852675792889672121417788) (lf 7231916388498450808846) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 106113677910169) (lf 1008908580441292858) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557187741) (lf 8412616113201252728878) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345375905) (lf 7231763262812585050120) (lf 141302345375905) (lf 141302345375905)) (node (lf 9482770506747171569856) (lf 1153029265336860692) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 9740205152083657170950) (lf 3424567) (lf 8117504229121800667168) (lf 9740205152083657170950)) (node (lf 1417261) (lf 136350046027806) (lf 1417261) (lf 1417261)) (node (lf 11953940565910645915652) (lf 882782497342382092) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8855504637150434525356) (lf 7231763265011608305676) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1253401) (lf 3252619) (lf 8117450194722365145136) (lf 1253401)) (node (lf 864788446912544936) (lf 13422477384) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123159329734856) (lf 936847139119169562) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852564565) (lf 8781641047976964751372) (lf 7852564565) (lf 7852564565))) (node (node (lf 846764701413228684) (lf 756691608145297438) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12416622761) (lf 7379481348182792060968) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441861148) (lf 990888683031461936) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513900345131228) (lf 9445804900524521013262) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1017911383462019235) (lf 1008916277022687304) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 7084401006900703232156) (lf 1117024661869101120) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 134706081079493) (lf 1152996279987634184) (lf 134706081079493) (lf 134706081079493)) (node (lf 3424519) (lf 8707583863400931000346) (lf 3424519) (lf 3424519)))))) (node (node (node (node (node (lf 155653) (lf 3260681) (lf 7674584209669826576410) (lf 155653)) (node (lf 55528894341157) (lf 1008922874092453972) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808193998979228) (lf 1080989268317077576) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099008066820260004) (lf 6936669400828223897608) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 92919001325701) (lf 3440955) (lf 8781641058972081029152) (lf 92919001325701)) (node (lf 59927477755949) (lf 102265856147496) (lf 59927477755949) (lf 59927477755949)) (node (lf 1026937276696404100) (lf 1112510063635562508) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13503584176538450182222) (lf 693631310173995020) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10330428900450345582600) (lf 3506553) (lf 8707854091473201627184) (lf 10330428900450345582600)) (node (lf 1080969475564863656) (lf 138551887888456) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14698586323) (lf 1112510064575086618) (lf 14698586323) (lf 14698586323)) (node (lf 16712114357) (lf 738668406630416398) (lf 16712114357) (lf 16712114357))) (node (node (lf 990895282853224588) (lf 1008893187278503966) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16711688377) (lf 9371729708147047514152) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717661) (lf 882808893070671932) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872510601273245884) (lf 846761396367736852) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1204359) (lf 3195157) (lf 8117414153830718210074) (lf 1204359)) (node (lf 125906229469349) (lf 1135030260728823904) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325179) (lf 135800021213210) (lf 17114325179) (lf 17114325179)) (node (lf 8121000009) (lf 90169080578056) (lf 8121000009) (lf 8121000009))) (node (node (lf 1206980094170578948) (lf 3342661) (lf 7674692301558441803812) (lf 1206980094170578948)) (node (lf 130304812884109) (lf 11543429164) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027399305) (lf 882783596854009870) (lf 14027399305) (lf 14027399305)) (node (lf 141303419363565) (lf 7231817308207136849932) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 102815008792731) (lf 10604339230) (lf 9445795929609149972560) (lf 102815008792731)) (node (lf 134702859460773) (lf 136354743648356) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653364932) (lf 1062937480237834272) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13872528070710259515448) (lf 9445426598155821203470) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10805829775) (lf 810742500255236140) (lf 10805829775) (lf 10805829775)) (node (lf 35738222026805) (lf 8486529186987256873000) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 1153057308252569680) (lf 1843297) (lf 1843297)) (node (lf 70927023841345) (lf 792723697592205332) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4630814725) (lf 3473695) (lf 90170691190816) (lf 4630814725)) (node (lf 11745435815) (lf 102264782405656) (lf 11745435815) (lf 11745435815)) (node (lf 106115691421857) (lf 9127223304) (lf 106115691421857) (lf 106115691421857)) (node (lf 1126030764565946594) (lf 8117360100739585015816) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 86871016292486) (lf 3539287) (lf 114361021104176) (lf 86871016292486)) (node (lf 105015240155279) (lf 138550143057966) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925339) (lf 96760446189588) (lf 1925339) (lf 1925339)) (node (lf 1007733) (lf 6493992581253686394892) (lf 1007733) (lf 1007733))) (node (node (lf 51129505521691) (lf 756688309610414104) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515699) (lf 9371702679952213475356) (lf 1515699) (lf 1515699)) (node (lf 136354475966616) (lf 990890335318802468) (lf 136354475966616) (lf 136354475966616)) (node (lf 16846119099) (lf 8707601871202370748430) (lf 16846119099) (lf 16846119099))) (node (node (lf 35736342732825) (lf 900818890849321012) (lf 35736342732825) (lf 35736342732825)) (node (lf 33538661785629) (lf 9297996777246626889772) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101206689) (lf 8117197971152999383048) (lf 15101206689) (lf 15101206689)) (node (lf 141304224751857) (lf 936845484885409812) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 10134610055) (lf 3440943) (lf 140748226822176) (lf 10134610055)) (node (lf 97318121824393) (lf 125354795368476) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602264933595545776) (lf 639588116323221516) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132507057823949) (lf 8781641045777941495816) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 83418980840616371454885892) (lf 3260781) (lf 120960238452816) (lf 83418980840616371454885892)) (node (lf 1369121227842879528) (lf 136351925076026) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5436465167) (lf 720660606197432346) (lf 5436465167) (lf 5436465167)) (node (lf 1859795) (lf 7231970430594467725324) (lf 1859795) (lf 1859795))) (node (node (lf 51131384569869) (lf 837755301926486044) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543157) (lf 9150593952646429409308) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 15972810803) (lf 1810525) (lf 1810525)) (node (lf 139105067180221) (lf 8117414147233648443406) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 123708011454621) (lf 900825487919087680) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100906021037) (lf 9150620984139798331438) (lf 139100906021037) (lf 139100906021037)) (node (lf 1053968771944571042) (lf 693629111150739464) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3195139) (lf 1062970465587003412) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155655) (lf 3195149) (lf 96767358402586) (lf 155655)) (node (lf 88255274414891845003001860) (lf 1135023663659057236) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523358271) (lf 1080987070099095636) (lf 8523358271) (lf 8523358271)) (node (lf 1099008066820014244) (lf 8707556831907562078216) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 900803497552822404) (lf 3326269) (lf 103365099356196) (lf 900803497552822404)) (node (lf 59926403915789) (lf 123156577386536) (lf 59926403915789) (lf 59926403915789)) (node (lf 1638534) (lf 1153019920293822476) (lf 1638534) (lf 1638534)) (node (lf 132507192090855) (lf 792710503452540940) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 101715631349897) (lf 3391869) (lf 8781713131959281877052) (lf 101715631349897)) (node (lf 417827) (lf 138552693194836) (lf 417827) (lf 417827)) (node (lf 51132995625029) (lf 806234503990509600) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443547861) (lf 882783596853755918) (lf 16443547861) (lf 16443547861))) (node (node (lf 34636831121423) (lf 783718703467708456) (lf 34636831121423) (lf 34636831121423)) (node (lf 11585104751533025091634) (lf 9150449844055423057960) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9298167940976811278492) (lf 936856486645727300) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304358985967) (lf 1062934181702746132) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1335443) (lf 3326229) (lf 8117450182627737239578) (lf 1335443)) (node (lf 125906229436549) (lf 1135032459752079460) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 806221308240166920) (lf 1581121) (lf 1581121)) (node (lf 1621361843396968520) (lf 8707601867903835865096) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 95118293049477) (lf 3342667) (lf 8117450188125295378468) (lf 95118293049477)) (node (lf 1062952877965025420) (lf 136350985551916) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 13490495625) (lf 1062947927880466446) (lf 13490495625) (lf 13490495625)) (node (lf 141303419363505) (lf 8781343810401557757964) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 102815008776339) (lf 12080734260) (lf 102815008776339) (lf 102815008776339)) (node (lf 1098979476296319140) (lf 16913399932) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101239497) (lf 1153009474127421472) (lf 15101239497) (lf 15101239497)) (node (lf 2056315) (lf 6936696425724523053070) (lf 2056315) (lf 2056315))) (node (node (lf 10671579279) (lf 1026915282369413164) (lf 10671579279) (lf 10671579279)) (node (lf 33539064504365) (lf 9150620980841263448104) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010214945) (lf 1153057309057876060) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889590881) (lf 990882084149297172) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 11074117765) (lf 3244321) (lf 7674584212968361459744) (lf 11074117765)) (node (lf 15503581351) (lf 139648178307096) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744801) (lf 1112485874110955528) (lf 141300197744801) (lf 141300197744801)) (node (lf 68726792478765) (lf 8707709954294892953608) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1812111379) (lf 3277149) (lf 140749300564016) (lf 1812111379)) (node (lf 131404458745999) (lf 109963242962996) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432133) (lf 114354578415636) (lf 14027432133) (lf 14027432133)) (node (lf 111830139851395718072385586) (lf 103363488743436) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537051025421) (lf 83572212547608) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023609) (lf 1080958479038251036) (lf 2023609) (lf 2023609)) (node (lf 6241869851) (lf 11811577904) (lf 6241869851) (lf 6241869851)) (node (lf 70926889492573) (lf 103363622961166) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10625612834976808796184) (lf 1026919680415924276) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 95507501207548606221221916) (lf 8412616112101741101100) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15101304993) (lf 639585915219591176) (lf 15101304993) (lf 15101304993)) (node (lf 141304224555201) (lf 882808885621522452) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1368199) (lf 3309873) (lf 8781442900588476366880) (lf 1368199)) (node (lf 101716705222793) (lf 139648446742556) (lf 101716705222793) (lf 101716705222793)) (node (lf 9445602263833815416992) (lf 806229005090111500) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132507057627309) (lf 9445804897225986129928) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5838675991) (lf 3211631) (lf 129757136912476) (lf 5838675991)) (node (lf 132503030849709) (lf 123158187999296) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513262256791076936) (lf 12013748250) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007157) (lf 8707745985290935238668) (lf 2007157) (lf 2007157))) (node (node (lf 103914386186381) (lf 1008892087766876188) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543145) (lf 7822176178857304195102) (lf 4362543145) (lf 4362543145)) (node (lf 68725718605853) (lf 846773490995847216) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224653533) (lf 8707745986390446866446) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8265006124671624773784) (lf 1026926277485690944) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139101174472885) (lf 864790090273521716) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315693605) (lf 792708304429285384) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 1153051255569743892) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548883) (lf 3326221) (lf 120956614574106) (lf 548883)) (node (lf 99517145063587) (lf 126453166162006) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228243487) (lf 1080990369707769956) (lf 4228243487) (lf 4228243487)) (node (lf 16040911015) (lf 6493974564656153624584) (lf 16040911015) (lf 16040911015))) (node (node (lf 900812294652502148) (lf 3440961) (lf 129753378816036) (lf 900812294652502148)) (node (lf 97318390243469) (lf 136350717116456) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416069) (lf 806232303759261710) (lf 5436416069) (lf 5436416069)) (node (lf 140203907735727) (lf 990868890009632780) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 828750302635278472) (lf 3359103) (lf 8707854102468317904964) (lf 828750302635278472)) (node (lf 1466531) (lf 16643981398) (lf 1466531) (lf 1466531)) (node (lf 12544308438262509879316) (lf 16577200160) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 991351) (lf 1152999578522517518) (lf 991351) (lf 991351))) (node (node (lf 10551816850382935736334) (lf 900812293779554344) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 138001394393243) (lf 8486403086197690269736) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101288607) (lf 1153029268759904324) (lf 15101288607) (lf 15101288607)) (node (lf 17249067199) (lf 792721498568917012) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 1409359877) (lf 3162395) (lf 8117504225823265783834) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 138554572365948) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862567473) (lf 74770213404680) (lf 70922862567473) (lf 70922862567473)) (node (lf 1925227) (lf 107761266884616) (lf 1925227) (lf 1925227))) (node (node (lf 918828892453707914) (lf 3260753) (lf 9445669804630327558180) (lf 918828892453707914)) (node (lf 61026184060943) (lf 102266258800686) (lf 61026184060943) (lf 61026184060943)) (node (lf 647179) (lf 1153019920428040206) (lf 647179) (lf 647179)) (node (lf 132507057660081) (lf 6936696424625011425292) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8043492070650799079562) (lf 14228217940) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 516147) (lf 139654889193596) (lf 516147) (lf 516147)) (node (lf 14295834777) (lf 11006828580) (lf 14295834777) (lf 14295834777)) (node (lf 17114833147) (lf 8707583856803861233678) (lf 17114833147) (lf 17114833147))) (node (node (lf 7010483411371519295630) (lf 1144008872681259052) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570860077) (lf 7379481350381815316524) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843421) (lf 5682227753418909384712) (lf 1843421) (lf 1843421)) (node (lf 14167680482238152835136) (lf 11811553300) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 9445471644047699640352) (lf 1006706695)) (node (lf 2751782921) (lf 95667980976156) (lf 2751782921) (lf 2751782921)) (node (lf 106115557105825) (lf 1112503466297262088) (lf 106115557105825) (lf 106115557105825)) (node (lf 1639378441399517228) (lf 8707745983091911983112) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 945853788618670227) (lf 3408225) (lf 129754989428796) (lf 945853788618670227)) (node (lf 1071961176731410574) (lf 16107601972) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832738501) (lf 120958292295700) (lf 14832738501) (lf 14832738501)) (node (lf 2007251) (lf 129751768203276) (lf 2007251) (lf 2007251))) (node (node (lf 33537319477269) (lf 131951597019160) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564839) (lf 9297969746852769595420) (lf 1564839) (lf 1564839)) (node (lf 14832853203) (lf 12617932860) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672658419804) (lf 129751902421006) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88521357631641) (lf 1144013270727770164) (lf 88521357631641) (lf 88521357631641)) (node (lf 95509714830349899516968988) (lf 8486529189186280128556) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 17248821457) (lf 78074452492296) (lf 17248821457) (lf 17248821457)) (node (lf 141303419248833) (lf 990899676335603732) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 9740205143286557491204) (lf 3522869) (lf 8117450185926272122912) (lf 9740205143286557491204)) (node (lf 828755251310133384) (lf 98966650126366) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 11953940565910847266882) (lf 16577036300) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 139104127393965) (lf 78074720927756) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671546515) (lf 3359091) (lf 8117414165925346115632) (lf 10671546515)) (node (lf 132503030833321) (lf 138551351017536) (lf 132503030833321) (lf 132503030833321)) (node (lf 184724396580936) (lf 1112492472388780058) (lf 184724396580936) (lf 184724396580936)) (node (lf 8389566565) (lf 8781587004781436207116) (lf 8389566565) (lf 8389566565))) (node (node (lf 121506840682637) (lf 1116978478823964700) (lf 121506840682637) (lf 121506840682637)) (node (lf 8120639529) (lf 1080958479843557416) (lf 8120639529) (lf 8120639529)) (node (lf 68725718556701) (lf 1112503468981616688) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664527037) (lf 8707854072781503954958) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10699552943005363372067) (lf 1135012668542779456) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 139100905971885) (lf 8412670162993851039802) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307497681093) (lf 990866690986377224) (lf 130307497681093) (lf 130307497681093)) (node (lf 3547567) (lf 7231844337501482516506) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3260687) (lf 7674638252865355120666) (lf 1138821)) (node (lf 99517413531813) (lf 1026943869671735392) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575583) (lf 1117024664419237990) (lf 12953575583) (lf 12953575583)) (node (lf 6913040425) (lf 8117288043145546956808) (lf 6913040425) (lf 6913040425))) (node (node (lf 1155211) (lf 3195205) (lf 8117360116132747804708) (lf 1155211)) (node (lf 130304007577741) (lf 102266124582956) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399365) (lf 806241099852414990) (lf 14027399365) (lf 14027399365)) (node (lf 1144046262788374758) (lf 5903651734897633214476) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 85232590831888008332066826) (lf 3539327) (lf 8707854109065387671632) (lf 85232590831888008332066826)) (node (lf 93091568025198314593337380) (lf 136354475212896) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832804037) (lf 936836688792412192) (lf 14832804037) (lf 14832804037)) (node (lf 2040055) (lf 6936669404126758780942) (lf 2040055) (lf 2040055))) (node (node (lf 10805829787) (lf 1035920282600914984) (lf 10805829787) (lf 10805829787)) (node (lf 9224227824150620029082) (lf 8412724196293774934056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15034171550) (lf 1112510068198965328) (lf 15034171550) (lf 15034171550)) (node (lf 9445881521099734106302) (lf 990879885126008852) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483134469) (lf 3326235) (lf 8707854079378573721626) (lf 2483134469)) (node (lf 3154452519) (lf 1144052853146370172) (lf 3154452519) (lf 3154452519)) (node (lf 70922862469153) (lf 1112473779482869768) (lf 70922862469153) (lf 70922862469153)) (node (lf 15906726115) (lf 130851011411976) (lf 15906726115) (lf 15906726115))) (node (node (lf 9961593097067773902854) (lf 3490133) (lf 8781713118765142343716) (lf 9961593097067773902854)) (node (lf 11142328850567662002214) (lf 125356003328046) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 12175328519692063621130) (lf 98417296834580) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1085498367919390896) (lf 8707583855704349605900) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1286173) (lf 1966219) (lf 1286173) (lf 1286173)) (node (lf 974911) (lf 7379454319987958022172) (lf 974911) (lf 974911)) (node (lf 16711950489) (lf 846775147242684452) (lf 16711950489) (lf 16711950489)) (node (lf 17114816747) (lf 6493992582353198022670) (lf 17114816747) (lf 17114816747))) (node (node (lf 53328528793629) (lf 1035923581135798318) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723839311925) (lf 7084360466799689891884) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843409) (lf 6493884492663606050824) (lf 1843409) (lf 1843409)) (node (lf 141304358969537) (lf 14764703764) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 9597689991) (lf 3326245) (lf 114359947362336) (lf 9597689991)) (node (lf 3288670217) (lf 109961632350236) (lf 3288670217) (lf 3288670217)) (node (lf 141300197695665) (lf 1062947927477813256) (lf 141300197695665) (lf 141300197695665)) (node (lf 139104127639781) (lf 8707800026287440527368) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 46732801155093) (lf 3309929) (lf 120959433146436) (lf 46732801155093)) (node (lf 26941189365801) (lf 109963645616186) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832738445) (lf 135805524606996) (lf 14832738445) (lf 14832738445)) (node (lf 2023603) (lf 7674638245168773726220) (lf 2023603) (lf 2023603))) (node (node (lf 51131384602653) (lf 756690508633669660) (lf 51131384602653) (lf 51131384602653)) (node (lf 2023591) (lf 8412616103305648078876) (lf 2023591) (lf 2023591)) (node (lf 2056411) (lf 16577593424) (lf 2056411) (lf 2056411)) (node (lf 114852675792886373586534460) (lf 8117360104038119899150) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 123705863954585) (lf 1035930178205564986) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472891) (lf 8486403089496225153070) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504023779) (lf 8117206978352254140424) (lf 15504023779) (lf 15504023779)) (node (lf 9482770506746634698944) (lf 990906273405468692) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 9740205152083657170948) (lf 3506487) (lf 8707800039481580060704) (lf 9740205152083657170948)) (node (lf 33538393350181) (lf 138549069316126) (lf 33538393350181) (lf 33538393350181)) (node (lf 125908377215173) (lf 882803942651101196) (lf 125908377215173) (lf 125908377215173)) (node (lf 9298240007368015970476) (lf 8117206980551277395980) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 18143619751945) (lf 3375481) (lf 8707746005082144538672) (lf 18143619751945)) (node (lf 8855301943827497320616) (lf 123158724870216) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 131955422757064) (lf 936833392875012122) (lf 131955422757064) (lf 131955422757064)) (node (lf 7852433461) (lf 9445723834631716569100) (lf 7852433461) (lf 7852433461))) (node (node (lf 990879889489084556) (lf 810734803673841694) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12416622745) (lf 8264925063722461151272) (lf 12416622745) (lf 12416622745)) (node (lf 12839492372788973043740) (lf 1112510066051481648) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872513900345131196) (lf 720660604922314772) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1351717) (lf 1035937874786959432) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401697964) (lf 1135039060378615872) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134706081079461) (lf 5903651732698609958920) (lf 134706081079461) (lf 134706081079461)) (node (lf 3457287) (lf 90170288537626) (lf 3457287) (lf 3457287)))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 8117306067439661121562) (lf 286725)) (node (lf 88253503491431971867082756) (lf 1026937272601968724) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592315) (lf 9150611991234194735176) (lf 4362592315) (lf 4362592315)) (node (lf 1062975421309026468) (lf 7231817306008113594376) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 110511187370117) (lf 3522875) (lf 8781713116566119088160) (lf 110511187370117)) (node (lf 59926672416781) (lf 105564391079976) (lf 59926672416781) (lf 59926672416781)) (node (lf 1026937276964839556) (lf 1062947927746248716) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13503516619794991923246) (lf 720652908340871180) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 88520954929289) (lf 3187075) (lf 8781641067768174051376) (lf 88520954929289)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1071941381091909658) (lf 14295916691) (lf 14295916691)) (node (lf 16980549861) (lf 9529622542) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302559) (lf 1134993976845107230) (lf 1302559) (lf 1302559)) (node (lf 12416524441) (lf 7822257249148155150376) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811344076) (lf 990895278289027123) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2089087) (lf 882790193923571732) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335431) (lf 3227925) (lf 8707709964190497603610) (lf 1335431)) (node (lf 125905424130181) (lf 1144037459983581280) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819226783) (lf 135800423866400) (lf 12819226783) (lf 12819226783)) (node (lf 8120999977) (lf 7231862342004387381256) (lf 8120999977) (lf 8120999977))) (node (node (lf 1206988890263601156) (lf 3162443) (lf 8117414159328276348964) (lf 1206988890263601156)) (node (lf 846773498580074636) (lf 123156845821996) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1646729) (lf 882803942785318926) (lf 1646729) (lf 1646729)) (node (lf 132507192107217) (lf 7674539165976971395084) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 120407194837147) (lf 11275427880) (lf 9445804936808404729936) (lf 120407194837147)) (node (lf 846777897163571364) (lf 138553766936676) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1540295949585891350) (lf 1062947929088426016) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16712114361) (lf 6051252710184853962766) (lf 16712114361) (lf 16712114361))) (node (node (lf 12819112095) (lf 837764098019508268) (lf 12819112095) (lf 12819112095)) (node (lf 35738222026797) (lf 1080989266169593896) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010313297) (lf 1112518865097424988) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023808609) (lf 846766893925957652) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 9463472261) (lf 3490079) (lf 6493992592248802672672) (lf 9463472261)) (node (lf 11342766215) (lf 105563317338136) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744829) (lf 12013600776) (lf 141300197744829) (lf 141300197744829)) (node (lf 1941613) (lf 8707655911099364409352) (lf 1941613) (lf 1941613))) (node (node (lf 95667109314694) (lf 3178845) (lf 120958090969136) (lf 95667109314694)) (node (lf 131404458762415) (lf 139649654702126) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794187) (lf 98418102239252) (lf 1794187) (lf 1794187)) (node (lf 958515) (lf 6936714439023520940044) (lf 958515) (lf 958515))) (node (node (lf 15944730714125) (lf 774702708119928856) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564857) (lf 6641602571436743295004) (lf 1564857) (lf 1564857)) (node (lf 136354475868312) (lf 1062947929356861476) (lf 136354475868312) (lf 136354475868312)) (node (lf 9372081034554964132026) (lf 8781388847497343172622) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53328528777241) (lf 954862086377865268) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570810925) (lf 8412580083304722071596) (lf 68723570810925) (lf 68723570810925)) (node (lf 17248821409) (lf 8707493781512778776584) (lf 17248821409) (lf 17248821409)) (node (lf 141304224751809) (lf 990888681219162132) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 11208351879) (lf 3506479) (lf 7674638256163890004000) (lf 11208351879)) (node (lf 101716705222821) (lf 16107405340) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602264933595545760) (lf 806222408020246540) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507057823917) (lf 9445723832432693313544) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 83418980840616371656237060) (lf 3309933) (lf 129756331606096) (lf 83418980840616371656237060)) (node (lf 1369129474381430828) (lf 138550948364346) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449731087) (lf 738675004706947098) (lf 7449731087) (lf 7449731087)) (node (lf 1859763) (lf 8117414146134136815628) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397517) (lf 864776899690758172) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825639465) (lf 9371954881531346681884) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057755) (lf 15973376110) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067049149) (lf 8781496933888400261134) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 123708011454617) (lf 954868683447631936) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100906021021) (lf 1117024660661141550) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 720650709317615624) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 1071977664975962132) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286727) (lf 3244301) (lf 103364428267546) (lf 286727)) (node (lf 88255274414894044026257412) (lf 1144030862913814612) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228341807) (lf 9298185950421209350228) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 8781343808202534502408) (lf 1892455) (lf 1892455))) (node (node (lf 900812293645844612) (lf 3350935) (lf 107763145932836) (lf 900812293645844612)) (node (lf 59927477723149) (lf 125355600674856) (lf 59927477723149) (lf 59927477723149)) (node (lf 15436677254) (lf 1153057303689166860) (lf 15436677254) (lf 15436677254)) (node (lf 140203907735787) (lf 846753699786293260) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10805780617) (lf 3416479) (lf 8117504248913009967172) (lf 10805780617)) (node (lf 417811) (lf 15033172054) (lf 417811) (lf 417811)) (node (lf 51132995510293) (lf 10737836064) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443547829) (lf 936826793187508238) (lf 16443547829) (lf 16443547829))) (node (node (lf 17044242358287) (lf 810740301231980584) (lf 17044242358287) (lf 17044242358287)) (node (lf 94905178124558541550665754) (lf 9298023796645367906344) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298154428528259072156) (lf 990899682174271556) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17249067259) (lf 1153006175592333332) (lf 17249067259) (lf 17249067259)))) (node (node (node (lf 729663413244969092) (lf 3375385) (lf 8707745992987516633114) (lf 729663413244969092)) (node (lf 6641602578041397330052) (lf 1144039659006836836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356162593) (lf 1112466082901360648) (lf 35738356162593) (lf 35738356162593)) (node (lf 1621351947657871400) (lf 8781388844198808289288) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 774704907278172292) (lf 3178833) (lf 9445615761434799013924) (lf 774704907278172292)) (node (lf 1062952877763625100) (lf 138550008840236) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027399305) (lf 1112518859862933518) (lf 14027399305) (lf 14027399305)) (node (lf 132507191877809) (lf 9445426597056309575692) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 120407194820755) (lf 12483387450) (lf 120407194820755) (lf 120407194820755)) (node (lf 1098981675319574692) (lf 17047617662) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711950549) (lf 1153057305031344160) (lf 16711950549) (lf 16711950549)) (node (lf 8523849851) (lf 7231844330904412749838) (lf 8523849851) (lf 8523849851))) (node (node (lf 12819095707) (lf 1035922481624170540) (lf 12819095707) (lf 12819095707)) (node (lf 33539064504349) (lf 1117024660258488360) (lf 33539064504349) (lf 33539064504349)) (node (lf 1585320401323032608) (lf 1153051258992459884) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 70926889590849) (lf 1062939679260966932) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13221601413) (lf 3277089) (lf 8117306070738196004896) (lf 13221601413)) (node (lf 15503515783) (lf 86871887822876) (lf 15503515783) (lf 15503515783)) (node (lf 106115557171377) (lf 846775145363636232) (lf 106115557171377) (lf 106115557171377)) (node (lf 68726792429613) (lf 8781496930589865377800) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10403111059) (lf 3342685) (lf 107764756545596) (lf 10403111059)) (node (lf 855780697969049742) (lf 116560312827956) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832771277) (lf 114361222430740) (lf 14832771277) (lf 14832771277)) (node (lf 2023669) (lf 107761535320076) (lf 2023669) (lf 2023669))) (node (node (lf 51129237069837) (lf 1008889888743620632) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564851) (lf 9297933718055750565916) (lf 1564851) (lf 1564851)) (node (lf 6107586587) (lf 12013928496) (lf 6107586587) (lf 6107586587)) (node (lf 70926889492541) (lf 107761669537806) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10625756950164884652056) (lf 1035926879670681652) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 95509714830349899919687724) (lf 1080973873275011116) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 141302345474257) (lf 5682236760618164142088) (lf 141302345474257) (lf 141302345474257)) (node (lf 141303956250849) (lf 990895278289027092) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1122313) (lf 3375413) (lf 8117414157129253093408) (lf 1122313)) (node (lf 6789194545579406164104) (lf 92369580261406) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 565315) (lf 806232303625043980) (lf 565315) (lf 565315)) (node (lf 139104127590605) (lf 639588114242846732) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5838725143) (lf 3285391) (lf 130856648556636) (lf 5838725143)) (node (lf 132503030849705) (lf 125357211287616) (lf 132503030849705) (lf 132503030849705)) (node (lf 1513262256791076936) (lf 792718200235491354) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389599349) (lf 8781532961585907662860) (lf 8389599349) (lf 8389599349))) (node (node (lf 121506572230797) (lf 1026906486276390940) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362543129) (lf 9150539910550412492830) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057749) (lf 846775148047990832) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224653501) (lf 8781532962685419290638) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1008911880453079196) (lf 1035933476740448320) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557073053) (lf 9298023803242437673012) (lf 106115557073053) (lf 106115557073053)) (node (lf 7852564549) (lf 846751500763037704) (lf 7852564549) (lf 7852564549)) (node (lf 3416479) (lf 1153052355081388052) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548899) (lf 3162383) (lf 129752707727386) (lf 548899)) (node (lf 125905424130211) (lf 16107266134) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523341855) (lf 9150621013826612281444) (lf 8523341855) (lf 8523341855)) (node (lf 1108016365720846502) (lf 6936696422425988169736) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 106507) (lf 3522881) (lf 130852890460196) (lf 106507)) (node (lf 130304007577765) (lf 138549740404776) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120437257) (lf 806234502782550030) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773485287) (lf 1062926485121302540) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1269787) (lf 3383707) (lf 8781641078763290329156) (lf 1269787)) (node (lf 1466515) (lf 16912449622) (lf 1466515) (lf 1466515)) (node (lf 14832804051) (lf 792721498770374688) (lf 14832804051) (lf 14832804051)) (node (lf 1040503) (lf 6051225688587089690638) (lf 1040503) (lf 1040503))) (node (node (lf 88521357615255) (lf 954855489308098600) (lf 88521357615255) (lf 88521357615255)) (node (lf 138001528610971) (lf 1080973873006575656) (lf 138001528610971) (lf 138001528610971)) (node (lf 17114603679) (lf 1153057307447263300) (lf 17114603679) (lf 17114603679)) (node (lf 17114816751) (lf 846764694902669332) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 2483101701) (lf 3195163) (lf 8707800036183045177370) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 139654083993726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862567457) (lf 98415417655304) (lf 70922862567457) (lf 70922862567457)) (node (lf 7449976939) (lf 114358336749576) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046286980775231620) (lf 3293521) (lf 8707854084876131860516) (lf 7527046286980775231620)) (node (lf 61026049777679) (lf 105564793733166) (lf 61026049777679) (lf 61026049777679)) (node (lf 745539) (lf 84665818103828) (lf 745539) (lf 745539)) (node (lf 141303419117745) (lf 7231844329804901122060) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 8043618172539944263818) (lf 1138774) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 417831) (lf 6346436651858344083484) (lf 417831) (lf 417831)) (node (lf 16711852185) (lf 806241101328810020) (lf 16711852185) (lf 16711852185)) (node (lf 16980599019) (lf 8781370833098833657870) (lf 16980599019) (lf 16980599019))) (node (node (lf 1318945) (lf 837765197531136046) (lf 1318945) (lf 1318945)) (node (lf 68723570860061) (lf 8486285994806401679404) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101305041) (lf 5903588682303826657288) (lf 15101305041) (lf 15101305041)) (node (lf 141304359002361) (lf 12616957972) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1543577607) (lf 3227941) (lf 96767761055776) (lf 1543577607)) (node (lf 26940786647049) (lf 98966515908636) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197728433) (lf 990866690986631176) (lf 141300197728433) (lf 141300197728433)) (node (lf 13429788191944845590572) (lf 8781532959386884407304) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 46731190509587) (lf 3440993) (lf 130854501072956) (lf 46731190509587)) (node (lf 8781505959783715618958) (lf 136351522422836) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906480325) (lf 129749620252692) (lf 15906480325) (lf 15906480325)) (node (lf 2007219) (lf 130851279847436) (lf 2007219) (lf 2007219))) (node (node (lf 51129505521685) (lf 1134990678310223896) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564823) (lf 7084387479601361141788) (lf 1564823) (lf 1564823)) (node (lf 16846135515) (lf 13154803780) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672658419772) (lf 130851414065166) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 106113677910173) (lf 864793392365174842) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557187765) (lf 9150611975841031946284) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101206689) (lf 6493893499862860808200) (lf 15101206689) (lf 15101206689)) (node (lf 9482770506747171700960) (lf 1062957271447273492) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 9740205152082650513412) (lf 3359031) (lf 8781532972581023940640) (lf 9740205152082650513412)) (node (lf 828759099802173576) (lf 109961766567966) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 11953868501719538221060) (lf 806241099718197260) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9298240007368016167116) (lf 6493893502061884063756) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671546503) (lf 3424627) (lf 8781496952580097933360) (lf 10671546503)) (node (lf 132504104607917) (lf 139650862661696) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353737) (lf 882803943590625306) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389566549) (lf 9445669791436188024844) (lf 8389566549) (lf 8389566549))) (node (node (lf 121508719763613) (lf 1134992877333479452) (lf 121508719763613) (lf 121508719763613)) (node (lf 8120639513) (lf 6641611585233067819048) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861204) (lf 990888681219186736) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104664395965) (lf 8781641049076476379150) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11208532131) (lf 1144019867797536832) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971869) (lf 9150539925943575281722) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307497681061) (lf 1062924286098046984) (lf 130307497681061) (lf 130307497681061)) (node (lf 3358983) (lf 7674566195271317061658) (lf 3358983) (lf 3358983))))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 8117360110635189665818) (lf 1204357)) (node (lf 95119098552453) (lf 1035951068926492768) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114341567) (lf 1135043461646352504) (lf 17114341567) (lf 17114341567)) (node (lf 8121016393) (lf 8707583853505326350344) (lf 8121016393) (lf 8121016393))) (node (node (lf 1171595) (lf 3227973) (lf 8707655926492527198244) (lf 1171595)) (node (lf 103915460010125) (lf 105564659515436) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646789) (lf 1112485874513608718) (lf 1646789) (lf 1646789)) (node (lf 1080995317913796782) (lf 84671790792716) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 85232590957988797898440714) (lf 3309953) (lf 8781641085360360095824) (lf 85232590957988797898440714)) (node (lf 93091568025198314593337364) (lf 138553498501216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443482325) (lf 936847139521822752) (lf 16443482325) (lf 16443482325)) (node (lf 2089207) (lf 7231817309306648477710) (lf 2089207) (lf 2089207))) (node (node (lf 88521357582479) (lf 131952670761000) (lf 88521357582479) (lf 88521357582479)) (node (lf 1126003273486450842) (lf 9150593959243499175976) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139653010899102) (lf 1062963873282097232) (lf 139653010899102) (lf 139653010899102)) (node (lf 2105473) (lf 1062937480237678612) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 8781641055673546145818) (lf 4630618117)) (node (lf 3154436131) (lf 85772107743256) (lf 3154436131) (lf 3154436131)) (node (lf 96716463925156082222497824) (lf 806232303356608520) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16846266603) (lf 140746616209416) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593105863866925062) (lf 3359063) (lf 9445804912619148918820) (lf 9961593105863866925062)) (node (lf 11142328850567594819598) (lf 126455514972206) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1794253) (lf 417812) (lf 1794253) (lf 1794253)) (node (lf 9445818464107209818288) (lf 8781370831999322030092) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 18143888236565) (lf 16644137080) (lf 18143888236565) (lf 18143888236565)) (node (lf 974887) (lf 8264898035527627112476) (lf 974887) (lf 974887)) (node (lf 16711753881) (lf 882803944261713956) (lf 16711753881) (lf 16711753881)) (node (lf 17114816731) (lf 6936714440123032567822) (lf 17114816731) (lf 17114816731))) (node (node (lf 35736342749209) (lf 1135002772938129454) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738221912093) (lf 8412526040109193527340) (lf 35738221912093) (lf 35738221912093)) (node (lf 2105569) (lf 6936606350433440595976) (lf 2105569) (lf 2105569)) (node (lf 141304358904033) (lf 15838576660) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 10134560903) (lf 3375405) (lf 120957017227296) (lf 10134560903)) (node (lf 3825541129) (lf 116558702215196) (lf 3825541129) (lf 3825541129)) (node (lf 141300197695649) (lf 1112518859460280328) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307900350637) (lf 8781587002582412951560) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 83417800140907063963435012) (lf 3178861) (lf 129755526299716) (lf 83417800140907063963435012)) (node (lf 35737416622125) (lf 123157785346106) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906480269) (lf 130849870561300) (lf 15906480269) (lf 15906480269)) (node (lf 2056419) (lf 8117360102938608271372) (lf 2056419) (lf 2056419))) (node (node (lf 33537050976269) (lf 774704907143184412) (lf 33537050976269) (lf 33537050976269)) (node (lf 2023575) (lf 9150485866255372320796) (lf 2023575) (lf 2023575)) (node (lf 1794203) (lf 14764703795) (lf 1794203) (lf 1794203)) (node (lf 141304224768237) (lf 8707655914397899292686) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 123708011454623) (lf 131953878720570) (lf 123708011454623) (lf 123708011454623)) (node (lf 103916399665309) (lf 9150485876150976970798) (lf 103916399665309) (lf 103916399665309)) (node (lf 15772459235) (lf 8707502788712033533960) (lf 15772459235) (lf 15772459235)) (node (lf 9482770504547611443392) (lf 1062963868517138452) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 92919001325703) (lf 3522871) (lf 8781587015776552484896) (lf 92919001325703)) (node (lf 26941055082509) (lf 94569274638376) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026937276964864197) (lf 882782500765073420) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9298226494919463764140) (lf 8707502790911056789516) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10330428900450345598996) (lf 3408249) (lf 8117504237917893689392) (lf 10330428900450345598996)) (node (lf 1080961229026328744) (lf 125357748158536) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 131956429430988) (lf 1112503467505221658) (lf 131956429430988) (lf 131956429430988)) (node (lf 16980582645) (lf 9445795892225754628108) (lf 16980582645) (lf 16980582645))) (node (node (lf 990895282853224602) (lf 837756401438113822) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16711622837) (lf 8412499016312405999656) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441811996) (lf 1071953475719815216) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445872513900345000124) (lf 738675003700232212) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 29140078370853) (lf 1135017066589290568) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401697948) (lf 1144046259633373248) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497435301) (lf 6051225685288554807304) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178761) (lf 6493992588950267789338) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 548869) (lf 3326217) (lf 8781388854094412939290) (lf 548869)) (node (lf 88255274414894044227608610) (lf 1035944471856726100) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592303) (lf 9150620998433449492552) (lf 4362592303) (lf 4362592303)) (node (lf 1099004218327990436) (lf 7674539163777948139528) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 110512261243017) (lf 3277117) (lf 9445804910420125663264) (lf 110512261243017)) (node (lf 33538124849165) (lf 109962437656616) (lf 33538124849165) (lf 33538124849165)) (node (lf 15503794311) (lf 1071955127001006092) (lf 15503794311) (lf 15503794311)) (node (lf 13503584176538449985582) (lf 738667307118788620) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10805780631) (lf 3219847) (lf 8707854098070271393852) (lf 10805780631)) (node (lf 434227) (lf 125358553464916) (lf 434227) (lf 434227)) (node (lf 119860996235410) (lf 1153006175592538138) (lf 119860996235410) (lf 119860996235410)) (node (lf 16980549845) (lf 792711602964168718) (lf 16980549845) (lf 16980549845))) (node (node (lf 18144022454287) (lf 1144001176099864606) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622825) (lf 8265006128515753967656) (lf 16711622825) (lf 16711622825)) (node (lf 8265136760400524181660) (lf 1071960072789655603) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 115457138711704186634747966) (lf 936833390257324052) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1204363) (lf 3277077) (lf 8781496940485470027802) (lf 1204363)) (node (lf 99517413499013) (lf 1035953267949748324) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 2023475) (lf 17114325167) (lf 17114325167)) (node (lf 6778593321) (lf 7674584199774221926408) (lf 6778593321) (lf 6778593321))) (node (node (lf 1206988891270258698) (lf 3195211) (lf 8781496945983028166692) (lf 1206988891270258698)) (node (lf 1062952877965025444) (lf 125355869110316) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027399365) (lf 882783600276701198) (lf 14027399365) (lf 14027399365)) (node (lf 132507192107185) (lf 8117261023746805940236) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 102814874558611) (lf 11543863340) (lf 8781713149551467921500) (lf 102814874558611)) (node (lf 9002857885867424759972) (lf 16108011622) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1540295949585891350) (lf 1062937480976498720) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 17249018041) (lf 87970459942926) (lf 17249018041) (lf 17249018041))) (node (node (lf 87421577519247) (lf 864785695783780396) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738222026781) (lf 9150611973642008690728) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555735073) (lf 1071977669606621276) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023808577) (lf 882795691481792532) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11074084997) (lf 3178785) (lf 6936714450018637217824) (lf 11074084997)) (node (lf 15503532199) (lf 109961363914776) (lf 15503532199) (lf 15503532199)) (node (lf 106115691323553) (lf 16577003528) (lf 106115691323553) (lf 106115691323553)) (node (lf 68726792478821) (lf 7231970428395444469768) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 95668115988618) (lf 3195229) (lf 129754184122416) (lf 95668115988618)) (node (lf 131403519221903) (lf 102266661453876) (lf 131403519221903) (lf 131403519221903)) (node (lf 1925259) (lf 103358119960596) (lf 1925259) (lf 1925259)) (node (lf 1007699) (lf 8117306059743079727116) (lf 1007699) (lf 1007699))) (node (node (lf 33537051025429) (lf 810731505138958360) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515687) (lf 6862963500321660567580) (lf 1515687) (lf 1515687)) (node (lf 1117015867118911640) (lf 1071955128611618852) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2072701) (lf 9445471634152094990350) (lf 2072701) (lf 2072701))) (node (node (lf 53330676293661) (lf 98965375336500) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570810909) (lf 9150449846254446313516) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101305041) (lf 8781280757807751200776) (lf 15101305041) (lf 15101305041)) (node (lf 141304224686305) (lf 1062946276330831892) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1171591) (lf 3178801) (lf 8117360113933724549152) (lf 1171591)) (node (lf 97318121808009) (lf 136349911810076) (lf 97318121808009) (lf 97318121808009)) (node (lf 9445602264933595480224) (lf 639588120886624268) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 139104396091597) (lf 8781713103371979554824) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1237015) (lf 3342701) (lf 130855843250256) (lf 1237015)) (node (lf 1369129474381430824) (lf 109964048269376) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1712209) (lf 806234503587856410) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 8781496932788888633356) (lf 1728691) (lf 1728691))) (node (node (lf 103914654638235) (lf 900805696709787676) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825639449) (lf 9150611967044938924060) (lf 3825639449) (lf 3825639449)) (node (lf 68725718605909) (lf 17180917811) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719085) (lf 7674728318260832927758) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 864779649745649816) (lf 105562445103168) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557138605) (lf 7084387492795500675124) (lf 106115557138605) (lf 106115557138605)) (node (lf 6778806341) (lf 738665108095533064) (lf 6778806341) (lf 6778806341)) (node (lf 3252619) (lf 1153042459476590612) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548871) (lf 3260685) (lf 107762474844186) (lf 548871)) (node (lf 88255274414894044227608580) (lf 123154631229526) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228341791) (lf 1080989269927690336) (lf 4228341791) (lf 4228341791)) (node (lf 16040911075) (lf 6051252706886319079432) (lf 16040911075) (lf 16040911075))) (node (node (lf 7379454317793297612932) (lf 3375425) (lf 114360215797796) (lf 7379454317793297612932)) (node (lf 11068532865974057410596) (lf 126455112319016) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1884294) (lf 98415820308494) (lf 1884294) (lf 1884294)) (node (lf 140203907735783) (lf 882782497342128140) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12416458905) (lf 3441021) (lf 8781587035567761784900) (lf 12416458905)) (node (lf 1482931) (lf 15301640278) (lf 1482931) (lf 1482931)) (node (lf 64327672045589) (lf 12013797408) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443416757) (lf 1062927584632930318) (lf 16443416757) (lf 16443416757))) (node (node (lf 10551816850933027127318) (lf 837761898996252712) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 11585104750433446281242) (lf 9371810772940340330536) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 9298167940976408625308) (lf 1062957276212330564) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17249067247) (lf 738678302235164692) (lf 17249067247) (lf 17249067247)))) (node (node (node (lf 1089541) (lf 3408153) (lf 8781532969282489057306) (lf 1089541)) (node (lf 8412526040113757855906) (lf 1135033559263707238) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862583841) (lf 806222407751811080) (lf 70922862583841) (lf 70922862583841)) (node (lf 1621361843396739112) (lf 96766150443016) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 918820095354028164) (lf 3211601) (lf 8117504231320823922724) (lf 918820095354028164)) (node (lf 1433647) (lf 139649520484396) (lf 1433647) (lf 1433647)) (node (lf 745551) (lf 1071955127135223822) (lf 745551) (lf 745551)) (node (lf 141303419347153) (lf 87970325725196) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 120409073901723) (lf 12886040640) (lf 120409073901723) (lf 120409073901723)) (node (lf 466995) (lf 138555109113976) (lf 466995) (lf 466995)) (node (lf 15101239449) (lf 11006271524) (lf 15101239449) (lf 15101239449)) (node (lf 8389615675) (lf 7674566188674247294990) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671546511) (lf 131952939196460) (lf 10671546511) (lf 10671546511)) (node (lf 68723570860085) (lf 9298275998224501112872) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585337444088905760) (lf 5239505895649074839560) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 70926889394241) (lf 1071946878649925652) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13221798021) (lf 3326241) (lf 8707601881097975398432) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 92369446043676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557171361) (lf 882803942382665736) (lf 106115557171361) (lf 106115557171361)) (node (lf 1639378441399517284) (lf 7674728314962298044424) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14161207443) (lf 3318163) (lf 114361826410556) (lf 14161207443)) (node (lf 1071961176731410598) (lf 123157382692916) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15906513101) (lf 135803645329428) (lf 15906513101) (lf 15906513101)) (node (lf 2056437) (lf 114358605185036) (lf 2056437) (lf 2056437))) (node (node (lf 51131384569883) (lf 1026904287253135384) (lf 51131384569883) (lf 51131384569883)) (node (lf 1466535) (lf 6862999529118679597084) (lf 1466535) (lf 1466535)) (node (lf 8255135771) (lf 16577331248) (lf 8255135771) (lf 8255135771)) (node (lf 70926889361469) (lf 114358739402766) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10625756967207516225564) (lf 131953476067380) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 95509714830349899919622172) (lf 1008900880974135340) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123709890896033) (lf 5903597689503081414664) (lf 123709890896033) (lf 123709890896033)) (node (lf 141303956250817) (lf 1062952873400696852) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 40134926082057) (lf 3391797) (lf 8781496943784004911136) (lf 40134926082057)) (node (lf 828759099802173604) (lf 94568603549726) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1613893) (lf 806234502648332300) (lf 1613893) (lf 1613893)) (node (lf 139104127590573) (lf 5903597691702104670220) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268893331) (lf 3309935) (lf 140752253354076) (lf 10268893331)) (node (lf 132504104607919) (lf 16107700288) (lf 132504104607919) (lf 132504104607919)) (node (lf 184723389923400) (lf 846761396367941658) (lf 184723389923400) (lf 184723389923400)) (node (lf 8121131093) (lf 9445615748240659480588) (lf 8121131093) (lf 8121131093))) (node (node (lf 121508719730843) (lf 1035913685531148316) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120705081) (lf 1080987066475216926) (lf 8120705081) (lf 8120705081)) (node (lf 53332555767837) (lf 936845484885434416) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224522429) (lf 9445615749340171108366) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1008911880453079192) (lf 131954281373760) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139101174472877) (lf 1008905279020646452) (lf 139101174472877) (lf 139101174472877)) (node (lf 6778560549) (lf 882780298318872584) (lf 6778560549) (lf 6778560549)) (node (lf 3449251) (lf 87971265249306) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211535) (lf 6936768489915630878746) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 138547794247766) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575611) (lf 1117024664285020260) (lf 12953575611) (lf 12953575611)) (node (lf 8121016421) (lf 7231844327605877866504) (lf 8121016421) (lf 8121016421))) (node (node (lf 122891) (lf 3547567) (lf 7231916400593078714404) (lf 122891)) (node (lf 103915728511117) (lf 95669054717996) (lf 103915728511117) (lf 103915728511117)) (node (lf 4899512329) (lf 9529876494) (lf 4899512329) (lf 4899512329)) (node (lf 131407411994799) (lf 1071933684510261260) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 32437673631771) (lf 3408255) (lf 9445723865418042146884) (lf 32437673631771)) (node (lf 1482805) (lf 125359358771296) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 792721503333777440) (lf 14295916741) (lf 14295916741)) (node (lf 974951) (lf 84671925010446) (lf 974951) (lf 974951))) (node (node (lf 88521357615247) (lf 1008898684836642856) (lf 88521357615247) (lf 88521357615247)) (node (lf 855787295844221082) (lf 9150485872852442087464) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 17114554527) (lf 990906273405468723) (lf 17114554527) (lf 17114554527)) (node (lf 140204578824383) (lf 882793492458504212) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4630585349) (lf 3244315) (lf 8781587012478017601562) (lf 4630585349)) (node (lf 8412526040113757855876) (lf 1135043454868357240) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35737953509409) (lf 135798812999688) (lf 35737953509409) (lf 35737953509409)) (node (lf 8255299691) (lf 120955406614536) (lf 8255299691) (lf 8255299691))) (node (node (lf 1171471) (lf 3342673) (lf 8781641061171104284708) (lf 1171471)) (node (lf 61027123585039) (lf 109962840309806) (lf 61027123585039) (lf 61027123585039)) (node (lf 876611) (lf 98416625664020) (lf 876611) (lf 876611)) (node (lf 1153054011731837136) (lf 7674566187574735667212) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 8043618171440365453450) (lf 15033524320) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 417815) (lf 6862945485923151052828) (lf 417815) (lf 417815)) (node (lf 16711950537) (lf 1112485875990003748) (lf 16711950537) (lf 16711950537)) (node (lf 16980599003) (lf 9445453619753585475598) (lf 16980599003) (lf 16980599003))) (node (node (lf 18144022470681) (lf 95666840453166) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738221977645) (lf 9150368781461153497132) (lf 35738221977645) (lf 35738221977645)) (node (lf 17248821469) (lf 6051162634893771505672) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002353) (lf 13153894420) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 103364830920736) (lf 2617319431)) (node (lf 3288670245) (lf 102265050841116) (lf 3288670245) (lf 3288670245)) (node (lf 141300197728417) (lf 990890333439754248) (lf 141300197728417) (lf 141300197728417)) (node (lf 1639378441399468076) (lf 9445615746041636225032) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 29139004497941) (lf 3490145) (lf 140750105870396) (lf 29139004497941)) (node (lf 1071961176664227982) (lf 138550545711156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13758931085) (lf 129754385448980) (lf 13758931085) (lf 13758931085)) (node (lf 2056439) (lf 140746884644876) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477261) (lf 1143997877564981272) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023615) (lf 9297996768450533867548) (lf 2023615) (lf 2023615)) (node (lf 14832853147) (lf 13959299123) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792889672658288700) (lf 140747018862606) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 123705863954589) (lf 102263910219834) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557187757) (lf 9372062976718496792620) (lf 106115557187757) (lf 106115557187757)) (node (lf 17248821409) (lf 6936615357632695353352) (lf 17248821409) (lf 17248821409)) (node (lf 9482770506747171700928) (lf 1071964470836232212) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 79791760605869319544422404) (lf 3408183) (lf 9445615759235775758368) (lf 79791760605869319544422404)) (node (lf 828759099802157192) (lf 123155906297886) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 11953940559313576148996) (lf 846775145632071692) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9298240007368016167084) (lf 6936615359831718608908) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 711652314142883974) (lf 3506547) (lf 7674728336952530599984) (lf 711652314142883974)) (node (lf 132504104607913) (lf 116561655005256) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080987069898653896) (lf 936833390257528858) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8389566517) (lf 8707854071681992327180) (lf 8389566517) (lf 8389566517))) (node (node (lf 121508719730829) (lf 1144000076588236828) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953526453) (lf 6862972514117985091624) (lf 12953526453) (lf 12953526453)) (node (lf 12839366271999406669852) (lf 990890336124108848) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139104127525053) (lf 8781713106670514438158) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15235063971) (lf 109960491614280) (lf 15235063971) (lf 15235063971)) (node (lf 139100905906333) (lf 9150611986836148224064) (lf 139100905906333) (lf 139100905906333)) (node (lf 125909316706469) (lf 1071931485487005704) (lf 125909316706469) (lf 125909316706469)) (node (lf 3383707) (lf 8117288053041151606810) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 8707655920994969059354) (lf 1335429)) (node (lf 125905692598437) (lf 131956428857440) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325103) (lf 1144050660901109880) (lf 12819325103) (lf 12819325103)) (node (lf 8121016361) (lf 8781370829800298774536) (lf 8121016361) (lf 8121016361))) (node (node (lf 1269899) (lf 3260741) (lf 8781442902787499622436) (lf 1269899)) (node (lf 130304812884133) (lf 109962706092076) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490495625) (lf 846775145766289422) (lf 13490495625) (lf 13490495625)) (node (lf 1144046262788374702) (lf 6493947545257412608012) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 85232590957989897410068490) (lf 10201686040) (lf 9445723872015111913552) (lf 85232590957989897410068490)) (node (lf 93091568007182266614972436) (lf 139653010145376) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16443416773) (lf 990879885126164512) (lf 16443416773) (lf 16443416773)) (node (lf 2023655) (lf 7674539167076483022862) (lf 2023655) (lf 2023655))) (node (node (lf 10805829783) (lf 1134999474403246120) (lf 10805829783) (lf 10805829783)) (node (lf 1126004372998078618) (lf 9298167911833444024360) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17047486622) (lf 1112518864292118608) (lf 17047486622) (lf 17047486622)) (node (lf 70927023841401) (lf 1071944679626637332) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 9445723842328297963546) (lf 2483200005)) (node (lf 6912598055) (lf 92369177608216) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268288241696) (lf 1112477078017802248) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943843) (lf 7231916385199915925512) (lf 16040943843) (lf 16040943843))) (node (node (lf 9961593105864873598986) (lf 3424599) (lf 103365904662576) (lf 9961593105864873598986)) (node (lf 97318524477583) (lf 16107552814) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925325) (lf 1466388) (lf 1925325) (lf 1925325)) (node (lf 1153054011731607728) (lf 9445453618654073847820) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 18143888236557) (lf 16912572540) (lf 18143888236557) (lf 18143888236557)) (node (lf 974871) (lf 8412471988117571960860) (lf 974871) (lf 974871)) (node (lf 136354475966664) (lf 936838887815667748) (lf 136354475966664) (lf 136354475966664)) (node (lf 17114816699) (lf 7231862345302922264590) (lf 17114816699) (lf 17114816699))) (node (node (lf 53328528793625) (lf 837768496066019380) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723839311917) (lf 9297969755648862617644) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843361) (lf 7231754255613330292744) (lf 1843361) (lf 1843361)) (node (lf 141304358904001) (lf 15972810772) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 11208302727) (lf 3440941) (lf 129753110380576) (lf 11208302727)) (node (lf 97318121824421) (lf 10469687324) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197630113) (lf 1071955126732570632) (lf 141300197630113) (lf 141300197630113)) (node (lf 139104127639725) (lf 9445669789237164769288) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 83418980732527781374738436) (lf 3195245) (lf 130855037943876) (lf 83418980732527781374738436)) (node (lf 35737416622121) (lf 125356808634426) (lf 35737416622121) (lf 35737416622121)) (node (lf 8707854109071898083468) (lf 140746078707732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056403) (lf 8707655913298387664908) (lf 2056403) (lf 2056403))) (node (node (lf 51129237020685) (lf 783712106397941788) (lf 51129237020685) (lf 51129237020685)) (node (lf 9076653869361316282518) (lf 8412670146501176623132) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14698569883) (lf 14765416540) (lf 14698569883) (lf 14698569883)) (node (lf 141304224768189) (lf 8781442890692871716878) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 106113677893785) (lf 1135009370007896122) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100906021045) (lf 8486529190285791756334) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772475619) (lf 8781289765007005958152) (lf 15772475619) (lf 15772475619)) (node (lf 9482761497348356702400) (lf 1071971067906097172) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 110511187370119) (lf 3359035) (lf 9445669802431304302624) (lf 110511187370119)) (node (lf 59926672416805) (lf 95668786282536) (lf 59926672416805) (lf 59926672416805)) (node (lf 954875284611965060) (lf 936847138179645452) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9298240007367613317292) (lf 8781289767206029213708) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10330428896601853558792) (lf 3424633) (lf 8707800048277673082928) (lf 10330428896601853558792)) (node (lf 1080969475564880044) (lf 16107765832) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 131956429430984) (lf 990876586591281178) (lf 131956429430984) (lf 131956429430984)) (node (lf 16712114405) (lf 693632409685622798) (lf 16712114405) (lf 16712114405))) (node (node (lf 8117414157133615939724) (lf 864777999202385950) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953526441) (lf 8486285992607378423848) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218709) (lf 1112519961656279088) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513899808129212) (lf 10334978068) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 55528357437477) (lf 1144024265844047944) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401632412) (lf 8412724213885960978504) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134705543946405) (lf 84671522357256) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211529) (lf 6936714446720102334490) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p35798 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27f638d8627142214f44fe87a1238227fa508c20106ca278c508841d0f36254c30d89e58d1e25424f1c3070e3203ac06d831f232621b23a4c4c1098a161400d848506ca0c1c38c8a031436288c28082010c4e27e429e894d01b60c7c7d58fa710da1d242f388f2885f0d94183871913c627945018a1b144608041dd831b10de1fb4417862713f214f48ce80eb01b603f407f842f087927964f183650f5e4734515820113ca467429e862713f9279618380eb01b6072418f8a0101f9278e26084c50b0a006c24289e513d227ac4f982010ada42ac23889e30a7a467406d8faa938f24941b2808f0e321c6c262809f013a0d141a483830e4a0e244a585370a62271c50a89e51292036c075859b0a4a06cc45e81b50fee20b407e4a15804e13142838349068a0d0c38c8a1501d6285c50186fb01b6468436e914313b21ce48cf8a230f4628928a1c6fb0e32450a8d0c09f073e27648a1c405087923ce3fb88f30d95285e1b287a9142e450c5048a0d0d1e279a8a1c1c901d61c648a151938fee22f429251438a02036c07e85271433464c4164a178042123a4fbc4c5098227da50ac027098a141c26384c1013e0274014919d129a471c50a49c78042271c2474a158f52254c4ab87330dd2178c2cd866103661de43bd89f782ea161a4e3c94b0a6214dc1c487250706249418b871b13ee12944e34a01912620ba4fbc0290036176c24e86070c0208b43378665146646844f749c7804e1314283801b062e0d0c0148233138e275c4f3860f0d1e1ba439991a11465279e1a383450f361b7430a49d7898a16624e3c9e5129227ac06d82011bcd252e010848a91272434437489186920d1404f809d238910f61b2830704b2094c8a1831e86c31fdc43a8340811f008404783398a6e122a047c71b011e1ca44498339066e0df41c4838306c20d1449289f70a6228044e389e71296283c37d80db13ae1ebc3d481c90746285c50a8a19063a1ccc437879b0fda1a4c448843c93ef1c6c047872907060d1449289e7141e27dc3d787a9142e285450c87330f361a3c3108a12a39b282c3d789e4a39327443d789c0811f1c0c04789c69423255c3d08954936f3eac2d28fa8811f1bfc37e86cf0e3624945088a17011e283c3d787a113ce285450c841d0c361e6c3478a12811f1bfc50882010e0228040148703003608cc010853b0a6e252c04789f701b601bc6f348938e3624941a2836107060e248e691c90a6214b44fb89e71296275c507806f080a0e8c3d787a90392285450b8a1902021ccc418879b0fde1a4c449843d887a26da8e4d1cd2392280221ec2df087947361be89c6a3930e0c37d91c901b60c1c1b08349068a027c04e89e713ae0e8c18e886f0fda20bc07e81b5037a06cc4c051cb8c0e1804332822ca3930e244a551c7929a46743d4895312ae1ccc347879a93af0d141a1809f13ae0e7c39f873914321e8c50b51c58b7e06ca8a0c0fd0682450441651c38dfa1ca28e0c41d236946f60ac8f7a930f027c4bb8987136646f44f051bf87e205fa8d5c933123e24842df91aaa37b045c1d8900ca3771b841af51b9804e00840cf80f6a36f1ccc37451b5898a027c04e80290042006c2cd917503b206ca8d9c70d065546c606b8fa4a35f06cc2cd51ad81ee0d7a8d5c0d9234546a67bd81591d05469e8d28e8502863a4a8d2c14d027e3e6a8d1c09f0136378c6f2813f1b6146863d78a1ea33f0c4438e873f0dd126ae4d581ff03fa272a4d5c9ab0402268a193c30f064d0cae187832aa33b25344aa87af1291466e87d874b21f1466604d9089218e0a2c7645197851a42fa8cac72f07170c241c54a378f5e28da8c9c91511790b4e399879a85a30b441a982d2a323463406f518f83ea093a8c6c89f104f23b441347838aae04ca192c30f06491dfe3c186cf0efd462e18887390739307e38287810dba180a5c5c311072d182e38387808c0b1c7c12485e10c2911ae30286d10c15119e235834508cd2e1e5c78b870f4a2e2a60ec34506a609ca5fccbf9183a1e8c60f51898e16180222dc38504e9112622d844906bd461e8b085e911b7228431687e98fd2236a8c2c09b0542137402580b0a307238444ec8f9113946061bf827522ff0d4c23145298e3214a2897c04d225d45f6431890110f145ee04d804d09ae02c251cca3914421ea44f8517986fe0e140f75177852602c2138c271068e09da8bac0f101de166c8b9c4c5005945c604e80c4a2df170c2cf49fb8496176c30a49939326187c4fd516d935a187c4c4516b807609f48b4c0a522cf0b8c8b2c80b120e21a28b1c067091544c604d9130a2c311b42f4803708ed1f9e052880d0fce227423b515f8bd219428aec80f22b723b4465515988da17c40218476a2af00d412c8074a2ab18e426451538d6613f28a8c8a110b3233c42c514f8ab21ba28a6c6a50c7219e28a5c2b3017945262ae84c890ab00ec42a80a5812a029205ec0970179451e02182570bde08228a2c31b22870d044369141922a21d289fc267011944f607d81cca277133c35284faa273202489bc90510290416082835ea26b2414419513391ca233c408513189a202c242ac209101a23e442a48d791b2235a292c5010a49089638f824706bd085610a8225005944be26b84809837306c30d8baca25b091c30a512b80d2123a5f2c2dd17c90846108821d0059) (ReplayFast.packedGroup 6 0x3f0420e8a27127d3b1604f809b1d89289e38e877f0e6619843cd868f0c3e18945134fc184f2027c04d8029003625dc51d83b10efe19841188a2d03fe3b168528fff029a3b127d2c09b013e06027c1c4c7098228d4519877f0e6619e476cc7050ef9260e231841b1306045c80649b9926e1e944a049a38f4a28d417a89b28387023c39081c30a8510f6074843c865b0c3c19643f38c4a24e20e1c08f0a2a146c28e81c307e605d48d387650eee268c0f589b113721ec44c889ef13ea1c74214879b0d1e47224dcc08f1362265c512871d0852287c3cd868f239526c63d287a713d1268e047802900360fac1f784530886113c11689a313521e944d789b30e3a1e6c347916c9347023c4d187a5238a265a4d1d199128a0b6c4d149ab8d260b424d1c09d0c3e18942358a27137228b4514868f05a125160148021128626344ce89a112b61c7406b879b23721a3c349824f197e0d7a1f9c02900360fcc13c894512fe08b451589a30f561e944d5899f131a26744d0858313621ccc4ad877b134a19841018998935709e4014801b045a28344d589b1211528ae04f842f862210ba4d8c09f0b06462c8e38961076226fa4d5c27903fa26ac4e791a913a5269604f809b1f4a3ffc0a28ec4934709e4014801b045a265c4a689d9139207f41d58fa5141a035c2c1896a928b027c8ce8583231607ac4d189e9128a1e9c50f8a250e3a1ccc214877b0d4e1e6a4d1c7a50f6227d44c889ef0e661dec330862513d5251604f809b132e27a44b589d905c20e947e09017028a3b621f9c937098a13043d587a512ba25fc1f9813b0b162514493894985ea24ea4a2c09f231600a400d89470e661dec4a48989128a26944d789a3045a035c1d6866113563e924a4c09b0052006c152866f0465251e04d8a35129226ca1f9c3f3128d25fe1878377065125768518a2a928f026c4a3858312e225744a4c6690555251e04d8029003626c451982a50556199411943f3a362160c4d882f51465070e26284c1013e026c1f981790b16462c4a381c31292428c233897f1f0647348d8c97105ea25727c1c94505ea254a4bfc9a305ea273a4a4c09f013605e44e4894d12d6276406b83ad12fe3a3409f8f828387027c8c5809b02f202741878329068a0d241bb81b3214625344b589d913d2260c0e183a71291428e3d287b113ea269c4f787330cd21dea4a3c09f0982131404d81790b16462c04e8029003609e44a3830f065a0ca4118834506920ddc0d990a30f4a1ec44fa89ef23531ccc330877aa147027c4a6896b13b227a44c183bd0386252608b8ff0928f09e404f84c1098a026c0bc858b231600a400d822d128e265c4e4894d12d607f48e391b0928f09e4014801b045a027c04d81790f4a1ec44a391a9214627044a48965239b071406b897ea3531ccc3b091a913a5428e233809f2316026c0bc877b1ef607f482185ab238e3e947ff90a3027a1acc4b851c787860eac4b14f7b939e274c353871d083a1e6a4bfc09f01363a147bd814b1f29251e04f809b02f2250c4ad898d038a0f0c06b8f9487e7469c2c187650eee0fcc4a1899712b61ec40e2899107d6471c4c643f3928e0fcc4bf89c9129a26a44b580d707de27a40e18f9092ff0dcc3d287b112fe0fbc4ae8945134607148e3c0d71f2125fe1d0809f013a27044d389f51292259418386f107c6035c0e289d5063a3dec43781170fda25fc41784290366039c07e43f387d60fcc4d387b11351251e263802904f2251c18783eb07be471c4f487a7143e289438e86e9239a0cac1a2879b0d1e11ac2f151cd8052006c11885db2397187c50e51c7861e09e4014801b0f4a1ec44fa894913aa259438e81c50dd2471c19582310bb6472630f89eca38f027c04e8345069206cc4bf81171fdd251e13c8029003608b44a391c58c4a11ac50d4947813646a44a38961038a410c82f828b1d5d46a60fe862508d625b44a781c501ae3e3a8d3c4c50982162c8ce91a107d228328d0c9970f56267a4e8c9c90f5627428cfc89311f946765158a230f5a27a2515c7ab0f6227ca506c61f0c4a28ac3d58a1b143e283450e4a2b946628ac5068a2ea32703c48a1c4290365285e1d68fb4942b106c0d94a0d8bb62832508c9c702be278e0a48e9a9397027c04d89e313952836014801b239528264838848940b1c1433086010dba1de24ffcf83029a3f324fec7090ef9272e04f809b1395278e8d391a89397469c7c449c7813e026c75c8f9b028a3fda418c5c70b091d264808830885f105c1cb433986ee1c3c1878338811f023c49e433987d60ca2047c021011e14c4245408f86ca023c38d8925098a027c04e8339139210bc37f8729068a0d241c189c123921ea44e789d30cc21ccc3bc877b13ee46ba217c3651392009c26285070e36131c01489cb085e1ca41a18345070627048e487a9139e274c39986e90f361a3c2f1442f8e361b3c37e91c913a21e844e789d3083a1e6c347861b13990ce6010833886cb1c6c381837d0e51023e010833900520c5c00d871b138e1ca437f82330e021bf437586cf124a023c217874906ca282c50287a11412283420e879b0d1e186c5034365924a023c38d89c70e521bac37f86fd0e0200a418b801b04661d2421786d50d9e0d9401089fd14561e845148a2d083a1e6c3478693236a093c4a7835f13c646e44d582f508d1)) (q (ReplayFast.packedGroup 6 0x462c014801b0f6225744f7896504f2471c33089eb046a08fe10189a481cf23ec45e408f867208fc04780e70e561ccc3f98997143e1c7430f8625143a251450d47f3811e1ec4073823f06721cac4f7873312ad1cae4d889bc81cf039c11f808f238226e221ec1611d4d0ce611f808f01ce467419c81d907ad0ce60738339011e08fc21e872b0fe64674519841d098a027c04e91ae8fe7041c0fe47f1893a11fa395c96b0f5625d20fec1fd139510f619c808f047e4674073809f0136077c0bd43d7898a166a19cc08f047e4674519841d01ce0e0426284c10b16161428d851d03be469c232431d88461caa16fc7f310e508fe0738539011e08fc492424f837224ba11fc629126107f604f809b1422027c04d8874838705247f940e7847e250404780e70f3e24fa073c91f03861fc4081823f011e1c4c073895f03fa077449586f1124a24844a0892301ae105421e41fd838616cc0e187f1020624844af81fd1292093a0fec7f112be039c0e181030a1214ac16f806f138625244b341038b02078c4a140e783861fc4047837503fa040c4be809f013a257c18e80ff01ce03a419c8a1512b10ce62d989ca863b070c3f8808f06ea07f4081897d013e027404d831d1122106c2d981b308ca039c1eb8101067221d60a8813d02aa3a9a19cc99912c10c761ba892101ae25ec07481b70201040e0da81e303ba040c08080e912be256406b897a83fb023c3f881c30042006c41787ed10de0ce428481fd03c602248d541fd8dde0dd44be895f0b66142412783071292036c4ad831d063e0e840fe91b108cd0ce63f881c310ea0ce44bc897d8b02250a4bcc021003625a44af89c501ae02248d1495f861e0fac1bb857f8e120ca219cc87505be023c3f881c30afe0ce44a1c09f013646fa19cc52b067218a44b343398a5615fc19c89490c52270a16fc7f10386027c04d89950afe0f5c19c817f05bd21d62df81c28fe308fc047892f0fdf1e9c4a043d792860fc41f582df92b625244c6423f811e070c11f83d6849f271443a8960847f24ec2df85b3047e1e642dd824f084e1afc35b866905f108fe12785950e661c74389872b0f361a3c349895f06ea260411f87f1060e0c244e689d5136a25f438482df037a1de43538d14847f027c04d8991131e262c4bc899b061210140de823f068221e43f78841031e045c49ac17b1241093e2ca8733124a1c744d5841d0e561e6c347895f13020dd43f88305060e093c1bb89cc8fe31c4c30f89bb13b6284c11d840d068221ec3f888c10a4a18a4503852b132523ee48a88fa87af070c49a85b307ad257e4a1861f12a124d604787f7927e1eb449743d787ae249c49d87f7135624a243bc469068e0b323fbc08f0fee247a43ac0d913951fde20e872b06ea1c4c492893f125a08ec18483b30e5e10341c588810fda21dc1a080eb1269093e38e802700421e6c127859523591cae04f83110e7e0e7a1ebc91f0e56070c047893b07ce0fb41eb83a1083a027c04d89ab05ea24942df846911221fdc4df897b12c206dc08b89cb138e057c74d47f786ea1c4c18386f11292257c4b1895904761034074834110ea1fdc436831d1333036c31489690a56259a4a4c0d713951cae20e872b06ee2524231498181d603a44c0472b9276026c17a82ab013600a400d82f50cca08cc15241c3926e1cac0e1808f0f561e944cc899d134e268c51389b307de251a4cec99f131226741f786690efd269e04787ab127e266439581c3013e026c014801b0e66269c4d783ef14561dfc3be818113ba19bc3848971046628a44e783ad04023b124d3c999083a1c74399879b0e56070c04787210d1e150c383877d07de45b24ccc08f0f621e9439581c30e4246744d389ef13ea19a439987790e0e150a395c08f0e5626c44cc89bd93ea1ec45124999811e1cac8ce81c30e4226644cb8a1f0c5218944fc8a1b0a8611ec50249a1920223fa4ccc08f233a1ccc3d889ef12af264438e861f0c4a27b44f589458d1e176c30a83530f351cae0e1808f133225145198a0d0f561cac1f489e512e91cae4d08a33135626f420e871d23420dcc4cc83a113a2255c18386f103fa25d418d861f07b221b451789df0fee1a3c206887f0f361cac1c54a0d811e25148d081c313321c8451d86290c4a27e450d85430e1611ec5064a3b94660fa44f2896a941f03ac5074a33944e28943cf8a22944f1eac3d28a3a93cb26848d0809f013624dc3d58955038a26ac4de89e508a641747f7814d1d5d26ae04e82ef1355279604f809b05b64314805814d1d91093e01480210d1e1a4c12749a1943e1eac5194957827646844cc82790052006c11689d10802255c4f284170e3a1cfc3cd4945811e070c4cc82790052006c1f883eb045a2514513895792ee255c3d2894d134227224abc95713a6268606b81fd134125de4b587a512ed289e38e841d0e661e6c51389e50c3e25c4347896e944f273c34789cd8c3e27324f2c1fd0c3e268406b89e512a5268604f809b1f563df40a68e86928b023c0e1899907e20fac4a1899712b626343d280d71342272c20e8733089e25124ccc279013e026c014801b145624dc3d587a51f06289c4cf898f13421dfc39986610efa060411889990e12256c4c683b104063b12513c279126e1eac3d28f8314563e944ef89e1083a289a7d2c279126e1eac3d28f831f4a) (q (ReplayFast.packedGroup 6 0x45c805431d863a25043cf852d12791ede490809f01363b7480e81451f891ca649f872907e6432c0e484c5098224dc48f87a10706250420e84630f6e162c490857121891ede0ba90c30b4a4312394c4c1105e13e424887b7127e0fcc86581c90052006c04e808f128e129c128837f04e209d48c0835b11fe24f4298872906ca27dc37f823504f20a7c8cd803d12a625b402980a5101a01d4400c8f9100125b67ad874b1eb9254e722874b1c85247e49e88ff8f5624da417c5d503911ede04d8ec887e7072422b8a2b098e130404d893f125a1edc47f81d51246247c1d783b31256249c15282ab045219d43e7893d105e0fca48fc92308ae1edc262809f202e20bc49e87bb0b3923fe49b893f098a13042c589210ae20ed4879482f8dda1c4c22b87b7126e28ac496879d0206027c04d81171242077c48f83750e4623fc48088d50302158c2d743f3927e027c04d9017075e0ecc4958927054a086c11483f312491ede515892d013e078c0ee892112460ed408b901687e314242c241c9a0aa040e0e4893f02061edc0da83f1105e119a081c1030f6e06d44b68953105f20bc3db87b913ad25b6417897092a7254c4914103820624840dd896d0b6624da081c7b70392040c0da89d7127e0fc43dc846682071edc0e48103127d1ede26287b7105e16624bcc90711bd08fe3ce823e905f072449f85bd047e432a3dbc93b039206d404f809d12f21edc3de89f3144607044179193130925e686581c9047e24fa3dfc7011179093e20e87bf08d1072612781b5098a24dc0e48979123e06fc49189530b321efc49d49798392093c26291b5083a16624b8c4c5098224842c5896c8393093c262892f03921662127c24f125e25c42628979036a25ec234841d0b4125ee4bc90cb06fe023a43bc09d083221da4bcc24f12f224ba4b6c09f013625b474f8159203925e63e9893a871b0c2408b838c92ef0c241c649718b7a06d41278953125d25be1a483450365254e04f809d12a5093e2de90cb0f46093c2ca8940849f093c491496d827e050c76e496b911e244e48a8912849f16cc21581b5013e026c1274965a33a27c24b1c35508d125860f1846692bb032c08d4959928a02924abc0a30006046a44dc907113525568c1847692a7106c23483490365254606580a3129f046c4a6d135101125260518475128b204c44688a2912b225444b8910839306d404f80290036008404e8945085206cc8ba89370392247a4a2c923038224da438c90110e121fe48a887e905f288c0e48954847f08fc2df882e91a71094166424f830a05ec1274891883a21be20d85a0905f08fc2d9809f013605ec0fe424f9242093c49147f3829a3e123f7c14d1bf51fb616e89288e6714ac24545ad925e1fbc49e41fd83fa248211fc23f127515fe086808a84ef1c6c8e1423f847e023c014801b0fe60dfc17b83ef07d615fc35c86bf0cc208d44a382768aff08fc3f983eb07e20fbc04782f706fe2244014801b0afe1ddc33086a5046a09bc13b8353048e11a408685ad125624e41018617135916b600d8029046a24ac4a289b70b5a25b430b896e8b5b035c4a88617129d15fe11f87f307d60fc41f783db011e0bdc1bf88910742131c26284c10052006c36084e70afe06d44a3827104ea07ec11a8243048e1c1435087330ef2158c2c389490a661fb44b189bf060e16b23f6c30912a624ac2d6c3690de20c6c43787ed105e234c2d6894d141e035c07e495392d625842d683690de20c6c44988d29293130427c4947898221d625684f88aff023c3f982f70d8208fc1f583f107de0dfc43a84c7098200a400d846906a6107420c826f04ea15fc3508235095a1c142ed860108fe146c0fe47f38fe622424a2ca1b0c2e28724a1c5150dd122460478875127915fe4bb897285af090c16b423f811e08fc18783790afd08fe047823f10eb1c6c1c391c28673109c34e423f811e08fc448837f067228c447d841d08c60bc443a4891943e28c43d889ee90eb1d1c04784c50982287c51887a50f6223ec7c189ef0b0e0dfc20e846503be150a395c353068a09d211fc23f011e1cac49e87f3926e1ec4497472b86fe107417b8462847f0ce4047802900361cac1bf82f708ce118c1a9823f03be151c8c0826f095a1b043308669046908fe39584c50982161c3f9823f0efd1cae3958a388673023c04f809b0052006c38383390b061df43bf817f0dae1ccc44888750e560dfc47d86610cd20bdc11a846306a609ba47dca1f0f4a28d2448c891011d21d62628a3903aa167219cc707011e0ce443a893d0e3a224243ac08f10ea28e445ec71b11230e1c3944875811e0dfc3f988738e361ca23f9c37f098a28c417b84630836167219cc7070672023c3f9877d0efe1ccc11f47f3811e1c1c19c837f013e462c43987330ec225dc3f9887513b20eb450f82f7130521d61bf809b0f4a28d417b84630556106c4c348738e0e0ce404f918b011e1dec439823f92ee08fc3f9c9c90f4a274a11fc09f231600a400d87f30f4a28d44f082f70cc219a41d68947046a08fc51647f3813e462c014801b13b20eb43f94873811e0dfc010871d0f0a10743cd84630d4e122c2998f7b12a627744b880d7142d0ce619c89c90f62270219cc72b0e661dec04f918b0052006c19c89d912d627a41d187f3943e19843348235143608fc4d44339813e) (ReplayFast.packedGroup 6 0x1ffa8cdc5ff090946662e589dc9fe715547f949dd89a627728c9c5b90b35462e15f835e91df233c477517d89a645d628d8484a2db0124269851b22d312ac23f516588b201723f3c03d051617c43f350f3812e1ffc40b8073017603e40c281e880bb017402f835e938f026c26d89c6a14b03e40f450a388ee41de8c18650a063026c26d8173008a02ba403c88d100d024e145908a8123024400c80929feb134c28d804f08fd0b2626685cd09f908de2de87dc845f08dc00f822e818b027403282c901893fce2a986e894533fcc0ab8a289fe73adc0a58ff490fb0d0444b887c93bf1f6c4ef87dc906b241c41a4a25944a053c0ad8ff4944b41e40a0903294130dfc23048c79412231a465ca2511953fc67f88eb31d42050c7724ff19fe204fc0ac90229fe341b40a68ff09f83096c03c4fa58ffe202e483880a9f07087c1384f7d8b7613da7bdc04f090123b646588ed113d3bbe3a886529d8b00c412d80a5175f4594174476980621da25cfcbaf173e1e945d84e9b821e0d7a743d16505c939161c08a17942e044a1cdc31108420e6a6fdcdfb02ae05040ad8ea69bf737ec0b1814f1d3537ee75c814b1fed238e25884af0ea2238a575c4d109f928ee57a8aeb0f4a2bc251cc5a90af120ce41980df120a208251bc43105c928d60f681e90702118a519c25b00e1238e4718652945f1c9c3ec4a2d804a08c2422c8d9108928a60a08ea4857b0d048be82bc944f05040a98f86944b23b44014a21807a17a43f34a1f93b222ba46fc8df120e22ba50ec5090b19208e3ff807b920e208a03cc07b000201e250dc2af131d285e1aa846092ab457c2f48954942b203c42681d09427038c412c8f9104928464198905113122fe48088be87330c441cc4a0f81f612cc0e58a0d9066241442349cd87120d7a435c8cf10d62732503c551063928162e4858a93f322dc427c88d109d27de26489f58c8218fc37449d78932275a063c09d018d27ce21881ce91cb00f447280a493e30124255848091cb204446788e522bd27be06580dc93db13342e784f8934f17144d349eb8f3216724f4c6d10dba1e0243ac4cd0b9e21d24f2c6a913c31e3c34f49df8dfa1e024aec7390731247e2ec891e896712cc257895c910f23b44434813911a204a4eec51b0b0d276e02d9170909b23b442648638e92218a4ecc907118d275e12d8074939302744e480190185238e471915b0af127562a8859c93a31dfc4e849d38e0e1dea4e8c5a51639273e24c84f2939b096c17449cb813a016c06149c989b602744e3c173015d271601880a4938713cc4e0c2e9137f261c45a49bb8962267a4dcc71d0b4126a625e898b8e3a16624c2c34f0dca18524c0c71d0e4e279a4a8c0370bde096446dc8db08ed1da605188091016241448388330ffe046c005807489d31da44c584e909c2138c2d184bd12a226e44d4495193561da64c58769130a138427184b3096212bc27389810b5625424abc17503e125462d1895712a2019c7a64957897a166c4ab81a320e6136c75a49579ed2136c73c49518b46028426f8951097a166c2cc848f030a067c0d1819b034a1c744d48f6b194a3c743ca860f0c260d7c08789bb0c021ba428a85070a8600740158365070e08cc7858f3f028a0a2c2f589570ca126ee28e87250a85254625e8f2d0916166c25281850356385c7f980311f2e05144a8498193161da427184b3095e168c25e91171ede136c777898120ee166c0c281ab2062260c7ec498b8ed213a427084e30b4a262c2d189ab137526f624e848a930312f44c049bb897a3de44dcc49d0b3212243478afe936f130406149b5806201d24c1c13f12e2032c4a7483991da20e23b4c769130526ce355869e930713842d184bd1306134c26d8eed13631e3c2cc498389c2138c2d184bd0b3616643c7898309ae39fc4d5c49d22c5260e27084e31305269e3c7859c8ed3261427084e3096612bc2d189a713551d7e3af87690dd126be16686a0935b095c8b549ab897a166c2cc81850f1e26a403381a30356122c252849d1caa41d48178031027e028c40489051066046c0658fd693533db42698f74934f028427084e30b46139c25e85630b4e137c24e85990912122c38e878f0f26093403380691e6a32bc1af810f134b1c9c2a249a384960b3a4abc8dd11ca241446788331022255a4cfc993014926762f285090905266e14882f893331d4414681630ca644cc0534997889611741af4995862a0c4c0164993a266194a4c8c25b150d263e018825b22d1263639387de930b261426c84d509c6168c25e898b222e3da42d5898120e5262e27185a3097a16942d38f6f130241da4c3c8cf10d5261626c84d509c2138c2d184bd0b3616643c78983a22a3db42d381a320e926060d1859a92fb22dc46684ed095e15da4a4c03d129125ee013801d09ba02d24b8c0950072054405141a1833a06841af496d8b4e13ca4b2c039015244cc3284953919e23924a3c4d7016925060278482926f130c2cd468d8d1a1322499c0490956120a496c38704e9248e187837b0651077618881dc923f1aa427e48ff80e6205640a89050ff922ae4b2919d146e2882417ceb1029a419a3dbc8ab09751ca644d88ae87e713b41cbc813111a22da18ec5cb0b1507762108396839307241f990cb127e1ca40f181dd1246172c490809f0f6e15cc499831d125a)))) (q (q (ReplayFast.packedGroup 6 0x122a95dc061094a122a8a5c4e522954ae626d816d015d4ade3a585a90af94ad62a892b109924ace2ef848ea563185424752af913e228c413880725574aac06f52ad8b16161c38387350dd14aae0058072a55315442d9848f0d2a1662953c7eb114611da952c73f08461e6a951c18512b94a8624b929f80a60104927919d24070104901529d853602c294dc06b0c2a122294cc5f30bf21ba294bc81712f2044294ac18709ca02fc949c685252323bc40e528f80a649823f8c03300a6493c3ff87fd106a44dc93045e1830e2572124c51b0fe107e612485e103f14a362d98584a517179442a41118c6a1942084c11102120d7a944c80b12e14a1e2a884d90b66161c28e851524dd4a168f9920ca317030c8c59170a50748ec0545281835e06c41af518b884a462a93fc04700b644fa93ec5510b0949ee3ff92799016279a93bc185019149d64069273913a44b2938c2190059495e12c8078a42317242c248a982a2484492746cb80c601941af454f89aa495a2a6c54d0a9e144c45486caa4df48e4264526d8a96061c8e9811aa4d7009411949f593ea4522934c1850175499e0e6881b909a206a932c0470115498e035835ea4c3061c25980baa4bf032c06f525d817644e4051525b8c72452604f9148a4b3108444b52578bfa47da92ac05300e5494e01e85e924a348ec051524f81f601ca926c4dd0542012c05a524b89ba0a6c0595249928a469a923c0a3248b209c407524384fa0292920c213005948fe2e8858aa47b00f413e85ef014a48ee4a28476a47318f491bc63b0dd148d6386832ca467066c09952318fd218c2917cff30dd218f42644b418c462d02916c5e508ed48ae26a84c8a4531424913c5cb0b0d48961288074a447125c90a521d89aa4872910d1b1102a01c290fc02b046148762fe8f7aa43727147d289b4a433003442a5217821e07c290ac03104b247ac8ce89b4a427157c37451d1828a4742908cfa5014547de31c829523ed483e0af850d120945f602785fd22f94836240847f099217cc2fc85030ab61ba2905c50d01bd48263b386e8a40f1dac33a52058bde11da8efc049021a477a901c50d08e9480614d917aa3ff013c2fe8484a3fb176c30a51fb8186018c1af51f98c7247de3538678a36313948d851f584b6125c03a919d08e947ce31e863b23e3145c28f86e88217152c08e4105821604128f7c8a323db204c05151eb8bde125c23b51e9894a02328f3c4d50bf219f43838484a3cb1c1c3be51cba396476a8f1c04b052602b28dcc0412371478628280d2a3bf127c030808aa3bb127489751db8196052408d439b8e860e6a8ecc35f01e603d401651d7830a22648ead1370175474e41c881b01754746065811aa2eb013426d9174a39f1c2c29151cd8e96195a325c6470af5192628680410c9619242bd88ed234d472e50891a6a3931c2c30151c78bca142424251c580c200b28e1c74b0ca547068ce8476a37f0434048408980ba02228dcc6512306469a8dac4d7009a02ba8d8c053229546be0fa802c9237221448d51ab82be00e405451a98ca612e42bc45f78bee17fc37449a78aba269a8d3c50d08f146963c787daa30f44d42a5811b00261fea8bbc54b01960472510c0471441459630687850d0528861338088941f111c8b249e78062028a4c1c2c722e125960cf835e92bb014c05d4951850a27124a7c2c7018d252602980bc923b029400080bc922b1cfc2118398921b002c05d426b8c6a0acc343426384c609ac1af490b80ce030a483c053101244dc05e48db88da236a482c0951291240604c898291f3125c4a848f7827a283a47ac09512c923c601c894e91d311b451048d9892e461a3f3c46d0fcd233e0a291a491831c744f348b9813645da23ac46d08e911e6236847888e711b4239447788da11da292c7190a491c8e38987228a4f1c6429347898e2a1e223c3c7150f0d0e3e184838e823f026408f41198132046208ec0990239046e04c811a817f025c05f431b860e0c6a18fc307063d02e604b80b88177025c05d40a3812a028a053c095014d02a604a80a8912f0c444ae4885912e221243cc90110f11fe648087f88fc724043f1488d920222e23f5c88d0fd5222e446888a90b7223442d483b911a20ea415c88d1055207e446881e8977241c25d4017920e005a429c90710a522ee46c88c09153236445d405991e20162453c90d12152206486888083e724540f947f5922a1fd2430c91510c120f648a883c914b233c48e4889919e22223f2c8f90fc91fee48287fa8fc324143f0487b920a23a2365c8f70d9521e647a86ca8977229c25d4851915212ea3fdc8a509750d0643d83408ff321e41a041f390a207ca02cc7fb00b11fd63fa80588fc71fe402c40178fc6005a3f5c7eb002d1f963f280168fc31f8400b50a388da125c2f480372145468e0b280af097a04ca8b0c0490901251e04d894685a71c741694783813e1e0a4fdc71f13f504d604f81348263027c0984137813e04da09cc09f027144b624b916081930274064439f86220e7a1cec31107391e6e38e879a8267027c09940b3813602ca05ac09b016902b604d80ac81a70c540694329861e0ca24c2c71f2259185638f861483f30c4c0fc40c3813a030a058c09b016102be04d80ae8db71b6c4c2408f8f3a023a8d0c5090b0d253e04a81450196253c054519d9136) (ReplayFast.packedGroup 6 0x124c9d793c4a8ab08c411781f706461ba2a29c4dd054602caa28c43105d1513e26888b8a89b16ec27c544b895a4af2a24c54b0286046aa23c037092a11d2a22c03d08e9485624b80532429510e26c84c30cb21632a20c5c7287f128427c543d8b6a13e2a1dc2850149468609d91a093770a144dd5439a25a17a4a1bc8a112a6193a8f6c6d10a4523362bc91ed119950d637186d1286a132c29154358dc61b442ed84810a4550ce2ae80d10a0d50c6267942f8b821abc27b542d8346242a9c4c90b22e24e24247542b929a028aa14c76d0ced509e2268265060545768ae80a6a84b154497cc4d925f1508e2708fbe972f0d9c5cb542186d21c8aa0fc0312639498e0349262a83b135c23f532982da4ca2a0dc35904e9506602988a8a82f15442cc5415892a014c2718809101a44dc40080bd017601d49ed80e9082608ec1b89140a8270134242531d80a6138c98e8072a823128429f45138a02144a1f9c3f301450af602b82bca81f04fc9af540da5fe01e2a05c38108c95026533940794c618945275405893a11f2a01c49509d950064608598a4d70064935519fa33e0c7a9ffc4e327f147ae02191eaa7fb00ac11953fb874a2b229fcc49309dd4fde27184eca7eb057405153f3850e02a29f8ca5b14ba11c453153ef95f62c142388b16a7db136c0b980b2a7d71bbc39153e9a7d23cfc2f48f42a7d317bc2f58f6aa7cf136c0bb80b4a7cb17dc9f1c04f09094f861de83c307622f9a5dccbb927be2d141d18b48a7bf2ee41d383ad17752f0614a934497732d1c5dc83b917814f36188830f27992f0e9ef8bc9177e0e8c5e153dfa7be2f041d78bbaa7bf0ea41dd8bb8a38300dc8e093daa7bb096c12c8d36a7b7125401b8072a7b300f405253d789c602f29eac4e311ff014c47f80bca7a7124c24c8c4ea7a332540298c40a79f05d43b78588a79b05d422b876f07f94f2e45684eea793202c45784eea78f095c18c820ea78b17a49e1c49308ed4f063519344a77f45441075251807a49429dec60f091d23e623688f8a7771c7c38e86a0a7731c3c19553b780a602e29a9c72d26a61d5c48bc8a7122d234648988d0a76b138c05f53b3a47a3c62895c60f22554ec627184eea75f1ca42774c0389de01049b14bad975a300a9d6c25b04ae38aa9d5c4c3097a1a8c33a42df85be24429d4c87f1211256601e895908e94e9e26193a58e3e1c7434d53a3806a4e860298074a73f052c053539d89324e6e0299346a3eb00dc8fa539988da0574482534b892a4d2a604c5e90bd634f25d6cc09175a189c60b4c098c52188c5d24c03972a300c3128c08a72f007400c80f6a72b1aa427b53938c6a13843fd539180a64754404538f89e6194424885e5090526ce3c789b2a71b06142cd515da2ba15da9c5c8af1136480a2c7c4e312b916262c484bd0b1d4e261259387884a0b3a9c2c4d1015d1fc609e87f0a52b0acc94a5383827e0a14053538189a213ea9bfc03d263d4df6045808d048604229bdc04525394de60bb829701654dde00e80ae9327264c05453758aba4dce0cd859aa6e345dc07183af0af5476e2a591daa6df23b42bd536d907623329b5c47511da15da9b4c19701854d9e1cb84f0a6cb00e40af80a2a6c71ca423a5361829a4d7e01e80a28c97192c23c528f81f604f406580df104244dc89a928e87c70064011855702da04dc3c180b50b1610841f18896a53b137494e467f86ca08b233bc677097e19fa9aec24b0c291cde2ae8134820303a40df81008e6b1cd439b84c8a6b700640128234a6b3136c0b98586a5e300ec2f592f0a6af13342e784fca6ab019c8b853538e5a1e1a9a8c7a3081610fa9a7c409087d4d36346879a980f132c8b04c0587ea248a600c70912452e5e06d80fc972730045cb8b930c2e2e42600cc050c4a187c6004c05980e186c602534ba25a428c44e9349896222c4277534789c613bc40f80bca68b18e433d5343899e13da9a0c55109914cfe353869ca67b12c4328533b89c213ba99cc15925ee4c02275c5a509d54be62e492f8a62f059498b53378b0e163c2a487470ff6237432948b9809622e299ac9370b324cce214879aa663068c0f7532f8aa2166a996c4c30cf14cae0b493298aae161a993c5b71361493e019924ea64b145428e9238a6474c841cb9300a64300c498fc15901454c7697f84eca63705cc9255319821e041c1af5317833607a298ad1d50ff94c4e0a6854b0aed48de33f86790e6a48da988c55d24654c3e4af822ea61b1f94406530b8346030a290c19b03d9146631e863b0a421464374530988be0c0a983d1d51159207e40f88b6a60b22b489b895ca607061c05d53018b4e13b242dc85b11cd4bfe40388b6a5fb1e3c2cf52fb88be07c2454c03111514be63b58584a5ef0e5c05152e79306019497352f592f21942979c03125e31944977d13301494bb61cb80a4a5d7152c25d494f8346253a974c1a30b394b9e4a782c70342116413282f8a5cb00e405252e3a26e219a4aac46d12a94b8640b92df913611d296ec6390d3d4b0638692c0a5b744dc95152d988ee22844518859100e4b5e10492d5801a01d2969c7470cf94b468a88208a59f201c03a52cda31606be0d780c2a597176c37452c98ab6156494c52c792a62142962c0430be211e2961c89b22594b061148326a57f0acc05f5259826e496409952bd80c2)) (q (ReplayFast.packedGroup 6 0x25c186830b1aea0a0405288090fc2014c95d8c54a9a353446a8952f09b2464c01e846d012e0c341858c4319d2014c24b809f0aae1f8498691551012226445681571ac6468499d8d0d0b9e355aa68c03d2a7209e414a94d11aa22164a8e8d2eaa8b155c26455439aae21d4686553d850e34baa9cd52f09b235448c983052a7254fca9e8d630c721a9c5e091f9274a1dc42fa8ff322aa027c674553daa7a5506a928d56aa7f0184251913eaa7b00f4457880b27ea32f2a9dc72908ed54e66a88d2f0bde545e01e82872a2e02928c9d19302963542a9bc5c322a5464ea9b830d06124d7c4049135023204740c285492a42464c6ae5537861a0c24a998d0d030e4d7c4a68118aa6b128ca815533827e052c68c553184f2179433e552faa423572a96c55702d2162a914c1690aae48a2509c03d061a0c1c509935eaa5710ec1725243a48609f4a8bc81110b2545aa94c49308ee549e394933aaa4b124c99d552380a6310aa8fc097061a0c2ca8f5521aa2a32f2a8fc7e51032452aa87c03d02be480c8c6950eaa170a04a85551d807a0c2c18385ef050e0832a8dc44f03e1042e0a69361129a0c34184810aa61b0c34185803d261a4d7a19cc3390d35532602394c8a44f15449135515807a0c3418393650a1a5452924c03d24924d92a8cc5a509e1545e185830700760832a8ac15f1427284c40651a1a88a46849af551388da24123f5c4e308da025c186830b00a6125401b84ef0fd622da425c8251095544626b88b8aa1f0c34183850d01c5251e0268946aa1b0c341838c0781f60372254c4a9180d542e184830702ae10c41e54a0b861a0c1c01c8a0aa7174e2c980543d899a50f2946c551251954262ab816f0b19541e0cd855d02ce04caa82c2a3016151062669440aa07133c35984faa27f011c89f55018d5a50824a2c945235553fea518397296d15fe02d857ea9fb054492944b3827a12ca8a9c4cf22a553ee02990f291e7171c27e475791e624243ab54f9892e53de14288e8a9eb125c12d92cf22594b4e2509162926f15442d984c9126e16642c292a903620b4a4bec5790c664b4a415c5a7092a00dc28680fb02aa25f4403882b2555497e09e925ea9e7126457f54f1893613eaa77c4a7225d53b624491650b3d53ae35684faa9d3179423e54e78aae05a48cc5285a50a11fa8ffc4d523fd45a60249168a9cb096424c803528fd09262698248a60b138c9829300a653228c4038fc08737136c994412f825e0e6a06bc0d700f14b469688476a9c7480c07e54e1809a146ca0e54df89c64c02967d2cf1145474e8e991daa843175427f540b80b6260a9bec05b13964df44ed491b83b2502a073c0eb2842039c294473188221cc41c5891b0f0d537626e80b4a35f01ac8d754db82be057472454d98e5e1d5aa6bc14502923bda7f8c09f013637ee6fd8ff0a9ab1c3c49154d393421c8aa68c8110149225607580fc887f1bdc397875527520e2a1b7c36f0dda0ea4397843f112a1d52a67c6f106355336145908ea98705d4a6154cb8de25082a64c26704612e2e04f8b8aa98f1e8c3968788a98b107c34f539189c6244e9c889e690db1cb4205886d12261e223fcc8a711f91a1e2728686847308e43fc47d98ebe1f62a61c76f0b154a2694488ae94631cc43c448fb91f628c293dc03100a649ec03a4bc18d4e2f02a60c3790e1a088c1954a039406046aa5fc41b08c90df61be8328864f0df43818326a48f02a41e88887910e203a511c6ad26ad280e25780ba92d325a4511857314052e2e20f8b8a92eb027c04d817903c225d40c04c018eee19ea505d24701b925d626284c106f605d41948c010e1e16124b4c9690ade15c4505496992d215b44ba4a178702077c50b51a3832e05948d180af004626daa5ec4a109fd4df6212937ca9771bfc45e54b98c462c6aa5bc159014d52d6023832104d208b2a59c04528d10dae171836b05c952c60bb88f6a95f00ec921547d89c6014c12d947ca95b1dd437454a98aa252a2a55c067005952a62da859ca94f46c415992e2a79744dc9e5481b828e061c21880fb1035527e12d82e6a5c74b8c17148f78096527a40dc8f70396206c4ae54a5893213baa51c5a709e15286025829d016121ae279886b1169527e14e80b4a27b055489e549d8856100a506ca0d23b50f3e21983cea9374bfc27954998b8613e2a4bc7c903e127260d189c8a92b0dec19246878d0e02f2a49c0610119287e50f8578a923079c29c81eca91f0b1c9aa548d80a603e40c29315a62a01caa45c053006213bc45788ad1162202c89b880113ce02ec039813b2913061407c81eaa90f0e2413b4a2d803228b2343c81d11de1a1aa42c4a310470184246407780ee208c06e548381f2168c0f75481893251fe271805309de4bfc03a547d893251ee27792ff136944c60229130a8f351342dd84bd0912166c2cc8985085251de36e879a879f1d3c1e75475902e51ce405936492af114c4ab547182e20a5c056546f87961ebc1e8546d819a0654099546b86f20c92a34c171015927ce0ad89f2a8cf099c18154658bf617d4374462f8e420d94317862b04a217941175463a6ce4d92a30c1d71215517e0d180c9091e167c157860d28bb1e1434444e989de13a4279532d897a4cb24c9c7510c6a264a275c4e124061ca4275545b82764942a2cc4e109e13dee2658f7aa8af) (q (ReplayFast.packedGroup 6 0x122a02cc5ab0876073c0c9805910851fd606086770e8e1fd49448cd12a2a330c663924786120c1c01e924681ff0c24183803d184e03fc68a8d19248f0a040b19246a51319dc3a380c106120c1c01e876b1a3e029440888891a963544a9c8d669a3f352c1408d5099a30c24183803d1b0a35d414080a5102222241e8815d19a1309e01e8d851aea347c50ec2812a16221c05247f5aa42287433b432faa2a332a07fd37f02b2169c07f880f092a4c8c8ad84af0af103fea8a810b066e0cbc19a833308da02549bf81590b4e203c986884d0fc61fd4420882d032603fc0e64a1d8eee3572060d193192e03049aa4327a6ce028a060cc2701821ac435986a7281600f417682c31ac6355c5998327145a4c2c193822f06ca28b4aa49289143a3432944c309112e4a2250ecd63143a5564061432786120c1c2378d512a7a2a6c54c8a7d07320c9c99f8aab0c4a2a9aa87c1a3018d309e9aa80c10d621acc35382ed057e0b0c177803d2a86309a944d54d1505309e9448d0d06120c1c61395172a1e5542a8bc30502ce065c98c81e6aa1f0e7c67487410e72042c33e84d91ab94a266b1830d061600f423680952a1e030c01180512511543e0c2942b035633a2a15c30d061200f409f942b0231540e190822ea5131f9498688b1027604fc0ac95230f0635724dbc5ab01eb4a2427940c181820bf417f837f060a031c8b8841b01ea0194613835e81830304a818305057e0b0c686950f06061164a8b8897136d545e1848ae0aa1f502ca8782c3057e0304a8b49b7936e0e62a8bc30708de545c1118ad2aa2f0c241838273267e0de41cc8ac6aa1f0304aab8676936f1b5c3a081a106be19ec03189b6a7c30fec0b3839ea67f1b3c36e8606a3f7019c2474985834247ea060d355060a4cfc4c2890b057e0304aaf4985aa060c1499f940b0cee547c3bb93e105fe0afc161956504ca242c060950f099e19e431d8985091d543ea87830501820674112848eaa1f346c249950eaa075504182933f2a2e1794aa4950309224944aadc1571aa1545eaa09517036a19dcaad91532aae0bf417f80c704ca106c3e58464aab719dcaa08305267e545c0da940b2ab61dacaab82fd05fe031c13294beaaaf0c24161889715c14cfe1638639267e260c34f82fd05fe031c07a842906fe0892aa0d5410bca555ca81849124a2054465e5557860a558cab0954188da025433b87772a82555c98680510185550633b83052ac64f8417f82bf0182550426786790c764ac2ab2c30704e60de456953e186120c1c9f055418cee0c14aa09563858e18e499f898305fa0bfc06380f506fe110411255618bca552601e9548aabf47f424755419ac600f43bb95572a8155761fd812308055506051880b115e5502aadcd572ab6358aa8bcd5102ae545c6975559830a0c34184803d1aae552c0518809226a0464aac955b89c2310c24a93231ab955660d58d04aaaf05640a88cd0aaab17bca94555385fa0bfc1bf8272aa97055c0ac8d84aa6b13643bb8175140d543e68f950f1971502ea9d95352a96502c6ab9525115e202c6a895051979554656f8ac715060d94aa6c62515c5502ea058d62aa97552c35986a72a5e1ddcaa68a1d89b200f450e95430cf9287626c84c314395536aa586a71ac5552ea97803d0eee19dc2f284d9268a54d4aa455438bca5522a9dd193192d545e01e80a3102222241848307050e545c1e885e50e8e19daa91d52519ed547e184830706064f861ed83eb158d4b4602192d090db1e844364993851a264a9e3c03f278d498609e9260a4db050c93651cb8082472a8c3c099230d039e37880e6923b138c48e436f8f5a0dba1f1c4db07c54f7e9f093dea38312548e052f185164bc2324c4b90c91266604a8998aa1b00cca864969827625a2a82c04127e950462dd9410a51f00cc947539f851a4e7a8cbc285232d024e1468092a67f0b1c99f520f88da483a0f9c30b03e5469e02091a6a99f1374a8254c7899653c248dc41b123528c61b494ce8817102ca634411882228c29e7c5d1279d4de626d9378aa3b156428349a78336269a8bbc14922ed41de83b8476a963136ca58541d809a5072a09c4d728254ee61bd93b8980b1c2460252a7899e13646cb5193807a11b404b830d06164aec8c98279014a310c40480530fc1464e95d9193007a11b4953952f09b21ddc62180532a3e358c31c93450cfa1a942f2951ca54f4aec8c99521007a025caa685e5254e54ec3bb954b0986548caa1553b88da025c186830b2a763152953c46d012e0c3418584cf09b2365c62a849300a64a9aaa6d5211aba464c3bb954d0ced451e1858d4b228e34baa8ec03d2a3a355aaa7c72927615536aa586391ac6130c8c9877709b21acc50ecd5709265494457880b11364d7ca22813b1439552e8c9877709b20a6401e867d0cf6179435986a72a93358ca948d56aa3f547c6a55543807a11b4186830b0fc24c3444c813b143a11e2a9dc053092e4a9aa8ec4e32a39490e1828ce518465192599c5e52a512cc601e924295eb2cc457a87ad1665547624994d1aa7613ba600c4d91801464e6a8803d08da025c186830b29a20a0405288090fc2548ca688d51007a0a0405288111112542ca8e84d9232633a404f855722aa358c40588af2a4a550aa68d4d11a95551e194822eaa7310cc1e6551da9a23544a90803d08da) (ReplayFast.packedGroup 6 0xc3402c8279014a20243f08051226a20444448859023254bc26c8309060e064408585cf01fe27b49ab80c3092219a435789590a1216242c2813b0a9204bc08e8add19de51bc683410b80b209e401e80a51022216408f810b032309e419a411f8322047c6864191aa5e04646a585cf22a5047e02c952f023209e401e80a510220c746a8888906120c1c0ab83cb1a9610d435982c91acd04661e783f100b209e401e80a510222224a9781191aa21dac3a38309060e0f441e6815d0866337a08cc05904f200f4052830d101244d440888892a5e13642b19193066e1b2419986c506120c1c322810b036a140c6a883d1079610cc3a98909107a047c67481910231047e0b4811e8a07042ca9784d9027635440ae814b023e32d21f8c0591a9600f4236809506160c3413c80a510121f8402889831aae016413c803d014a202c45795251ac50f3ea9795352a5e1ddc02c84d904f234341e78ce92856061448543cf807a11b404a830b061a029440487e100a25424284819312b10cd614f82d9228d042e686810b1aa10c7614c8d4a860b06ac061411f8aae0c72085c03d143901668c98059192d03fe0b481970f06030601180c280b303fc9858059061a0c2c01e846d012a01443f2880d0669016602c80ff099e03041868309061600f423680952a5e173c3bb817513da16242c584910a12140c26185490aae155423a89590cfa226489a87e100a2030c0c2811f19da09f492140ff80b2133c1828309060e00f407f810b10860f3c2f28b310fea028c408880d111222741f884790bf617d42848d510502542c1e583d1184a10cc3a38ff31a5617342c247f5aab61fd21e7c843021603fc02c8309060e00f494486af079e028c40888891aa20a04a8583cb086634aa1e7c0ff079e1fd668c815d19710f3e07f955a821703fc02c84cf01820c2401e8c272a2a210c08580a3102222243fa85e524a2124466382812a160f3ca178d2a8feb00f4051881111120c243fa8d190502491c1e787471a561abc33b47f5807a028c40888892a1635421f8cd392a163422085c1632a96346207fc059099e030401e810b0bca54bc3bb8d4b166203fc1f885fb0bea1fd40518809101a44d444e84790a12221c3bb84cf060a308c7f98830910f14241868309023a152441847f581fe33a409f8d0c87e300f46848ce5027e028c406889d0b6a15441f8847881ff1ddc267816f0aae03fa085c059099e00f42368095108654bc3bb86770cfa1abc2618d0d1ace10ec0858ce9027e50ac051930d030a204402889cb0192261c621832f855e527a085c16f01ff171c2c5405981820c1401e80590bca042c45388871ade30a48678b31050234fc05285fb0bea2044406832f111222749538d9708f203fc7f985090fea1634a308584910f229c443805894371c344914a138ac2484a453c10b2a6a54ba421c0c11a95042e02c80c1007a210c08588878bca0304249803d08ee228c40988a69087210c02c8d570bca00f44438493007a028c09d85e50eee136423b889d116213cc2d18a0b8aa2162a421c0591aae179401e8843110f203444e93c2908735749bf8d0c81ff332c914815d14250166060884301fe352c26c8309007a01646a88281014a204444487f50cfa18f41ce8a9a8feb0a0418483070e8e1dac1e883cd029610cc683405981fe155c02c816909b21fd404e85cb0b161f8e32c84c8866b030401e88a680b303fc42180c1007a0164085cd6f219e287468d40598ac603048c98337061a1b2419a86c506120c2c1838645007a11b404a810b00b2221c14080a5102220244058889226a1f84457950b19c654cc08e83cb07a212bc219875309de243c24a87e2910f0c34184803d08da0254677953301464c34404880b00a244d4457888680b303040858309060e00f408a855700b20a0405288111112542c65c815d14260f2c284843325f234aa02cd193066e0cd4199846d012a3464663897102a2284c406880f261a1424412884d2a1a016497c90d6914f347c052410b861a0c2401e846d012a35ac68a815701464c34404880b00a244d4457810b19da221e08e84af032613ba085c09508da4c3402884d9013a155ca05850925f224da07fc0ff10861fd4060803d1416221c08588a719de0a0492380a50e9e202c68388af0d46548c68248a7aa2a11b404a8197198e0a040b1930d00a203244e582af131e30ca443c1b523260cdc18686c906661b1418483070c8a00f46c28281014a20444048889226a221c67f814b02320f441e5843303221d4c453883e910f00f4236809506160c346c28281014a20243f08051032e272c0648a1b18a903fe42180c1184e03fc6b790cf1a364dfc443950a81ff03044218c2702161fd48c980ff1afa360440888892a2e33bca858ce2aa2f210c6c08811130e03043fa8d7d1a3e06ac06382af05ca35442188d0c9b0300f405280a326fe0f2468c4d7d9ad634543a7937f1b02202c35188af1afa1384a514843908654bc26c877702ea19f4261831c998711d465ec72909e5282e66195151ae9210e42184d90eee19f46ab86392a2e343465e8d6319d204fca158a0b12e213840df9366aa2f1ddc26c95090a1232f450981511a19502e6618d1502a2284a421c8431aad4cfe25e8cd1898619f2421cd5d2a2a11b404a8cb926fe0564405930d115e01444b681938922))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2446885aea2cf459ca1d518d89c24aba805d2792016431c9e1918d26521384864518da25a2274458918ca7874aec93c8e2ea75b440c9c3d20f1f8d402e2a6927920154ca62a6927926ae431a805c90b218e4154929813f0356402a93cc54d29ee49e2968c1750b1149e699492bb0a9a4b4493c880b115e4cec87852d1a4f238e412d803d014643c4968933aa4f338e412d918d115e4b4493c518d80ce13cc2d1918ca5a322bc458889b1002511403c80d91f7946360d1918d25a14db61bb835ea6534aec2a6890b030a025471c905f04b64ca425781ab202a04fc3b4532989de22bc4059328a6d3203444e8d56a6af00f4a2b53498b5613ca994d05f12e23ef2986c13f028a3e728e5c54b2395491e0259246a5db019c24692a7a6aa092c65c51a3a54e468a96ac5b90aa227aa968c1a301914b0e939936d23b54abe31a86848aff01142bf52a9a40623b493952a780324da250cca190a4d4a262818fb2a4e7152c28681490aed1536a16854ca4e311ac5905247853a51a2921c71d0b3d48be14187510cad484e0339212a45316942795213834616fc2cf848f0d3203228c6c48f0d32167a87ad4d506521c242c450bb8832118a49bc71b0a89153618392bb0a9a24da4f7c14101f60c644f7507fa4e6232249bc93721853e56219907e9a7f4b0c3ff4937a0b638d487289371f7134e601b91590be209fc12a88a325a2201c96a4d1b806e03ec901850d02aa4aba3dad203231a346a37cc7d308cd153695d83071a7e153469c8f951c5e42ec270906b0df2427c8ac88a3100e508c07d92568df31384717906b0df2484c88246f99c5e138483594b121ea1ed4284942301f6054c37c5213a58646a6457896ca17742ec8c98d389f2b42ec69c854d20aa019c04e8f95258622bc4b690c4a32700dca2b50bb8a9a38ba3a0c4c90e820e723dac4db0f6934e62a690c691b3184c247454da352417c69c854d217623648c9806724264896247860d11f1484e4b690b4a32722bc44d91eb212542ee69c90bb11b3019c12d88d90c1a123a49bc0fb265244b23dac55100ce02742d98937256a505c997858506b20d1c3da8113079542ee2a68d392326136c85d80672676027490950bba67603ec033809d04b642ec03c921f8ffe226c8f552139f2a3fa285dceef2175482e1419450a37b13846b5454d8a9a46a669c803700ce17a412d9077891e183446d46f9806e4abca23454d9a7241dc2a69193267625b4893454da962136c69c854d2676442c218809d00ce4ad435d834706a6123c12d8461048e2e222a6cd39006e22bc44d8477288e1be4458880108da096c2f3807900ea03ec004850909b6158c04e85510b6613241cd942319aa3364319854d1f1541de69c9077232625b487551939f7a22c440080fb1f8134e669c8e109b0b02646c24ff78aa2281269ccff7232634e471151939c56010c9d685ef11b618348fd454d8a9a12ea8c5c8af1136355a7fbce3923163fdc99d84ef12da12c473194b11c9a3efc141804112a9451e31a86529fef22bc7fb889b228d3fde7fb88af113611d428484db12f2464c14191a90ca61d1c3a68551242238f28d4c6351c75464ea588e30a31702748c5896d1c6e019c7ca518b915e226c83b91479c6e480c6f4507780ce02747ca506da8ae3fde0208de89f9b056c8d44f9b8f2a1d127cac4db1ddf4aa49a04e21805608d269fcd3f1da6365c01b8ed509c2515a6cbd2bb1b7134fe75792bb0d023b4c1838db91b2e13cc4b685a30b5634fa6cbd2c3115d36162a593929afb18d46be4d8192a6195a6bec0430be209fc83b4d6f861e0c4c1194d6b8082515a6b3c5e90cad08de3c782369abb13bc4dfc9bf05c5355e02192049aa318945944b278c3e2c9a6a5c30f06261b543728601046509a6134826106bd28de1418a369a7f3b4476b8ed50aa226c269cd159008617c413f889d269241da695c63520ed107e20f82ce9a3f00ac11642cb83620b2c0634d1b828600dc07d80cb241534661418eee818306ac06081389a13125c71a4d07855e4d52445c88b11cd341604c854b294633fe9c988ac99df16cc26d855102ee161a676c321045933a6066813899cb136c671c16d0aae163266fc97910d1332e2ab8134998f17c413f86509973242c9c39354996b106c2304c97830a031a62ac43b05d1310e61985870eea3fca614c497185130ce2c585890a3a3fca614c4931c69309e2d48435039d30960ab815d1f31308e04e805b008e2652598c2c3018e106c17f4a1d919e28740a8815f1fed287646791bd1f1128461159270914f4d6c38488a69397007490f4959861e0c4c11a494581f601e2453d35b145a0994194488980a2489451641af80c606ba443c54b029a15e2421c453080520c625e84c30cf51fd6032918a8fcb0b0c063419d80ce242c0ce918a8f071c7c8fd4753832e04d2364c4d90cee510c33e46c582a23f322e6c5cd02c6057c7ca45cda0da05747cd457d829605746f14503a40628448ed43f1928a480a1e8c03d079f4bb427743cd9c42169470d43cb8b2a150a19bc71f091d0cd614c8c0086671364917431d89b219d42618584860f12448b141a7845e4d6c1769170832303ec927800b01b9047e1329502823b15e42be84af08e213b208cc30f06221002085c315062204da07fc0c3034e462a02cd53b023e00f423680950616) (ReplayFast.packedGroup 6 0x2242488d092a0223844288105059217a43258fed020a15aa470cd0910a2041416494410ad644a2428cd09020a0224248803d0baa13fc3568bc511ca2f44623874b0bd2125c32b88e111ce254c44e881308f202a42b4814d28161754248809508da18d442884e509f2373425e9372988f2f440448491178a239424b8e3697a351046844bc5820a311c0448491020a34242ea84ff0c8a11bc235803d1ace04348df82f305ee07c409d80a91022254c2f48bc517a21ebc32b52ef8be219426b3c0890922041468485d509fe1ab44f684970ad6398a623c74b188e359a85ec74b228d397e24b8e5ea0130a4417d4d09a57634226c0d2ef0cad34266c08d090111360624980889ab736044084a2192a6451a082c08909220414a808105011209e41648a210922122c244947900d647f45164a218112125c14592bb1c4504160448493051612448478d2b1a11024e011848a811323a4164803d012a11b414694870112435c2f484771142226444e895311624ec48678fb52a2e43442e784cd1446435431a84e51f621fec3a385490b0a42f4284813b1209022680482c90126521c044803d0bd211dc4518807113244dc450895308a609e49db81052a7e17a471e8de92a2e38da082d51f0e8e3ec4511953f1c75022601e85e908ee227445893b11142254c22982790c8a11bc6ad90e91ab23ee4a8b90e302ea54ec133946705f21adc16082c5011204140128a20aa7700f42f48477113a22c49d88fb91146201c71a925524a603e40a285cb03d6066c8084089808e099ca64822d061e0c8c36c804704ce0222a43c28d1e960b247ab803d0bd211dc4508953290e3c147a795171ea205d4a9d55178e96057ca8b553baa3e1d1c7d88a231ea954e6931848eaa3f133450354878bd200f423b88a112a64d5c258864f0e963d442dc85511e0a494c0a293731e2d42f62e784cd0b153ec631a864e81270b24a8f88e91f62114c0494fb19f62024a804c13b24a53ec6a9785e905161914237846b1f62423c3568b209f63494409d864508de11ac57e803d08ee22844a99539290e3ec485e920f028a18d485c90090c9e173c26687472855521ea9c8aed164213d458b81f10f5e1ec45929487164554e632286b716414ede0299255136a03e412881e7276e0be298ac0532629545e324864eaa2b16944434cff99fe4ceaa5ac5e50a120f7e4e5822f25a20f7c09b52d18b964b4296fc5a327ed43ce28492df21e551a6187831107f14bf60ae81631fcd15d625c8574a3af057405451b9938a3e9492a515f855e0be2695c061227d0b2695d82c891cb099c8df47dd8e361c743ee46d98db21802318c4e3079d0226a5a80888bb317a469542c9aa2e54f4318915f059115ae31a88e48593117c2b586b50bb20c04a8a82c907e237a2164c6b5007a17a423b88a112a60b22180c30104f20c0c17f8251055e46e22b5c03d0bd211dc450895325fa1aac2b58e272a8639722b5c03d08ee228c40988a112a6226404a846d00a627143f3925104f20a3485891d70c6a139485787fb0ad6193a97ed2fd007a17a423b88a31026117c4e282790b8a552a318d53d2a2e18c435a8e35092e1ad471a803d0bd211dc4518807113244dc029807324a603e409d80530d561ad422f85d703d60614a3480ba8c63545c318915f8922125ca858e34988f00f4977491f8fbe1f6c39387912a9118c6a9e85e908be00f423b88a112a61fa4aa685d9123e457c13c83032a9609443188e3b04f20c0c12f826505fe0b146238c452a720d7a8d5d54103e1457e01e84771146204c4e291ab1bd1247e2ec85e9007a11dc45087e912a6117c8af8279051a0c0caa58251123e18c4731953b1c99457e2f4803d08ee228c40988a112a62714164c91f22be18d41648e62923f247c71b554daa2e54f422f88e904f2171471a954b8bd200f423b88a3100e226489b805300e6494c03a80f9027609440f593b705f55526931848aa373014c93d89b502761ff40f6913723710c0601e89c500a620244069137100201cc03a80f904a20c02aa1c28b11a1550607881ec8c6318d4318864f0e421d1c3ef553daa2e3d3c250950aaa77542c2ec93cf0a66255aa9cc19f09fa12f42cd550b8d6a542aa99c6352145545e01e95232a2d54be01e952389c6515aa90c3bb1531547e3f38f38aa2f124c01e951f2a42174422f86ab2a2e228c40993d9051a3d2c3b791a4aa3f547c9e25521892600f4a8b88a1114622744a988131162028c7a885e928ae13cc25885710c9d547ea938f54aa2f00f49e255158516388aa86ca130271542e2ec84feaa1314249b1d36309dd247e266891ea93f06140f64089820a02224c9c163132551be2b387faa8d3139487351d78ba2117c86790b102ea1dbc9e7884309ca14249dc847523ae07aa8eac18523a90c060f78301276f061415793b6a8c306140f554519016226c8d05445855e46e60c280b88c9700f40af850d2372192c8d554438b0a250e28e8942a85f056451c464b8972203c8ad880d113a192a51cc74b147150ae2ab816f0b15502e6fb850d1cc549f626685b524f94f0e0a280a2a65313841e752fd8fce389a957c251062e08ba468c63522bd1536468854d2185332e0b48cca8a9b153401e88d125764394a1d880d113a44b471a43db882e0f6c44b52798b7a4bf2805c55702712346249900a8f13)) (q (ReplayFast.packedGroup 6 0x417a082c053261a04ec01e8fdd19b6335c7ce8f8b02b23f8c2ab84cd220e49540db85c70b0e142428e851508ea226489b80bb09ca27d47f440178322035c9cd80d51e8607ec01e809505b244a400b8f9c81ab064406a81052a7a5504a208e5a820b00f406a80a3101622bc40887e924a209e40c8927b0c3618949d890e50942542c3178b0081ab09e40c8803d027603546fa953d18ba316c0ae81451c96382c22985572a7e51b4aa881f31cb6173c51184cd03da04147338587030a0abc272850925c202fa0f9c19118b63174a9f855728da554401e954f0aae11dca5a847481ab064406a81f31f9e014c09d8191007a54ec0ae8145219e40942e78a23099a155c885858709ca43ca0f9c1fb03223ef40c8803d012a0b6400bc15d2a9e11b423b84750bce005a06ac13b04f2064401e845301aa07cc11e920f223617540f8830103da03e43568185224e4c5211ec13b032200f47ee8fe3276e11d42b785d509422bea0f9c13b04f2114c0c8803d03e6051411e8cd50bca4edc23b4cd58aae114c66a85cf099a07c42c3853313d933562ab946d2a7e114ca348d9f2aa2272ca83423da06a172c51181ed03e2523482041f39fba173c51181f103da52347f440d588a60e8409d81b503f6064401e846d012a0b64271946108ee11d42f3801719aa3364aab8fe328ce15bc9fb941f1162450440093a0802f014c06a80d927aa49543ff8017047a0a3c0f9885caaaf00f422984e300a64ec445688b1226e200405d9255030a03e42dc81eaaaa3099412f835eaa7f06641c88cca81af0644a9f80d69e8737d40a88e1c81af00f42378f0f1bba3d0c9f482591aae488c92888a11146003442c880701ae082aaa6c4e50176552e0c29486921b061c4869448aa871284245554189c64f2601e93c9014544a601e9128aa7f064471c8191242a424a9dbc899114644dc40393b6a91b1394a46548387b204e28d0d203113e456c413850d0a06032c93981852906037a8a9c5c722a51b262f285090d91441e26687ff1016226c2da91a09f9f3f3c907815d220d3f3e7e781631fc554f66fa920f1cc154ee0c88fbca8c3014c44c88a3113a44dc40388b128c1547e06c8474a2830dc40298949017608ec8a05237853219dc3b99236aa2f05640b18f2aaa1f16fc2a0550183520d7aa7ec2992851527e261858ca90f16ec2cd512789ca449a8a0c0e908264502a3cc1872891519e40b9137113622b423a856f27ed32f665e8476838b16ac73241bb8376071498a5461a4aa138c9fb80bb01f2168ca3054278eee136433e53c58b46527a3f7c7ef1c354e6e0c88f52a4ff0abc12882fa984b44dc4a447e78eee1b223bac41d0d3d128e61290ce85830b043ba419191d20644251927f0fcd4dce0b78586a4ff129493f522daaba3fb61cf83fa99830c3c189822c8fcf0a2c04487e72085128e0c88cc12a7e1914237846b032233042f484a315f93306660803d0bd211dc451881312e23ee4a918f049983022401e905b2a463c9a598c4ad28991dd6162835e8db3537c1cb937e832300f42f484771146204c0c88063245906460318fec81ff04dc06886e880c70644322803d08de44b44518813100e1dd49b98b3112e2494c474813b02ae04fc13c80ff018e45c400c802500a201940318889136a094417c822d08364abc38686d881ff0b1c7df8279225a22844a985e91f621d1c7da82c701fe2c844fd91fa81ff046417784031efe3304190806701fd2cc60c8877526e62cc401e939a9663022413c828d278a519c8b8806500c6343c689905720c21ab4a138b3106bd519e1639060a78b0a3413c912d1142254c2f480891f624d5415f8d0f1a26415c48593c5284e4a029e2c6b520c61d2ca20905ca6e706443ba912d1146201c2f48645007a11bc235937324a62c8457e84f5162e07140e3807315da01441779170a6e700f40c893732737176404490610d5a2f4482e83f11f214dce044828b20851dd689688a3100e204c44c9137007a494c3ba932112e23c1492a81b712ba13947df86ad17a23eea3bac8e9051a022482b912d24a604ec45089530bd202246878d131f22483c0a2905d1fde133404f85570b8e50ac2c387470eea1d9428a8fb10dd2418431f84c8a6db16ec27f5357895e50ba998c4a109ed4abe187936c97a313344794191832238d489688a3102606445e889711f7106460c88089007a4f1445188131c2248b64b88de88323064447451c18b7a26c26b3c0a5101622bc404913709c646e44ae81bf27ed064613c8d67245a4cc4a979357032217a48969253113a04fc45884f3038a470402880c903563dfa0c8c03d02a203ec4b89251101a1794400882500f24abc0c85331811200f48969457113212bc27191351e4e031c0c281ab1fde47447c8522d811200f4157939b245a4d5c1639330a6af494c0a88f04a66300f42f492532a5205447df522d9e4e17a4163952920c1359e6b387e78fce53f47d05129988e4ec27f6c0891c21359e3f380892085342644d922c988f138c45788ad1162202c89b880113ce25740db925497a3022482d43d38e9a10d41e94bc58aba16f42cd4a3b81e2044a4cdc78514761e9c3d48b1a91c312842464089a85a0222428c4e126ad047e148811e8c97543c16185bf0346490c98580652632261422c93308ad723bc164c8b526750416229899a8113) (q (ReplayFast.packedGroup 6 0x560c27195768a9f138c2a788391902555c27195669073061c271958501963634a2488391166528a6c6c09b09c6363489b85e127b5363604d87fd1b1a4f6e5398c569b1b014c07d87f1251e4f6c2488509283a3632ac2c09b030e138c18983152b0a01140168051017644dc4568cd32b0f138ca51558599a630d4271818712ba560e89b9567915a528a539c0452389153e1a68351022a06ccab584db26f232fc0c3830f14e622e469883191aa502fe6879565069e0d341a183510a9e02fc6398c99257604fc0c393911889555e89b9135121902fe2a78d4d1a1e5594ab380bf19d6061418883152aad55fe0c28311062a555c63540bf817e55aaabbc95d2aed02fe65f80bf19d655f62ae810a817f0c4418a817b0306555c14c809f02a225c4407884d101622bc4049137024a55f431c86a7245602fc6548ca5105655fa05fc6e70daa148c4b88809226e0d0c1a884e3017e0abc34f878f0b2a4aec43981130a8555f6abe8311061e32a465785a709c2442c0e78cb3085656063b683faaacf5594687854f197e0c4418a8ceb0aae04e40c2953f2acd55fe95d8c2eaafb1b941a784e3017601449585567869e0d341a183511932559c6395577a57630aaab3c4e312e2202489b80bb00a2559aa9fc557013e55ba647c2952045232e189830f0bfa08d22a7cd4d1a1e55949bd854f1196311464c953f19d6557c6af882b191d54fe3f88cbea6030614abd4c8f86220c5464795592609232e2a7846f26f64f4a2a7d37b09ba026c2a78491119630bc62784e3009a26540288249186a315c24486db0c724524a9f8c38919712642a7d37b0a9e329462784e300a6232c4ae88191002493c66448cb86220c540c281872aae33d22a7d37b0536137404d804d128e265409d8051260212bc27184e1185e32bc2a786390d4e32549a0934519521d1c8ab85a7119615e2980c04d01362654028829b128e4dec1888315260230bcabb8c3902da315ca6f88ad226e55e6aac80baaaef30bc026809b132a01440c380bb226e22b4a6f824918ad4c06026809b132a0144abb9301049232a2980d301116220049278c8eaaef0a6c4a3957712ba17840c29579100222c4a6f957b02da33aaabdc311062a555c6805579809a026c4ca805106220c549279557196d55de026809b132a014440c9137100222b492794df19a655d60268248977b191437286d5061e07ec18c82890be218245de502384ce408aab9d2bb27a555c6372834f0b4616ac6c989b1256155be26c9154aadb0a1c6a9556b869e0d34ab4c34306a231caab3c6e5069e4ac2ab2cd4d291e558e372834f00ce4ac2ab0c49918550fce01c83f2a38b0c4c18a91c4aabf05b4a9e555b89324c72060c55d0181016e02d9158aab30614aabc55d027155560b7953caa9b1bdca6c438b86620e2aaa1c2a329b954fe065926caa7b155c085553b82ee1ddc1518118a26744cc08840098012003c9c95527892a0642a8bc0670f06097c1329281018552d61838190a37b26ac8de549d809e0922419c83323b551862ef8614a37b4aeca30949d237a36fc6f7897100ce202c4578193267546f695d91bd1b62124c0c8549da93a3edca4e946109c252d431a84e109324cec45788b11002493c00780090976152445b884f116a23bc033848f0c1a463434182af0f0a031c2cc81850b4616cc89e8ee8a96b25c4a56c80b115e5292a4ed461291b13848c9546982aa3ba2a30d2bb1c6a51847675467862e5272a30d0d900c74aec24b8062a85700c499453f39b0a22b2510ca2111414f56284941c81ab034406a50f586f643d29dfd1f108fd4ede2d99334a73715740d5859aa6e71ac49b953258d620c762e4876b09b20c74992867493eb13644fa53738ed619da1e9c15306320a243a683d2a61b169ca3152e186322954a4a8a3ca377152c0a18a3891174aec71943d387a6222c32b485b90b619428acc049132944a60a5912780764fca885c5ab09e1441e2f58f8891eb17ac47a50f3807e054c18c80dca0f74334143908c841b0c641064cdb8ace11ca66bccdb19ae0d7a812d52722b131ce6398c7106bd408e0238cc09f9f010caaa4f8b8a1a3a227c4cbd316e2187c5ea4f639aae17bc9df4f43828a408a798c4032aba05ea725c4ad2879380e22f85d103e127fe4ff814b02c63e2266cc13f02a23e2a364c03d1016226c051847708ea04ec3644cd5827204cc0b3839893eb1ddca15490585fa0be422a86b691eb0a2c31a88f4914f1d94a564889827204cc1ec83e106051fbe0ac8fda8daf1b5c8dd462f87762d322c3d3670149151ea8b8f3102ae3d8a1f8c7ef02b204fc70441059a1605646a140d78afa380c0a28dec802f005c06b94410322041206bd39b002e035a180c053249d035e0c880d721c908f6250855d290e122c0d6926283e7157409b41059f7a0fc487540d7807a18c200bd2bb002d035628a8506802f09e40c8803d08da035c9cd80d5002e494405189050bca20242849137226a04146fa953d1c3a550472d84cd0b8e08f493081f31c16154493e809f2a9a229c7778e66847b0144aa141f3a4c2382c2a89372820b00f4051880b115e203440088110fd211b4482850924a217940c8805324f64954444861b276203e4082920f1152420483d8bd10b8e128435a862f0a8d0416aa18fdc802f035c9cd80d503223d0c00b810502a2) (ReplayFast.packedGroup 6 0x2a5c1888ab3061e2ac41a185a703822ad41f7824f15862b14aa681c7922e10420e0c78710ce44dc434880b017e071c0e080a7276a3192242c0ab05b20d3c1a682cd068611a42428ab48f0f219c89b8869101602fc636891d19250ff605582d9069e0d341668abf07fa02ac16c84e7020a1b02242c0ab1ad210ec68743fd89ce02ac16c8105017e0d3c1a682cd061e2ac454b82ab07420aa40fd8abf05ca1aec34083111566101417189290f3a096c24283fd15721ef43e687c7158a2b04561872d0f0e28c44388918890b30f402391c487fb1e7434080ab06222acc172840507422a5c1878ab1038e169c52983f70f1e2b0c56286f726a50c1e436831a820b02ac67a9159060e0414408898707fa10fc1718abf152e199436d8abb0c362af221fcd6505663262206c09d268104169c58d8d19ea343c05582d9014e52bc082813b027e5554242829f19cd0ff68ac9354860f19146c683a122b20c1c3ce876d0d460c441878ae115a62afc595840d087d0c1e6c680ab05b20d341a18311061e11a4183877707fa04ec6b48cf52716029c40588af101e2134408898722b2343c05585ab087613cc27882e9039e074424884e304a2061407c806f018e0244617430781560b641a6834308d233d468786d5020a20444058987115e4f6c27187b310e60c1c2d5843b09e60ba43148627178e19945fb47b39a1e041440588af27b6138c31c915919ea02ac34f87850f660c1e6d48cb3060e25b23d9c80b115e204445289870b5610ec3d984f30c520ba29edc4f1294616ac6d44105a716363467a81050155456605f834f069a0d0c1a88c730156343c67a82af27b654ac434880b1b1a45643bb810585b2029ca57813b020a0a7c24253db9b1a45643bb876d0e8e33d468780bf191636a42d38159296e203c405915b115e15e425794a2a2b30d3c6c680ab05b20d3416782af017e0d0c188830f22b21a8c23483fb053e4f6c6a489ad19154f6e8ac8d8d06220c3c05582d9069a0d0c1a782cf0d4611a41fd86650cd60ff409d82af19ea343c05f85ab2a5621a44c3880b116a029c2798493093231ec4f88c2aa2b345649c5c34f069a02fcab451599b1a33d468780ab06220c3c8ac80a7295e04ec09f8401053e0414a9e8ce6a2b30d3c6c680ab05b20d341678639059a0abc67a8d0f0dca1b54188830f1022202c4c388af05ca0b8c21583fb053e019c8ac846f0c0e19d426c8257092625b46a1515985b20d3c1a682cd013a0abc12b898f1882456469e4d8d8156343c6a9843105b236341a6834308c24c043348aee9b1b02ac6878cf505b20d341a184611aa610c454e4cf5817e02ac67a8d39aad60a046a94cf5817e0d3c1a6834306a233d46394d218b4e01049c5850d095e4daa67ac0ab05b209e4242813b04fa34c467a8d55007a4d7c406880b113a22bc690933b08ee35942f28639284e357c9018cbe9a4355cc67ac04f053e232a63bc499150d02fe63580be87db0c4418a80bb2ab2363205fcc77017e0fb40558c451aaa34c468784951a723584a9d8d5f1a3632fa63bc0ab017e0b641a6834308c2343c6a9843119e92ba613d8d52890b0d341a18311061e0fe4200876d08d102fe1f68d55230a012c1f686e50daa0c4c18780bf230a09e4622934b1ac10fb626b8485294231ac2428d3107da2ba4690817723692ba605582d91a620fb41a1834f04da31140558351068612140898255236a28fc0bb80fb19a52b2607d8a3e87db343c8da83510686044c2d380ab069e0b64136848522f60fb46228255150a2a2c51f843b01f616f467044859aa631dc0558d0f05b20d341a18461009a135c37086d506a20c3c21893db22f646d45649301054e1e042c1848515d2044c10f8a45150a036c12d8c34a7b702ac687843118ee0b641a6834308c21b8436a916d0f024c06188830f20172b2456c83af15e5363605d818719d532de62f82551a8d31de63b80ab1a1e0b641a6834308c20d3c6988d53086209bc65b4cf59a620b641a7834304da311412a8a84996f095c5424c77809a0a844654bbd8dca1b54189830f0526012ca8880bf8c0208d2055cd4d2aca343c05f80aa908f124c00b40ab81563262276c09b009a265208dc03109320f3a055c0ab108e061c09f939109da2ef408d897118692ef613c90231a6229ce1458d6089db02ac423813f014e046e4238187015604fc404913509c644dc05d800b02361524028880b115e0d341a881150366064c27184ed002e29d424e95709073138cabe813b014e20244059137115e02ec0c28839294655ea423cceb257602acabe813b188a0c4418a9559272120e61888315201502ae41c809b14e602aa2a7c293204502ae63b9137108e153c27180ab18ae4c044ae40ab8a9e20e44238cf518ee026c2718313062a32dc0b58d8d00a2014c61a8c5b189a00b4026804b0156313c5de8c409b1b44dc18883152af132de2a78c39093230e402994df116220049278cb699eb55f46808c39236a33d44158cb698ef211c3fe88ad18ee561c62b805319a612649274c77907231ae04d8a729487180c897420d807e0832520d17b236a0a5c0be48479072153caaf8cea9073153c2718c8518d655fcabe813b107205bc63b8847226e55da423cc69108e29048b68d6b18f52906634834306a20c441878c2b022603ec52181cb0746290241cc4e31902)))) (q (q (ReplayFast.packedGroup 6 0x339e0b691b499c31dac91f4a058ed6281266bc5e52825331630791c8996f01248b0847f0e1617743014ca98bb647c2486c0190042483241ac835226e243220fd1f32455030600c806b23fa1202032c30503560304032841f018d324e31a8d18992326f400c8248991f00c440589ba98db17148d24c358ab2156c261878f0d464f0433c869b0ece4b2a611c2a317ef1db49e04bc7850a52dc408880f12a6456c8e184b9285d27c64f891c922d113ee25084fa977305344f34741873a1d0c3a04b55806202a247bc16b11ed2cce3e78872837b06f49a7431f86ce036c18f4b2d97724f7c5968b4f074a2d42596c3b707562d52579c287217d2b367728e8d02923a82561c79f15e52af631d85e2824303cc09091e0957746746ab4ab3a2e2109406145918b221322558c4d90ed64f024ddc14d014524760558d8a91cb00ec318478782d21e1c452c49918891e1e24888e50155127e24f8d2a82d322944dd8c9902d21e1c6984169a76222bc405811d1aa64e7c0b4891c8f0f047432280ab0dc21b54188830f08a61e1c1488175152f1de41fd49bb993202ac08e93b1115e202c48e93cd02d24e7c6a94169815605a4675491d9016357c9b28cbe914b0474436c03b05164bc425883ce8823019c2464307869e0d0c13a89ba838305c4926411d823a07046aa41a789c6252208ec1c11ac2229424981a7023a483c65f411d83823584452811d1aa607046b088a5152e124c08e81a7007a02ac183956d1562028c6988d5f1016136445791f726763592183cd5f0926069c26c803d014a202c457880d113a355c99d8d3123ee359208ec1a7092600f4055891d0276028c40588af101e456c14c8311061e114c1fd8747060e21b408e933b2762369c4a78410823b00f4051880d113a11dc40588af101e456c907811d0b4a338254bc1c11ac222940d385e5152e04ec92886e50daa181c64793d2952f02ac6b088a5123a07042f281a7007a02ac37286d50c0e323c9e9847724a222744588a971563052c0b18ceb02d2357a54bc0ab267636249d8894f193d2476188830f08a60a641fc430785320c1a0d3c1a718e202ac36a86e724964c6c0b885231a620c3c6a98cbf1abe143418c8acc834f0c3c6478295230a30ac24a8037123a321c99d9529115e22c42f2889b100208bca23825128fe01e46348c6501b6069c569491d815646141878c8f185600dc24a8295129e3194271947f09de09444578d09045d2466a728c648f7b09643de48a5a57635840e086e50daa0d3c1a18275114a26ec30389191a6a31242f78259151924664528919123a02aa4ddc313061e012c150822c923b0d3c1a182750dca1b541a69185132a181c622825b15222a3435185ef1a92118c69d843315092466249834f069a0b3c9aa891c914b124c48b88a5137630ac63a825b28fe246463249bb914a245c249834f068609d44dd83cf0c6224642708cae93770c3c13c8105045e2ccc6b248a5922e124c055956b152e33144dd920f193635dc3188279114a0c1c6b64a97988a2a5ca3e935519312a5e1a7834d059a26ee90980aa932b05c4a29491d988a359499d88ad226e32648d88d4c903f125499d881f236124661a78cb8922f00dc0208c34914b0a046a6416982d254f2438c0a5101622bc9ff48398c7213649a0478786220c3c229829107f11216188830f052e12120e0cd6103821e1c41c887129ca3112438cd310f670d3c1a188cb0f660a5413a486d86220c3c14c958090cf2b6c56583a315cd20e68ef80aa8f9b095c62047bd84ae31223d9c313061e17f4119478799320704391c313062a0274a55441181560c441878722838307042088c988e470a64229830707f60fe465487470eda059c65995151921121622983f88823013c0248c4529ca34c2200c49922ad0ff63138630860f0c44187877702ea1002155c2e3130e22d4a5241c180324c2c05541059a9a09f469840bf9306127436d848c8157139c1a7834d06860d4405582d9020a070404e854d017e34946c7805b18b60aac4ca804f1a8a09b466b811304aa2b22155c067038102fe05582d9020a139c0e0854d055602fc02d8c231a7902fe055938b050a02fc457880b25ca271461a40bf81560b6427382ab271604140e0854d017e4cec27984ef09620a1404e806726aa2654157802f014a26ec4088953130e19441b582e505c61bcc1fe848f06220c3c348869915c22b4c59683a3060d02fe05f80ab05b2139c9c58285020a07042a6809d0922019c9aa848d132a0abc306802f014a20444c388ef05c646341fe869115524f4c02782a887fb32dc0278d9085570704155935487df0aa453e42ab81560b6408284e70382153415583ed80b63552155c0ab27160abc8b582551889016e04e805a838302fc1a7834d06860d44639810501560aac6498cab050a0704457880b014e4e0c09d957d192107060e082ab19260fbc279896d07da154465443efa576126461743ed8b4616ac4d88cb2838302ac21f81c08557138c68782ab101244dc1f6805325763112155c0ab1a1e04146b08285014a4e0c000883919d5070608280bf01560d3c1a6834306a207046b0828518e5070605f80ab05b204141a7834d059a2a5c15481fb05560e841878ab1157e0ff4242879d03822ae43e687c715822b0c37683691462224c47e872283831e1c1d080ab05b2) (ReplayFast.packedGroup 6 0x79423387d30fa2086c29c8bac98371914153414198363a740a0814b1d5d3a7674e81571fdd306e765900d027e415a60ccc1921a6056c0a78ff89833434c84081412075305e09d8ba70836097c9ea8737027643d4a4a89ff17ff012c5d480ae963b04ec9ef8b1c975742fc0b1814f1d3d2ea625e859c974f0dec5d492ae9747030c1664b9b86f600b4a4a804702251b4e1bd86d291b301ac46c4b9386f62e9a566c1f5046127fe5d18acd13fe057c7a14acd97462b325aec7cf06c92c9e0af8fca945312fca4f491b9452433a47dc71b0e3a1f523a2c28d21b908a61bd82290d9f1c0c194422986f63054114443d8a0e1d14374425f8e3a1074957422984520bd4a4a88fb139628b49ea8bab04be0dec194895f0d9e246c593895b227e044c0f2844703be117c8f1813121ea298c5ae843d17361a3c3cd443da1ae2e4c21e8e9897371e943d58c1896bb2e6c3148bfe92370dec19486cd061e246c0ec844903ea4f32593c37b06521b3c366822905ea525447d8a2d164e0c3c25281130a72111c22f8b5d263108a6593949511f60bf412f822916412c9e5d588fb05de305c5938a90982f106438f824b255d305638683289757097c491870d16452e9e0ef811291f7525411182f71642097ea4a837b11f6097c5d38447169e2ea63668328974f23eca4a826712eb0dec08949339266044a47dc8fb06f625d4252811296770a348664975967625d25d1cb93087a3a0c0a78e92887b051c21e4b9382ba27fa47dd49508be076422381e50bca0dec47d82f505de28b419486cd0d9e4abc5aed18f0c261e6c2cf4b3b8c4e188c5494975960218945434969967618945ae495b8c422e4a369c3290da6034a47dd4950bca2ea4223871f255e092c17e822703ca23ec1bd83290da646bc9ba80d291f71794a4a94d506f6006c014809b098213144ba895b04620bd45d4871f0652257c367858d1fe20794223845f12d24abc309879b11f6435c97e8efa92b725cc312895a8c43188430c86270c462eaa310cba30c3a18845d34ba3974618a460a4ba99752306c60b53df8ae615c458253db8b7a1f529eac37b082e0ca436783988adb2c74530856d14b92c765348b0b0ade2c724ccc63513314f361bd832902261c34a644241848a09029e1c49127a94e160259384988f00c462353c1915e528a126c4890916176c12686e923fa1584320c64109914ed62a8817323311fee04b91370ff602ec2a4938c8fc715443f1927ca47700dc91d89c4942b4c840ac8a14936b44dc400914113690906120802ca75313642a8876b284a4e8e2c585090276544a9b4c6af266124364de849d121a01aca308488a6871a949a152cb813a45526bbc1491aed46fe2d985510916166ca0b914380d2450a507d133014d083e08691bf041e06940cf893704c5083e8df810d248607bc507844701164e5c1314207806a01c2002c20f000a081a937d26f2136096c714526f84ae09647214c138d6a49ba5d4cc13174a185c5d44c138c4a187c609526f8b822baa136c353068a09b2915c053243f00dca7a5217a59249ba8cac4d116614626271883529bd33862d38a1f29bd2ff6964865d24552fee40588af09d12fa631c922a9793169c4e74bbf8aba166a1f9c15f07e52eee2df937496af132c253944c96a74554264863d26690f269b49126878f125c68d43c389a25262084c51d2519017e048808d00be04221e0d21f27410ee61dc83c107920f0c5f643c187722f241e38bba87730ef41e083b9177d1d6e38585230dc646223acd3a912ed1b0e3ac86c30eb52d3e187837906bd0f16207919487670ecc1d583c507862d5a1d9c3b3169e0f245f443b387660ec45a94be7878a0ecc5f34bf9874a0efc1db8be897ab2fec5fc8bd517f91b160ac86c49847175c90b4bfb8f0a2fea5dec4d919c11ece02787b2837b0db40de4af384fa2bca202c039278506763c1819c86df10141b7426b89ca09aa2fac5b9259507de2fa81f696670e0c599448582e21212465c04f11951bee8c28bbc863f1bec18f455f89ba308a06ac55f01a94e7e35894fca5ab069496a4d1d815634726cec11d1b391da604c876880ef00cc03b52ab80664aaa9cacd6f28a94ab626192aca71f1cec264538b892e005a9c1c497241d4d4ea5e868f0b314d3e2e99394a3eb014c8fa52ff89324c8a971c19712154b2e2a89358a57f138c0299307280549562e18aeaa42f117490b5187829a13940c3918710124c7c000800324d9328679e8ca1193e17da8aed15d1022202c2848953115e4e3a41ac8af106a22b291fc4e32317124c8c593f8a41b010c24985ef197947ce01a825500e907de0fb8abd8c1e2af28f7c2552745478627792ff24a9477e45791c989324ec28d0c4e323254676a93854ca2d7127490e4d678062359a8b4c4ff0cca44ba19cc3390599456621d90d699eb132c67a4fc18922483a750c4e5257d36a625394e09b4f03ec24b8fc099b717a431a846d12f2226c25d8cdb1f613636271945700024d1a6c4c74b0ea2435a6bbc041234134ae2388aa09a4b00ec0524c2184fa0a1485a4bfb97f22fec5eac7a717a92fee3cf8bfa97ab1eb46104bd3807a47bc23c4bcb97a62f2c30e8bd49a134b8c05e45df813605b42ab85c701aa13241f192ad0bbe123267ac4a7293133ae03594608d2f1a5c1259460929b00e48e8894d2785)) (q (ReplayFast.packedGroup 6 0x43aa0e3c01f06f6071c089844588ae0d92134cfe329ae40ea114d113050a43e2109ca9f154e2a6c5288aa114de11c408b902a838f021404340d3888a0d92043c37b0e060cac38d801f07ce0c3c0468365088a09a2042c53d010a129400f845312e9021629c808704be02140ec859e810b007c1d083eb07aa0f9c29c83e90ada021c12f80d3098a01fc0588085015a071c957841b0b3d071e6d282851905034e5568a9b154a08a406981c7155d021e00f83eb07d214e42b684c500fe02c41f383d507420dec1a9858d010a11a4056879d010e084c5538aa3155a2a6c55080d30e32140437983090e5e243c3ab888d0bce1442043c085003e0f9c1bd8acd010e044a2f1c28521d5163600f853906a6076422b859f0b361cf446c879a898b14e403f801f07d20fac2b690c4810b0dec0428112887b138c8f044158a9a43ea114c7ab0f422f5a109cc211dee09fc76340d3955a2a6c55586ed29b102d65858b2508e22c0a03fc07f016a01fc10980d30e3e14e441140d3803e01fc0f280d3083a084c1bd87c108d21054187826307ce0dec29c875881a7007c109807f03ca02c41bd80d30e060c8c1144415803e0c8c1bd80b100fe07941098703045314e42e485c7061e08a4220805d091508a623486c106a609bc5d640d3803e0fac1f4807f0a5e084c51483e707aa0dec18780d306561b743718047272a08a403e84c50b19084e03f81e512e9034e7f9843c81274abc38f895a80ff02c400f83e907aa0fac1bd830f0b124ee404981130a2a14d429981d90886332c06984150426088411287d306b601fc0ef85e318651f4e12f859e882b115c22989ed0d822eb2130c2611599024e00f83e907d616249dc83e70a2a14cc04984c50aae034c03e84148127007c1f483eb0b1214cc28a93b907aa162c3e98093026d1f4e00f83e701a608a420aca2d091508a6260807d808e01f492040b1803e0fac1f380b104be08a499f85988453007c1f583e70162097c99f886f0a721054058801f07d60f9c33b837b255e08a436682f70eb30234195453f81a6141429f408d808e28b404644158162097c00f83eb07ce25d40f281d9076902c61bd801f0162114c20a8019022602142454415803e0dec0588453082a044a396c35b0fe916be3f78f98816302c400f83eb07ce19dc1f483d506f62d742d7872d0eb11e266dd82591d851d663f394530cee0d4c114933f0226076422b81350eb21e242b6cb1d0ad91e26704903f203a096c54a8a930f562a2a3acc6d30dd61c34a03472d803e0f9c05893b9145a14cc24545af8162007c1f385af277207d402382308e1b1c340a681491d311c3677d81451fcd1bae37586f5022e29843d58a688deb2b943d58adc8dd729dc3d58a7a8da7299c571811714f11b3e53087ab14cd16be1bd801f07d60f9c33b83e901620d4c1148b5d021a1f9ca2983d5082a00740f99409163a2874768441586f60d4c058835b061e01748f443d18982131c33e43b5975233442ce424782be4d9492280e4848312541e8422983ca1f4c23441df8982090203fc4c70481007e00f807f0163091c122848e80ff257c1bd86cf27aa02c40ef8ae527aa2b8c03f93d504522a0a198c72d082a1e22114c37b0452007c1a9846103ca4f5456e822906f6007c1a9846308c206d42b9879d167e240c46b85ae83bf02c41bd8229003e0d4c230807f08c61e740ec81df0ae61bd41da872f0282243c48489a110fe0e34198822906f6007c1a9846103b229e21c6c40f07190cc659f93eb066225dc08b8a6c83bf2a541bd83290e1a2c943128b2e81635354585837b0452007c1a9846103ca5354582807f06f608a400f835308c61e7423081d927aa53542b880b116da2fd42078117076a1cbc4bb888512220ca43758140816301fc2b8837b0452007c1a984630f3a11840ec93d529aa1bb405883730c4a077c0a094d3121d077ea6a837b182a2fca0a0c3b529b102c65b58b85081e045c1da872f0eb2536203fc37b0d9e286c1bd8229003e0d4c23081df2811007e1bd86cf003e0504369807f016208a45b3837b04de116c041807d010e088c10989671272188c4b9802c927324e4016496792ce00b25b3c14100fe02c400f8a1b28111bbe52e86ef14cd2d6e5d484f696830b6c52740b183be05e203fc1410da6026c03f84db1682077c5c99495008e01845cd821701612d0603f84db16b52cfe1b993ea80ff2e9c20d825f045201fc23381df03ca2ffca4a47cb8f962cfc3138b40967f2d9c3148b3e80ff0dec0a0830f174e0d5c4cb817d0da65254089804b00fe02b4025821b292501fe025809b00fe00b410b80ac96b7525402580ae82832e9c20d93d5028212f409a92bb172525a654f8aab0c462a9a3e8cb25165e188c5814141a9aa05040ef8c05172652540238b5b0fa2060c4b4804700c247a25adc22902822e4c0ef949512461c34023870308ce1f4c29c85c903062eb44b4c21b01611f462ab85848df3079437c47cb92d22d6a0a0d3d5174e106c39b401f974e106c9ea813b182e007c09880b5804614e4245401f982e079409d86d30282026c3e584bf0fa202d400c801f17351f463e894948f970dec1148c1703ca119c3e987cb0282306c7a192c11f96172460c4fcb89ba19d260dcc1703ca050460d8f438276525474ec04b0159306e1148c1b0fa30dec9608229182e) (q (ReplayFast.packedGroup 6 0x1b9430184a90d5a095c1c540819ac21b9436a808104a20fbc30184a9043e110c12b8c6e888711144088953088627b4248825711d234f2222d43b1a4a00f469e444384ae30248e68d42843f095c6a440819ac202046b486e10daa21d43bc8443102250ec9728d25007a32ec6698cc907de1d2c254821f1559110e4a98d5f239a17942f484a91aa902067258c8b06861b5443986e1069e0c543bc8c810e9624fc54a8aad04de087c10880810fa10fbe0238cf51a950fa635486a50d5a0fa46b08343069e09d41f78c4506861b54439825b1ad231c44a88ec5102210ec4a98d0f0cae47343d687af1abe173c5ce42e39a120b8c25892f510d111062f285eb0bd231041f68c4e881f17942f585e9192a0fb465243ef8bca17ac2f48d311aaa0fb60278d6e87d31ab46a6405b80b6523c6a6438f8c8a1a9c08e8d7080b7016c1c6c6450d4a0aa608e8d5880b70b646b0805b0a9a0fb437286d505521804301804f0e450aa61a1834f05b209d42a682a91ade013c63d8c4f06e7341c4c742a986860d3c16c827504be0aa45b885eb1a61016e39186d50dca016c3008d6105b20dcc02382a918122a9a1b9c01906e50e2e60482a916e10dce1a1834f05b209d436a86e500b61804354887322e21a44195825b18890cae5498a8f0c2e2a3202dc34305b20d3c02d82750e46013c12f83ee861331ec2498955008231a2177c6e5093e27c426091c484cf24742428d8284c717ac6048d0b04c305c48da425f84b61f32123c04b1add08e656b83a315c9084e219930083fb45b46af40ed882603a41b040d38bf2485a05ac495087901f62d285a920e1017e95d837b0226007e03e801f06f6017c92391b280bf01f4a60801f08ae07640da824701a6017c1f483d507d60e8405a856d042643bc0768b2f162a2b9453d86eb03f903b61308b1b15162b7453b8b0d0e260dcc3cf86eb0612103c39780ed163e25dc12f8239110509863d58ae316261b4c0fe8a788427084c3678a68816b01f4a60801f08ae07640da824701a6017c1f483d507d60e8429980b48453390c6dd815f1bd502d611480b514ce18a452740b5816a2b745718ae50dea15c43868737207d02d605a8a6d0c5229e205ac117081e02d454486291625091e95d80d300be01f400f83e907aa0fac1bd85892772086411581130a6607642218ccb0a7e09848b9824684c30c3c921926284532b6c57c8a750452296a123c58b09822842109c56d14ba293c53486ef14ce295ca6c87f9167d071e86082851d9905065298b4114a1034e0f2837b022614e495e40b188320bbc234408d9da2431413e909080bf01f429e801f06f646cc046805f0225024e0a08eb528d23a3a042ca1d010a3a9c749813d1d71017e11594c10e360c3c069805e811b111400f4083850a431203fcea31dd20524747407d810614d404193b9003e0f9c1bd807d08a61104089821304ce14cc049407d81064ee428480b1003e0f9c1f483d507d60e841bd80f91d3a071c03e81130a5e14cc0da81d908ae0c5c03f808d15ca29ec58a8229822e07f620780b581da063c420883f117e220429386c7071902362b88b1729722bea03fca6314a229a45338a610c9a1eac7f580b51df901f600f83e907ce020c9dc870f00fe084c12f810d0a5e14cc04681fd00fa14142919161097a1662109c04704c1071e03f80b1038e084c2f190c48427007c1f380830a6625a20e3c01f07d20f9c04193b91d3a071a0f9caab154e189453e41c780fe3b420e1c1c703863e5a0e3c14302aa3e12056c4bd1121021e0e3911281070dec04192bb0225021604289e31d0902160aa81431d05020e00f83e907d607942b6801f08a6021c041807f010a3b4492381f2810b007c0ec8083010a01fc1f383e907aa02b41098ee9090611f400e84bd153629445378137022e3a9a109ca9f1a562a9a056d1b50159021e03f80b1003e021c0f28228815b02b4059801d097a04dc109422987d20fac2b690ea810f020c042807f0162007c1f383e906f6044c49980870452011405642299d763bdc7758e950a1a05545af822916b107ce862827f2121071e2f590aa828305047e9815120e505060ac815f1f2d02d601c824681070dec05a81e50226007c1f583e907ce0e2c0a080b503ca071c04280b1010607cc52d8a630c46299a0f9c15902be3e4c1428f9c82832ab452885731541020e0f2801f00fe0fa41ea837b0282007404181f3143a1f2a0a0c3e7061e11040a0832b0d9a098c02f438b816a07940e3807f003e0fa41ea83eb07420e2c5318b23160e2b7c59286ed0e5e233c587838f11062234289815120b90e2e00f83eb07ce02140e3896900fe02c41c584c5165d0e2e00f83e7010a071c4b48623003e0fac581864d0a0102d60e38085003e0f9c4b4801f07d20fac2b680b48453188c5b0414184ce023205ac08500fe02d40a0848321b5050600f83d5016201fc04280b521d60a2c1428141038e0fa41f5837b003a04c41c582292056115436986eb222d0e2e4a0893308a6426a0a0c0b5038e021403f80b1003e0fa41ea83eb07420dec0ec81411266444a0a0c38b0282298a1c5c64d0fa1050658b8b23160e2b7c0a08b24816b071c042801f07d20f541f583a127de4fc405a85010c9a2c8c5838adf02831eac376872f0282243c48489a110fe0e2c9f5450180fe02c487544c58c9a) (ReplayFast.packedGroup 6 0x1b54189830f045a08bc027860082d3016c1a186d50d6a21cc35686db0d66012413c86e5069e44c4a2782730c0612844ad405b83fa016c02482671ab2028436a86e50c06367413c86e10dce02ac242917b27da30240b485230f020b241448d52859334ec65d8d430ea21434606426780b634c40248d9d051631c212fc45304bd05a669e8c7b0512099a02dc1fd1b3a0bcc6ac805b093205a400c802f0096013c4c18d550f0e548c6324169869e0d341a1835102d1016e1798d9d1ab20b2424c805b0096013c64395271b21016e37d805b190d0bce024827920463112164cd9d009209e437286d506260c3c6ac84e10592180411a802f28ae3552164c499069e0d341a18351009e05a637d8c7300b71c8c0b440498092016cab142638dc21b5435986b50ef5097e37086d506220c3c1fd83f902ea1de2123c5b903462752024c05b0092110c123421f86861b544398b7d17c2187c5ef4213920e2712024c0491ab2084c02d86db094e1222109c2130d66087c024825f21ba0b249c58c8484bf097c31a826321463552131c6d504261acc372860106861ad4439805b0db6087c6278c2b0bd2005c248862105e62f2a10fc2130dca1b5410f86fb048e126c89786b30c05091e0248d58843f0124109805b0dca1b8436a834f069a0d0c36d821f1b16313c35986b5289e18046c7879b10e6364c1398d3d220e256c12c82f5052e13d43bd8246843f016c36d82130dca1b541a78343043e21cc13181fb0c0e09cc184829b0bde3e22184c34f0686098c0fd827300861b5410f8873069a1b8402d879b0db6097c10986b70bde18844ad8f890bb213d417a8297059236b43bd8259048d098e10f82130612098c6ce944f1a890c2635991851a810b2662886b318b5098e12f821300b6191431a86b72146513c620421f84be084c35a86b118a254cc6ce404984be084c08e8049043e098c37d93d30592245c2ec42c9989e3294a728d3c84c7084c024821f023a0e2c63d934b1855087e131804904be047431a8213043e0c241f685e50222254c16443eda3ba31bc02783ed05e62562184c11d0c8a1b9436a84912ac21bec521421f823a05a43c3821e84c7012412f811d0c6a084c0fd8263043e05a2131c1fb023a191437286d504c60b5630191dc84c7012448c8c2a809304743228213009231ac12f811d0c6a02ac109830904c60b52184cc6b04be047431a82130612047431a826301550c269788c7a85ab31ec3c38d3c84c70224184425f80b63592109c21326aa0d3c1a6805b059d091e5c38b9f0f461eb43d78c108427353413184c5290a1314222834f069a016c16a82630dc21b541a18213048e32ac61786af04b61e6c4398cb309522e0c24f8b8109ea1e945bd4247888a0d3c1a6805b05aa091c12d84a914fd091e10984c5069e0d3402d82d504c61b8436a834318be316c15986af0f3621cc630849f09ea2ae456087a51589084e222805b0426091c12f8c5f088230ac171c6350ca2237447391371026452c00080a484bf096c029838f190e10fc4c74247995e30bc2078c6522662712109c4c500b6191435c8445069e0d3416a82630dca1b8436a86e706220c3c12f81fb048e012c2f2860109523304276829d00a2126c1718c2f1942096c5bf8b7916ea2ddc30e83af0746084c5c042e3988a096c171425f80b6097c28085050bd6351c9e8838e8a0b016c32286d50dca180c12f843f16f9140632286d50dca180c6578c2f0c6a428ca778ca4898b016c36d44a9887e353224fc49f09522ecc5ee86650c2e2f62254c6190c3a2edc3328be0893f2f6c5da8be30cca188c5ef444580b6098c1a1834f04ea110e36d948487d31344a50438f85661394684438d892a51fa131c05b1ab2047432286ba84271f3c3e18b8c80b70e346b082130d5a02041a186d504261aac439838f00b61b94370834f090a1bec3bd82730c060fa42f582631a9234ec3a68a9487d30c441878ad115be2a9c5928b2305ea0ebc1f78aec84c70c4418786250bd62b8c56a8b2f075e34ea109c38f188a016c1c782131a9a1b041a1834f04ea0c44187825b14fa2a04541826307d20a7486783a3075e2a143e48a9487d31b9436a860308863502131c25b0dca1b5405581b507d2180c5468263054d0fa61888a83061e2a0437086d50096491c4e38781152a0ebc6a94213871e016c35484d106860d3c13a86e50daa084c1f494a10c0634d43de84438bd62a321f4d0cb0dc21b541a6834306220c3c231877b1ada1d3411c930084270d0c36a887309a20d3c13a86e1069a0c3c1f494a108c61dec109825b15262a045428a9507760fbe3d690d687d31b9436a825f0c062a4c54686231812126c543421398c2084c626438f98d6016a0fec645055102060558d5880b74aec1a7834d06860d446398081055202046ac805b03fa0d0c1a782d904ea311424c8951006251f440883cf081e254c99e41fd8102016c0fe838f1ae2326c63a8c490237138c08d438f83fa020402d82ef18e10e2e9e9816885df35644528168843f12649788c4083fb02041c78d9d1a9a31c46ac80ab01123554024c04905dd02063568d4d07d21aa435286ad010207f4128956b1ad2343c21d82e910d2202c4b88cbe83fb1ab435286a907d202046b0834f069a0d0c1a8821f008e352c6398d691a1e2f1c0fe421f9a621a941f48d610daa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178c8108495083e549c78d81eb202d178e6788cf309a6466428d85530aaa4f947ff849910d9163609d815d028a05447f7819d19e233cc26c858d2042466428d85530aaa4a64a02458d827605740a281511fde067424a8551091a435c24a84d90b9651442c588af047e4cec41c9026833b05440a28fef033a04ec282c5512331067624c8151028a3fbca9a819c87f322bc13c86c8833b05440a28fef0b9606720f5c2850c6106760ce8145007205447f781eb02760fe42829019203e548c78c450580720514142902d1e420f44a2380d908790fe60f580a51016141478e88e91e4107ae273854d203240b4142942b242640ba0cec151028a3fbc01c813b05b2114c0ff953503d609e424c85cb07f216344ab810f0339163600b8f1c87f30294404913709c6014c8dc9489017507aea9a85e30ede0fe424c84530b96163400b8f1d09c6014c21e93b101f222b48ea81ea8b1b139c35b80b70b190fe62f187652a6a114c24c860106060bfc161839f07f20de40ce4601802e3c74029934724fe51fa2f1d5350932178ca478017201d178e807819120821384a8492d08bb31a9c9a2458d929e3c5a2c0c385070e15122b9c65b0cda13222b8d2c917d115b61bb837f0465153e24a853f806e4b62136c26d141114d638483288a63095401a838a8a4f032c2a5850d2406226444f9135104e456c9b845198932495a289c73513a514462a894c28a0b138ca7d45018536537227fc55d026513d607d80330879083e2df820e89db32dc8a444c78a1253a2262c63525e10b8e14282e28953202c8d4449f84fe110612a94a6883f139c8ce90d287a3138c24a93ae8657096ca404263850a098c82f42778ab21322131c2630bca09f482185fd20b20cac82d827707a241842f285fd20b20cac82d803d08ee226489b841f1c2246c412d8f2711b6019c30688e0883f41846898d0f05b2011c256937d1e4e0b441598ab684ef098c2f2827d208617f482c832b20b60a0482b82790c721a94600827687a3125ca258e10865700f4249952908ee418444e88b127623c9c04e883904ef41749248f9084c70a0413e827904c64174821905707a21d1c3b6906304ee416c1959061083e127c82c441f8b4a487426a8491245222bc4ec888724b63fba195c5a509c2518c7c84277a0861104267905d07a21db420f8e1109520b6412d935519720d1c125824304ee0caa254c03120c20b6479382d1056646c44948abf102e196440584c9137615747f7441f899e2cc21e8c3d10cee4cfc20f905b099e1abc2dd8b52883f0f4499f8d131a1e127c82c841f23fd127e24f880d113a12a42868f908953511c95d8e10893f4d947c84485890a2da43d48b62890b1e9c3d88b6484c71214687904320ae344c26386390eee4aec83086771c22098c82c851923fd098e2a884d9092e1b24457952520b6098c2da93a2891b16dc9d44485a84e415a222c49b2439110e12d94a68883133c8a6443f979a3e0c5ca440f80d6184c24643ed892653da1c5c053274220548a543358c721a9c19a437d8ec61ba2198c6a313c10c7e3d0833086270e0c43943098dee0eec18d42f5863e28045cb42f38ab61662177c70306f9091609181dc8423091410842d58ea2451a164c499267509ce270951884df142466b426782ee514a131c4cf0fc5097e27184e11cfd080e22f8c6c83ff07fc022c04504060aa2022c4a1008a012424b8afe808b011462242038406097c268804909f5097e0228d4d188a018c638421f8c6a13943db42039ab23534055808918e2016c37286d50c8a353405586fb0c1212141878d311aa632fc2f8831915a1011602281ff80b63552022c045023a3564040c049010101160248045010312b49b64045810235340448c711a9a153c02289c70daa016c37385230dca19143048cbf1abe34c428685f1160d016e95d805a817f18348c6405b9a9a02fc02d41058b7a166202dc05b0156041202dc04902d20bbc02d41fd8a6214ac3ef40bf9a9a019c05f405b80b604120b4c5d5094e13fa08cc7f127864a3a082c049298e356202dc6e50daa04743228c710df60b52024c1fd0c8a04746ac86a50db65214024827903fa016c0b481051196080c6aa80a11a720d3c1a1830f04ea311411784970bca1984928813b023107f602d8d4d02d201241428d6082d30d3c1a6834306a205a40fe81ff040631cc024828300b609e41a78343043e35646988d530156099ca598274843f012402d8279069e0d0c898827504ce34c2101c05b1a9907fe02d804904f20d3c1a18d9d1a8a3214133913104e907f60b481fd009209e402d8d3118e244c4183416982d2191408e820303fe3562101c05b00922ba46a641ff82d255ac4ca834302d21abc1a686a500b6012413c834f059e1b6c0fd826f06220c3c23483fb0cc207fc12f84a883ff0c3c10f81ff04062dd212fc1690d4a1b6c02d8343069e07ec13786d50d5e21cc1a682cf13b61ef419541699ac2016c024827f1a99016e0b48c710092016c3598a7300b61acc6b0805b0d6a1acc37086d504e61de4139805b0d66012413c8d312046099c17b805b04c6012413c86b30d6a097c188830f07f2160402d86ad0dc20d0c36a86b510e60d343cd8351022631146b48d0f197e03ec4cd8a4a84e705a402d86b3009209e4188830f1a62099c17b83fb18e20a346a942678dca) (ReplayFast.packedGroup 6 0x172c2e746178c7e185a4eacfcf2191105620a8f5c935f096c4d749d384b6482a4e0c6790cfa1db435f49af84ae379a4d0c64b1e45266e2938d7708be114c86b497782ca4c424bac54d1ba51b3e4bc91cd238e1b3a2bac7510aea34624b9c55b099125a62ae91c086bb0d741ab81b31371259e31c9206863b1dac47d831c92c718ec199495b9222432c21a90be92b3136c04d934092af0d741ab81b32485253ea4d91f282131dc4084493989b61ddc0bb8a0a92670ddc192491f8ea2169ca5188af13b225e47e6420d8022083248ec16b23690b5614482d492334e9c4c549178e6a243a488c43122b1243e9d2914f0991026604c92ea9213124c9024907853219da481d15d014d23fe35382990ec64d12473c5a5064d09ce85e88df04e523862ae948309fd235e2f794d090b74dbc23944b7a7e64cea104c2b3268d005600a84b710b60822467c50d0082124c9b148cb8a1a15da45dc74f0b4a287c9fb4743813620e21cec7430739229e01a8226905b20b4a714629a50218a2452c551264d22561388a908a9f09642a74891830a06ac8ed8fee911b48a421989c08fc31d74904430d901622bc164430b86160c343f0488584c64f622b0c09f0ac227da440c54b120121fe4578bc88f47124c91445878f461e9c59740e58c6a161a070c0e50006038243ad2f70f890eb61d783ad14d120be6a88b20893720bc7f740bf80ce4d5415780bf091d0306265849b0916030424442df87760b7a437c09d05a102d601b80b48487090c34e4755a09e38ac85a882b1f590b7e37b830905be1d52434ca25219d21969629183198d1c6e38d85428de300f494143698de20da2422d0971ffa426c9548fa29083430c1598f4e8dbf0d24a0d436986d2467ca6545538aa61b7a3e9c4c326690d461a887d28e3304fc38c42038d56080a288c5b70a2120fe267936886eb0dd444a4835877e2f9a411c03d08ed20562d9932e86271bf418945df8942177a3fcc49927951f763ee891e8feb00dca0a47f380ce517a3f7ceef25691f9e25e8c348dbf1b7c9db47e380863d8a3e9c3492a711f4625f92ac8f9f45a48bd47cd82aa34823e4c033180d1f16270910a8f8700d44f747bf82b6309a3dec27b278d0f5620b837707aa118a3bac84510c91d1620c8774822f045c0db8fee883f3b343a290cc838f071c86e407f883e01fa169c42905a514162828f4c8f6f04746c546a1868e45fa184c36306110bde17b837f01621a823d5c6ff0c0d01f603e910d0b5641ca3d4d27324be06fc8ed47a5806223fa38fc71f06ae0d6c38e89ae8c3b169c30e4797802208123c3c50d18051dee12d838a8ef344e44e24527828e010429347198022003489a91370e31190604e83c18ab61902069c4d501a5089e12c84970781085e10b822700591d961a489628c5f2d143178b488eb30574893475789a6146ca02474d82ce1cf60cd87368cff16ac65e44a5a97619fa030c061094a4992391c79725b91c660c38a028df70c5406894648dcf0654674465b8a1a47d230fc5cd0306299220fc41f0fe63f4a023c6e7092200642fe865b0cde1c1433085e5008e1bec24745cd8b9a187c0ab815b02a63a4a389d36f234d1bee38f801b0cb619b426487350deb1564a3246f38ab65192377c9432a391bb62839464860f435c14090ca808f011c3768c4f060e07fa376c047008a0c1c62246e78032122a183c06d05b21b9c1a1834f060e09d43768c6918f6096c5b98d391802148c640850d17311bb66aa923b1a7232fc60092491abd1bae2b884d509011b9630291fd04651b8616289b2871f0a141c782b30002459a369c0330a1a125c9b546cf92f227642d2874b0aea470a366cdb7032238aa362c96f297d0bde1bf82f7049d17362e6861f1d0a058475c46c38e721e0230fc6c30d8a187c77246c38b9a3aca1b0c0e908120d82189c7c506250c6e36182df0635160e2c1860a8d9703ac17a46c7843651aa178c37f05e2118a35cc6ff16651a96380831286831c641a088bb0a5119369c7934c8c531b2c06443e786ee0f9c231462392de32d2310c69b04961a7a30fc15502b63a3230ec4e3106a13c230cc4a7099613e22c3d1b10566139494945558ed613643588295264a19ec41885fb2472145497c4505a1820acc86f44ad875e2d121f6c5410f7e1512145c4bd09f105a68b191be828b00f4a1d409189c6161a02ec169028a017495d80d7083e05447f78039027654d47038e0b187630e40488e010112381426991990a36154c2aa92d127ca1d1c6fe828b0bd63602048c3ed0a0a3812045d367287501760b48151028a3fbc0af80a1027618644ff8e091a06340408684ad0baa02440f481f104a210ac229844f0836407402e808b008e401413e8baf295d18660b481451c9637fa2e7c9852632546a0cec5cf099a50fa0b4c19d028a05a480846179866310c28a88a682d351040b446018e3e12220b4c15f028a05a40ce903302a23fbc01c85d50c0240ec304c4cf287d180667a902b203a49d4a1d45e384fa110a134d43b2272452a0b4c15f033a051481980a102a23fbc0b486b304d2022467a902a8b1b1754a1f416982a205147f7815f033a40cc2c68169205516360a881451fde057c0ce9033011254dc81d441f82be051480941eb84fa0f3a0cec145033a057c809419d82a205147f7803902ba04ec0ce858d21a6)) (q (ReplayFast.packedGroup 6 0x210e43180912a7e1e24322811d25761a9c19a88430c724e9441c85510f561f9c0138b8b1c6617e42f988d78dde1d847cd4843866a00ec46b89091b9a375c451881322511e2624c88631086024495d8aa504e21e244c14aa58c8a047435382591ce6138c029803527421ff489b80bd143f0abc3f348438122210c95d827104b2260e492883890c72cfc04848438c8a0474a4786a7107200843d585e503260cd412c884329ca287a421d21924351f9e41c80270c724e9426c92dd0d3a1e5430781090ddd1eae41c8029004e18e49d284d90cea1dc43b08abd0ddd0ff602980bb044f061440a4091a57602447118091044e424215dc8af1016503a113c0911d82024495d82bb044e1eac13887e704b651f454886a307f91f9e322811d1a6e1da23d5c2270576024424c9355055e1eac27988af10164d947d047ab8f06191408e85a70ed2263c90982628ed31bac84b422781220aec11343fd893218e479f8f4709aa48a48a488af191e3c52113c2270932523c31c86a7274a00c4322811d07fa138c9918645023a1bac82490ad0b7e16949ba8327029a4002113c331055e1e3ca4786390d4e4e94322811d07fa069c40b880b138a09e411343fd8dd63cfa15dc09105750c5e5528f3c857712549078fa0844f1f9c08241eb80a61254018923b07fa486a048d2bb012238dca72822701224aec0f5849904b209c415d8f5b247a2a1c24e8f688577089c0489355055e26b486241eb83d618e435393a50c8a0474a4786eb1ed107ae911805113063d42048c22725762d1415d831704e2191408e8397247e07ac24886010ed2095c0488a910d461bac72b41eb89c6191408e81eb18961da63758e3e872f00ec322811d18623754a57880d113a24243758dd8862f0aec11392bb062e235c31c86a7274a191408e86eb1c650c5e15d8b452576374a15dcb45044e0aeca72825909324aec1388a87062e2cbc24e8768862f096418b83971522169c2d286a31e6d0c5e01d8645023a3274794931f101a22748f586eb1eb10aee35382590932089c01d92bb0c720aec02993a124361ff413c9137034e0abc34e86132aa50aee1138b4505760c5c12c8b410ed312642df93751e3a2ee43b4880b030a22bc93c853fa4523dba18bc6390d4e4e94322811d062e169c29f43178c721a9c9d28645023a0c5c29fc6eb1e590c5e3538259093200ec31c931f02b24ce4406880b095e200445788cd080248a43a3800d00a20c5c26a85d90cea09e494543179ede16f43c789b127564ef43d587d48577096424c8227168a00ec8f585ef2446483c450889d24a214fc0068859116204ec0ac816304f2082c91483171e4e3c24421876d1ead03f607e886305752d1611392bb168a523c9aa82af135a38ba3b4c14d0a961da25a2c2590932089c95d948f04e22d2424c9355055e26b4860920f1f65089e76882272576365c24c8259291e09c45a28ecd169312745434b45a41a169c9098eae844f4aec1138d97093209641388a8729ca2a443518e810b4a483424e8e78844f365c5a08b45006a089c7394b45a9ca39e25a0c6390d4e4e94322811d0dd726f424e801900421baa1cbd4af072e273a59fc09d107112a6254937e91b7010c2f788da8f7b1ef48d34b2589262c949d98f14964b124c09f940f24a22c9440585ef115e4d247a34b33807a3c947f789091146204ca5791291e520cd4795487189b218e43bb88709663054c5a848ed92b62962465d1a711da232a389c50d0e2521c601e84e3092621c4a9894d0965f124c9078f07247a3c0a438c03d10e1235e24984e3007a235a3f0c601081e1a8c2eb89970fc21f72101c2031d011e5e18c815d0f2d2c9e0c089ff12412c964b38ab10bca09e43784b238c721f9c2644b21a7c2210a58fc163029a3c6a58dc29f2a052c563398b0f8e6a27f23cbc79701c52c3678c8f5b1e0e149c85f4b0b95d204e23ded1510f792c1e01c91d6960b06944f5490f8782243a57cc43b0b52073a576c9bb263e3fba574c91525b92b960b8924a95bf135431c91e70cf219f43518ade86730ce434e4ae39e7e3c0c68d8dd08f53480c44f915b104e226489a850d00821ea492d8f1e9503433c4ad8f9520c919be2fc866f065a2a0454a4adf8e6a1df2540ca81075e2a0a56bcad71c692b762f78ad495b709ec8474ad784b6096484c478984b61e22320d2cb0c821bd256ac037259e11da42dc50d10b52b467e190f71a364192566c28d21a12b065608de8958b37b40b18df295834d9471b4aaf955e38ba55cc63d12852ade5048e38955f0a047184aa5a8fa42fa551c51708fd2a7e787815f1ee52a4e0b18b26951f0a048664a8d8a9a3d4a377c6ef0dd12a2614f942694ff18e4351869a8e3716f438d85430e4e4a0252ec29f14b929ee90e852b23fd29e68f8879505e5259e26c86a312cd29de2f2922e94eb00749fe49738c7a25ca3bac2bb0eea063a539c5d725f529be2eb81f094bb1a8ca144a53830a152c4a641eb807607aa525c107033e4e5a521c01d24b128a618c815d01c1289689b9140943f0a1c7a54a1d8b4e056419343318c720cc2048c27d007616940484a09850a0f3a501c283219925ee0b6855709b627d42c5865f12f64962500c01d257127de0b291e293e3480c7de49ef9e7e480c78149ed82ca46d24f1cfe926f637da4f0c4db1171276e31f89428b9f) (q (ReplayFast.packedGroup 6 0x3cfc019832a8417082c824885b1f1d082e6708ae280eb137431c809b05461a9c2ec8773277a245a021c20b00ea0e8c048855f2576010c7328e51241a462c2d584e31c36484c6ed4043a576024403a83a30416100413884dd24b6157c02194cf003200bc0c9847b1c7e37bc72b8e051bb2095c2d281492312385c0b885bf167911ee2f794d1197a138c2d28de080874aec04880750c8a04741d1820b08020a8c26e8639013613242ac83c10abe019c3c1899523f6064c1fb860d0c1e010c3748773267e179427988b50fd2095c31644018c8a047415184dd0c72026c264854924b6157c3538ae5291e17643a38773122e183c34e869b055e16442cb848f0912006402884910a0204ec2008e651c12386c6ed85ab030e2dba200c3f70af223144649137113a4f5c6ab8dd887ef169c1e6420b80ea082c1d1c3a30121034e26e8639013613242ac86a723f24e94069420b812201d410594cf0032489486d420b806a024426e8639013613242a4925b00ea157c15183f70802533c00c819304b251fc9128f6f1eb23c2c78e85a5129e48a40a4800d115e22c44ec8853100215dc2bc85190e8e036c99f85e504151006048807509ba18e404d84c90ab20f041518645023a1e0c8fd860f0dd21dcc370867a87ef137431c809b099215641e0855f0546191408e86a7291e47e42ec93a50bca1dcc374860f0d3a0abc9de848900a2124412c840115aa1ff4400913711624f5c29f43a3809a533a1cbd34901f65032198c499138501d623d839700ea191408e86390e3e1baa08bc6a3066101d646c92bb072e01d423d809109ba496c1fb8271013645542ac83c10a92191408e86390e3e0e7471b8571022e0e8c2df86292632181c24884892a1e151430787010dd1181e13d8257111a38f21d1c3f708ce0e8c2498e32874709ec12b8a83111a2a1472b83a30fc5045e7008dd5022e053e865814f117511ee4d592bb072e01d423d8e370c8a04742ed92bb23f618348b18491008609ec12b888d11b6395a2edc6a30bb5010ea1692bb1c7e384c02185ef0b4e32f223dd42d1c9238542d3920d1356391a1ccc915298a0e621fbcdd7247e391a08bc4931c7d01d61cb87190c8a047431c871f0dd64aec048809b09ba45541cb854f0e3211ec351825904e218e438f83c10c8a047446c811707ee01d43be91e50dfa150c398841982fa02ca03ac091072e153c38c847b0d464aec04d84dd22aa09641fb8271022e23641ce86390e3e156401a8645023a106433e85e5239e18a498c950f0a86124439086ff0c0e4ef402880752462201208bc39d0b7e164c0be8c77150629b45278539022e28fa398d3190c5306943cc859e8833119c5418a95150a2a2c3d783a921ad0cc631c93a5013613748aa855907820cc43c7869b0c42183c16686e908321d9c3eb86ff1f9515c619888d324f10fde13c83f70ae10b2e16587830c261a4431447198dc211ea242cb39166e2d0c59a83a5090a1cc2370c06726aa1a44247447ba5760e5c23d45f98cf23b64418447b84e211ea2edc0910136137431c878f14fe183c48787671f961bfc9ed457184f2436c24c94e51ede3d644468f608a9f024404d84dd0aba455223dc259152108065678a8b04022c5a1fbc5ef0a9d07ae04d86390d4e4e9426e829b03d645521cbc091013613748aa8645023a18e435393a5053607ae41887350cf21c14591877c812307ac048908e862f014424742a5942645520f5c39703d6024495d82a5066a2b5c138898281533e9405442a583d6024495d90cf050e0a9456b82710f110a960f583170c721a9c9d282d903fe17e20f5c397257607ac138809115ae0c5c23d82a521c618e4492857104fa29f4808814d149e0fdc2ed8049135a0abc9dd86ea8bb7135431c93a50cea35645fe45719a9a35cc375447b862e135492d42a583d64aec138809115ae2bcc1528a7c862f024418b90d883d702440f58ece872f024476741eb81224aec71a8091062e18e435393a505b207fc0f58279050e433c86c84d523f223fc2b892c92532009c010848b08f6141a0f5c091062e18e435393a505b207fca4786eb04b200ec16c81ff0d4e3d9c8868053138a2024406880f100221348ad93a1040e124407c81eb22220e5c814814d0a96176ca8785bf0a1215142bd85770e0221cc1c183870f5e2e222edd10d20e201f438c81870f7e221c42a90cf0e8e17944834397977641c407d8fd0862f024476783172576024471a4317862e02448f588a3102652bc86143178122523c90a8f4e83d7122c03484890c1e18e42de89b10dc225a493c85590fc206ca048c3971d820e5c95d8e23072e0244322811d2576176c13881eb1072249412d93dd0ed107ae95d8091072e176c138953f167e07ac18b8871164a54d45994317862e0a0484441eb83d63cec12d89828bb7191408e86390d4e0cd49d285db0f5617e483d47ab8c721a9c9d28645023a271440491370bf2176c322811d291e1a9c79f8a1f034d176ea4783350d4e1264a9f84d90c7211bc3d582790bb247e43b885e50c0e208c92885db11321a7489b82af034e3c540a58f3c8f57191408e86a709322714406889d104617943d5478990720a944c445f9866a1a9c31c88390aa21eac3f380270bf217cc5c588d6872f1e246cb8397092202444a58838872f1e2495d886310860e5c472827d1c5d) (ReplayFast.packedGroup 6 0x46ac46c871e80c3010c03081170c721a8c0688723024a08740ca89a7030108763dc845d0c4209d20caca6f0e45049639181170d4603440218639032a175c09281d512be1ee4225926b0ae104960c0809f0c72010c0f78125099219cc11781f585de153a0cac723022e1a8c06886390e4a07c40f487b90c421a7c90988d2822f010c03080430d4619dc31c867509aa4eac9d280d10e461c9408b821b043a1b7c395819503020bc41a781f485e324b418a41958c7219140f8810b05e1045e392872300861a8c31c93a5022e06040ca81d50896117438292630a9e0bbc53a88d92359065631c86a3274a010c0f787df084a065439388d90e0a0d7a29fd26b09150c563ef87d503aa245409c8ce9062a265a08bc72501a21c8c35186390cea13549d593a50c8a07c4225845d021614fc2a787bb0a69042e08581168e4b175c391c6a30c3d1c7e3ed87df0f22273238cc01d1c411c1e02187050c724e9404f81f70e0e1c2458a89cb2a191c1e021822f0ce6496a382c6450f6604743db8c7f18a233349c18d9887670ecc86746ff803600a411840ff8c724e943b3875d14260e6407f46e78d3e0e5416646d3826604dc8d788d315d11a76a36813305e229d216fc72f05bd1a6e1988e5f2221045e08e87b718a233e466690cf022e36622c3caf50b0e2b0c57841f3860e07ca1b7ca5714ce29a41b78a588cdf1564247868f0b410c1e1838ed68c5b156c7cd40a7876613cc457880b014e36f4771847b1ced181e347848e8bf31e0c38f45db8c4a299a1d5c5db07564fea2edcac7076e2b622ecc425274a54341ca83988aef14f424545718c42157e5d1869e846719d433b84c1042d07d61a381f5048608ca2a7c82f152114fe06289848a6b1884166869e8a031a642474239a01608e41d483bb158d121e243854484871b7c1218274883b112c85d841d25b9109621484250d3d0bc69d282f108ba265c121c225048512b638391b6890b3bd488f8fe124924442215c1d5060510065098132876712642498e46874700a4116439787662d342568b4681a303444ff8181072d078e33b822f12be0c0a048c043052a0242068c6390d4e4e9416c81ff00860a540fb925b0aba0e8c0cd80d10bf6078c37d87950b410b1697e8e9902c23bea0f1c19b0aba027c9d281332a1a24541cc8ba9072a078c069c2150605034631c86a7274a0b1406980d08747060c2e683978d4e2992105c20b178620d45f683ab17e10cc624c84931cad034e14a86a7068a034c29a82230ced034614a8677265a257c0688302842b09949318214858b033431c86a7274a0a5433b932d045e0344162819916150346aa888970dcd033631c86a7274a0a5400e802b019a0344116823528ca0994aa882c10e45034e35382c501a5082e2158bf91785034e96e841d05f5024635382c525ba107417f404381221d0c02140758bde1ef2021d2bb008638d403a80d3008602442af90b31f5242bc04d84dd22aa15244ca904b02aa16a436983a32151034e04880750086082ca67804d01a5082e0218d5900ea1e0c04882a3013613748aa83c10ab247ec30786e90ee61b8441841eb95a243f20a7c4972405045e24b852680eb010c8478091013613748aa854f073a045c03a91dd22f6010c86792bb15ae09c43374117a576045c03a804315ae436424b8f4f00a62b7208bd42d008601d46ac854f25762b5c138817d10d2176c54084671671034e86c88a71e9d01d6021908f01220b640ff948f09ba0a6c8fc85d90e0a1a9c04d80430c72034c572925b0746243c03a860f09121244453902920e21fc47e840d381220b640ff81ea80eb010c04884dd1ece3dc47868f2f092e1ea2021c091013620e4048811700864aec0a780751c5237446f384e3299e01344678e2480eb053c0218091022e157c95d849900ea533c017804d01a649bc7a0838d2155034e24c80d30802227445887a309de138c7a340d3880212644f7920306563e8a03ac09b09ba45542a482a30c8a047457291f90bb2034c03a85e50e8e496c00c95430276082c7a08fab209a1fc4802414f8086024408b855f09ba4aec0338995029e38a46f383f724b60e8c6fe8e2503264aa20a7c091022e2654a4780430abe4aec24c814f24de3eac85c83972099053e322809100860474a478117132a12642af8783013613748aa82a30c7214fc27988b524b60f041d185590fd247ec422860d0c1e096c31686e90bca1dcc33e411780864aec71180432122010c24c83310122026c26e91550c8a04740f58549022e053c12d809b09ba4554322811d03d615641e086390e3e12142008037071a3ce20a7d25b0c8a047469b8b23029d045e24c809b09ba455492d85490c8a047431c82790e3e045c0a7825b0dd61264280888d1e8e11ec85645019e7a428423dc0370655053e85f8f3b029e3ff2198c0432576388c322811d0bb6024404d84dd22aa50b43c181eb0ab20f040218331090a11ec84844858136013494c8ade88f7010c048942d0c8a04742ed853f0c72137404d83c122aa496c0f592bb04e20e7419885f90932119c3c185590d0247ec30786910d1e0b2c37480c70b261c940be850129ba096c017848508f6070a29fc5a50b4e414a280d097217e3ff42938fa28663424413c84992112096c1989047111a414a198c5a712b60cc223dccc30a1a3e82200cfa7212e)))) (q (q (ReplayFast.packedGroup 6 0x1914083810b0cda15cc077839c8217043c1d980a70f3a29942e68aef15a62cac57f86f706c607f418d85d71639041e02180d10e0a04a431c93a5003e17ec0fb81070cda042a083cb2d008607ec32280a70f3a041a096c0f1025a04bc1de83b115b104be54d83a7153904b652b8a51074a2962078c0f1217d045e395837f0485043e1dc811714b20edc52a40a7a17e029ca5d80f195de2aa41708a908057027431c93a50bf607dc50981970ea615cca368133122a03c400e802b025a0bbc4bf8bd50fae043c1838b4a825b08b41c3837f17aa1f5c08783070c5e435a094c639274a010c00f85fb0bfa17940fb864504f219c4061810b81de042a083caef15c22b4c16f8b2a81df027c15240c3823a1edc63f8c51092e48ea02fc79f14d5007e95d80c301de199c31c801f2292060200fc0ef01a2017c09280c30cce007c33480430e6a27f49ad8607021a4604083812913fe296453387a714d504a606180ef0cce496a083d0d7058a296452a83b714a103be02f863901a2010c382872b048603bc0c18181033616fc8bc40ef8216017c31c80d100861c14395824306f2030c92d84bd0ce61c6492c40c38186034400f805f021a460409280430c7203bc0c081070252245409384c90b0e19ac09683790442077c13a412da1ae0c1c08bca9d2a422ab2083c0ef0302060c06180d100be1cac36f80430e0a18e42fc8195267e066c09c801d005608d41bc82252a7103be06180d1003e017c0869181024a010c32281070b0e245407789ff11da0dba083d0d7058a041c52c8a6904360eec52a40ef81de1cda086c8d91259041e86b82c501ff296453483bf14a103be39586df008618e42fc80ef267e04dc00e802b046a23645a740efa30219ac10d9155047204b42cb90d7042224b42c340c3808618e402f80d10e0a1cac1218379070e0d1c00f9181014e08e448a869f17aa0b341628067018607740918a64814f435c030cb2b16521eb4577405f81a2049400f804300c203bc0538117020e03fc50b81d90df228d41aa841700be04bc53a813081ff010c00f80a701a2018407780ff030207840e9810d267e272c09c89150769045e177853d0a7d043607f8181032a018207fc04301a2007c03080ef01fe4cfc11789cb05de502491989fe81ff029c02180d1003e018407781b50c8a19ac08689ff01fe07b429d892106de0e748aa40ff83b629645348a6101fe1ebc86b410d80c2029c02180d1003e03bc08681ed0a7614e4244868f0b0e435c16287ca821b0184335809f22aa18e406880430bf2029c00f80ef0e0a0664096810d06f6498c10b410d8086034400f806101de029c935857703e5029e0308043021a029c334930e814f043402180d1003e018407780a70302075408b933f045e272c1ea8138822f01840f280a7821a010c068801f00c203bc0fa890b03d2168c08b89ff164e08741178a5504f219ac8aa839d14ae0eb453d80a6843b0bbc09741178aba045a0fac04301a2007c03080ef0836118c1c181f3833604be4ff9408821b010c00f8061021a060404f8107025e07d499f822f139604e417789150b0e010c11782ef003e03440f941f580c204340f2c181032b18e43359148814f433c05390be825f010c00f8061030203440cd80ee821b010c00f8061021a041c092c09f164d04360688043003e018407781f103ce043417794090b2a161c087c2c521ad043602180d1003e018407781f10dc2079c38281f7045e49ac3358337021a27fc04f91550916284c29585370e21043613c80d10b46010c52c8a6901fe433c85f916b014d03be23385cd030629645278a631242256c077810714d20eec52a82ef0bb5041e3348667161e08ba07fc9210c720ea41df8a5714a204bc33584c881df42fc12d8e1480c3007c068861f00c203bc50b81d903ca0e0420e8a3481df018431c93a500861c140fb80ef0302027c0838c0501fd041e02186390cea12f4030861f01de074c0c08107021e03c409c81f514e903c61cc873f072a188436b40ef80c2187c07781ed0a76153a077c0610c3e010c382863901e2043c077406181a2007c30f804300c204340c081d5024a0f6c38341258d4218e433a8677097a04941f383770839049653a926b02720e6439f84170abd0436030810d0626153a086c06101a2007c02186390cea12f4086810b022f04cc09a83d514e9043621284630706153a077d3a5084a23641af4061803e187c31c93a5008607dc030818101de066c382810d013e1c244fe8b1514261ce44e58138821b010c030818101de1c1404f8639274a07dc07fc22f0ce6455450986fd0a9d03be0fa80430c7219d425e80610302034430f8a7524d6066c4858139091e0e6439f86130dcd018630f81f10b7e187a00fc01f00c21a8c086861e803f018435180d10c72007c22d83850e560d3c121401f8086034435180610c3e18e49d280ff03b2112c22e890b0e0a498c00f87b90a69007e02186a30c3e112c0ec8a170c724eac08b823301de007a08bc0430cee18e4382869d021727fc53240ff80861a8c030861f0c724e940fb80ff030207840e9809f0e0a042c3b38c05142608bc33984c882171a8c9d587df0fb60bbc3c8878b14ea335207fc0430d4601840fb863902161d9c491822f0ce61c1407f8b27121d042e32286a300c2187c31c93a5275619d426a810b0bae) (ReplayFast.packedGroup 6 0x1f6079802524b6010c00f829f17ee00ac38280cf00fa034c4ab86610086034c31c80d10992029c0958927125e0d4c4f590cb11a61fb2079c01f00860704021801f053e00945fb802b0c721c14067807d01cf17e402180d1160a029a069c7830c8101f602181f700f9033e02181f70c720d2c1a383450c8201f433080cf01a3156437940cf899204ac493892f059a1fb4865407d8bf618e402fc93b121d0096015801f008612f40128a5d00fa017c0668469083627aa066c37f1635017e03e80250086007c26e8705135212f414f805f0cce033405389eb035a10840bd83fe819b0d241a2832126b6123c348868f26aa2ea4aae81b280bf137403e80430e0a26a425e863911b2166c2128181097a010c00f802b004a0a7c2cc8a5d01220c849ad850100be041c865407d8086007c01284dd0e0a26a425e807d160a0334053d263014d0336021829f06424d6c053c6070b3102461b2810d045d01f6021801f004a297401584dd0e0a26a425e829f0cee1dcc09388d90b3618a42cc819f06be2c6c190844f08b64d6c247869900be432c0488af117ca2aaa02fcb1916521ec457740258086007c01584dd0e0a26a426a84bd09820a7c31c85e50cc6017c0668745022e23642cd89b10b32029c3ca80f128ca141c2848025092205049cd82cd01de432c58c807d08e6227445880cf24a208a40f585ab27623ca2067ce8b1d623b743e68eda819b137433686630086007c38289a9097a130414f863911b2166c2cc84250f2a48b4053c321043208ac8ec4025891655242c08019004a33b202fc043003e00ac26e8705135212f402f879911b2166c0cf835f089e007c021802b09ba1c1402f879913521e5446c84bd0b36067c1af832126ea19b414f8fec8123292456980e71621017e33184bd0c7218845d4869f25d2234a015c01f008607dc31c82d90d4e07fc9d2805f0056024447f91f728ca17ec2ac890f004e0084053409180860b640ff805f005618e435393a5003e0a7c0fb84bd019a19dc08f87730ec61ba446c809124c60d7c39980cf0a0d0336260804305b207fc02f802b0c721a9c9d2801f0cda16fc04880cd089a498caa487330a7223641af80d10f2a1654a3280cf01ed034622686390d4e4e9446c835f0cda12f402f85a101e606a4283946501a218b2066c6a705b207fc021829f0606034c1118403019a05ea02fc6390d4e4e9404d84dd22aa0f0437a91f68057007c09b86390d4e4e9416c81ff008607dc02f925b11fe47dc5e094650bf600ac2ac890f084a16640108501047e048c49a8453033e554480441378d4e11543b691a480bf010c00f82d903fe017c04884bd0c721a9c9d28137023e23642cd818186be06a40a041378086007c16c81ff0122130431c86a7274a0a7c09b844d030206543ca86fb042a54e434c82fc832b4e9431095011751060602186a7003e0b640ff805f028302140bd8a64826f010c16c81ff012212f426086390d4e4e9414f830301a65544079859a80bf12f431c86a7274a017c08f88d90b3618a44b2405f8c721a9c9d2829f0cda017c3a6950707261bea02fc4bd0b32114c3cc879500be0e7c11183ff0856166a098c037008200f46d840c38c025522047c08f0fee030a097c63900860a7c33e8bf70992006c014809b046a048c1fa8920825b012ca67412b803600a425288aa81a718e435393a505b207fc021829f0122034a094c4bd139628b4053412786ca22f41174125810a5022091c70d1d5a01747c640ef952203bc554410795522bbc16e8abe81df0b6c55f40d187b2021453240a78e66141a02fc45307f6108c39f84531641007e02191852576007a015c5fb03ee18e41eb890e803f010c00f85fb01a207dc31c802b00921a8c33286630cc217e4077818113fe029c35c918112fe04948aa839d072e42fc86b814114d2299c349805e814f007c01586610cc61994351810705de286c09280a703e2079c2c99154820f27fc00f802b0cc2198c33286a301a219140929155073a082c85f90d714b2294421d82e106de52ec52740ff924e072449282db1251030ea5d893c814f37ec07f8a6914b20fbc533402b8086007c2fd80d103ee18e49d2802b0186029c3a28705030606044bf811703aa03c448581072a19043e5568a99075e2a6a053c02b0c724e94021801f0bf607dc38281250302284c2b980a7021e049c5778ae107522caa087c0d10086007c08781251422019c2fd8329068a0d1c50d82ef03ee18e49d28705005606045098183020e019c31c81390672075c243410f814e007c0688125008607dc31c93a50e0a17ec0158181142615cc061820b0246049c48585d9020d042e1988484820f245429a40a7808607dc00f85fb0c724e940688705005606040928a130ae6030c053810b0fb61e2c08786fb020d043e0fe87dc8217175c0c14107808618e49d287db0f161bb2061c02b0c724e94021801f0bf617f42f281f70c8a09e433880c301de0602015c0430252007c2fd802b12fe18e40688705022e03c49d281f714ca17344ff819b080103c600e8d1e8057049402187050c72007c2fd81f7005619b448b402b803e041c50d80430456088c06881250e0a04a4418810b01e203fc2e681e713fe00ac09586d28217007c083804304460344094812c820f034409280430e0a04a431c93a5003e17ec2fe81f703f6)) (q (ReplayFast.packedGroup 6 0x49e47ec421da6ca202c457821d2b0e376210ec21d26c9085e10b8221044a3f5a110c2170442089616382238356031a110d365101622bc407884d0b4e395489e8185093248a45e29118842f158c0da80930b4e0a440bd82171bde087e990821d901621fa10bd365101a203c412915b042e0b1c64b8219a6ca203c4268881227a381210bc0391caa40bc07d80cb110e285406e874728cd01fe76681ff00fe086410b84e120b238cc7db90dd201e2ee431a854b129a2044405818511de22bc2df94ed09224cea10bc291042e0874a478fd6843b087483a8fef00ce0b1c2a59277129908763c192e7043740bc529890a8433416497182179c663edc7a6821589c60846a56936480ff01fc10a821102be3eda10ac4e70036395483a8fd726ca4b8c40591df1ed901fe2b1807f037e0846719820b861a279a0dfc4e70036437a090c0cb0082152c0a188cb234e472c0df9190805b048401641c9825207220fec631079e07de2708f5e83eb0c640ae80dc814b0a1409480a483e71f1ca4b41eb8d82006c35f40f1886603c20f3c5e919790796a1b91a68203061496140e38a96032c8ed91770af6037c07183c506ce220c3a4810083c317a438941df8336059c0f641db8bd21bc2092c5e9024904a6094881083b3130c8e041a19216308c0d041d7892a53ea0e9c0391bdd04a6477812883930a1497241c1806e0e320d4cd6b1d2d066631a8864832f01e40cac0fb1f6d0606917826f0ae905062f592d681df06641c880ee826f1a5c2474135887e44ba097c5e924e104b624e94f282570acc8c641298c6a0acc27282e3071e186c34240298052223a092c03d050a356ca1d41238f02182c8cd411789ca1782085c0370215043601e887482171254a684109a6be041e40588af2a4903fe00d8ed481ef230c21c887c81e30a0474393d881df059c09a40e782624d8a069c56307ed034602482ca819f536c56240cd8b920c72058c1a31121029e38e84ac812313645024025869e0092047c4d9021101f62e9883e80c3027c126405f8dd62432023c5bf0fe5010e2498d8c80571384682402986da0d82013c097043d00961ac872c803f0d2c1ad827480374aec32282a90056007c41c807d00420cdc014801b004e010c0fb863900be0094515862d0dde17ec4b3856d08ce4b5423140259072008419b84d90c720a7c5448bf7008e54d403080248057007c26c81090056007c41c8043011e017c0108337004e54fc0fb86390dde18b40ee88148057010c00f883900fa023c02f84d90ac618e432283a1053e2a245fb802a811f012449d405f803e20e40108337004e010c0fb877100bd01f600f883900420cdc01384d9008607dc16c91f7178207fc2fd805f8ec21bba012c63900be119c54485fb053e30043bb81f71fe60094ab780b101fd01863b2872b06fe089417b405f89b218e43538295066a47dc9d28745156217ec2328265004900ae0fd80ef127e24bc047822312561bdc1b1831a804b07dc1a183771fe655bc00d83a2803f4aec021801f053e07dc31c802b004a017c52e809100c219e433e80490ee61d8c05380cd00f9029e073855911b2132413a86fe80fb18e4021829f0cfa1d8c3b986790092496c0fb834b06421ba49ad85590cde132409785950b590186021801f00be29740158061019a01f4056846880c3010c00f802b09ba1c1414f805f14ba024401281f70c72018405380cf0cce01f446c8275045e28b419183370dd218b41c983dd0249033e31c93a50cee1dcc1be40a7853e236413a812880c3137425e8043003e017c14f832126b60184333807d091e1a3c79885a080c3017c021801f053e0c849ad834b09ba1c1401281f70cee1dcc3b186e9091614aca1985bf0281017e012802b0086007c14f806117ee029c382805f008e198406785bf049e11a41ab841b01a21682067c29f17ee18e41a5844f06fe0344264887701fd017e00f802b00c2029c0218705053e2fdc2fd85fd004a07dc31c80cf10e6017c33080d3092216fc46c827501de45542c880d10b0e34b46468da31b2a12a46d540ef924e24bc492808f05c2432a069c639008607dc00f829f005617ec0308bf7014e1c14067887300be19842fe85e50c020344264893d12621fdc08540cf81a60a7c5fb863906960d1c1a2832101a2132400d8029124e24bc166822d0fda24b4865893d0fee198449d4061804a00ac31c84bd09ba198c0308745019e16fc23487c10209033e31c8043003e00ac38281170e8a009414f8321089e03c40a088e10b2a06ac29a40618cc6010c26e866d097a17ec06791c10086007c01587050c72041c46c8275053e21cc03090cb01ee03ba083c4250f32168207bc8d9274a0d7ca9c81af0d3214d2067c0cf01e71e3c25e8104819f137403e801f0cda010c14f832108060fec31c8663274a1c142fe8025019e51941c9817a819f05eca19852d0a56018434d8afe80fb16fc012c02b0086007c14f81f70c72009403e86790cfa01243b98763019e039e2fc86e8819f156426485990042181a03ec043003e0a7c0128bf70056029c382807d008e033c073846906ae106c06889ea81cf010c00f802b004a029c382807d008e033c31c80e6819f1984069925b053e18e41a5844f06fe25bc068859d09921a4c07f40478bf60a7c0fb8639022e19ec48783eb008e0e8a053c12d0085) (q (ReplayFast.packedGroup 6 0x846764812d03ee4bfc82a412d825a1a040da8ec904e63d22096c21109ce1aec0964211a2d602b20fbc4e303ed02b684494e51e9101fe6e291bd1b69017e03f80ad135607fc02f8211048638ea10ac5f70bfe1582108c20b1b72374c27185631c2209d49e0420b83fe047e10a82ca81fb169c07e8c3f093a12242ad822c80bf084402f40fd8b46034c4c58105093a12243c6822c80bf07fc6dc805f041603f4152811f0b4e384208fc56307e2138419384f1000e22b408f8dcd1b0a377208fcdff0c3a384207ec55d0d020a9412e85a30b4e034c4c58e1d178a13144de80fd035a383c08f926284eb202c560425d89c2518c6f4424f80a249a205dc0511379017e10585630b9a060c05d84e100be093c4cc8e15261a37b2127ce1d261a37d202fca650d62034ca318c3700bd02ee2b185cd030636d42d38a6114ca36f4616856300be37143a88a690f8e1dfa02fc4d500bd00b624e802c815b01fc05689ab017508662708326842f27ec24740bb8176084624e912f0d0203f2105c681059507e646f864e81fb127412789bc81770b3405d81f90ac603f42a3820a81fb02ec16681f90062138407e8993143a415a07ec0bb059a03f40fcc4e103f239bc73b82111cfa09d448f42119cee39bc0ad8563093a48740c18e6d1ce203ec97041f983f2191434085631d961d4424e89bd091201ac30a89e90b9a060c53441f99da6127412e41b7893a2a8a07ec49d0422086486940bb859a03f40db80bb1cde319c1d08c6303f102ee27080531d5e528c45a88ad11de44dc05d81850c6a1914270868109ce1274a76821729e506de2708031143a3c9c2708031143a344468681b681fb0b341d080fd053e318c6338e6f03f307e4736429f893a097434084e71d76169c24c8aff15f6085e2de86b681fb0b3401884e101fa2874a5288af28e63c0207ec49d0062138450e829f0062349c6918499294a51fc21e80fd042d0b3634081ff059712744de85bf0912180400c806b23fa185424086dd097a166c2cc81a50f36552498c89a4858b307416b425da43a0972152c4d5093a0a9214fc49d04234874270821104df53947d04221953e279a0fcc0fb04660882056c07f135602b2016c41100ce027426b804d2a22507405781f9005a242a0dcc4991151032626b87350b06307ca0940ad80fe09bc05680c903720a7c76a42a9897a4e32152c60100bd0a7e0da82738062014c271849923924e7445788ad087a51fc405913704a62ee405d841301d21dd212ed4e51d8106e605681ff09c6014c24c84ef115a44dc05d81850b7e490c0dc40c980fe02b413781ff04ba09cc7bb84d5019109ce273801b195a06e212ec25d1cfe12644368f45009e12744de84891e2201ac8fe936517f61202101c7470e96080a12ec1ff042b127430081b9893a103c2df84890c52183c98c8a792a1d03f675d803100a6138c2b1815f07e6497452d85a3030a2efc0bd40ad84de09cc0568d6301fa3af469481b78062014c2718499239251ec21e88af115a202c89b9365228103f627192ff1da902b61378273042a02b40db803100a6138c24c91c9273a51ec456843d04ba094c89b80bb082603a407e41b789c64bfa056ceaf03fe1264a7293051d8206142d3804f053e06dc0dc8499093a2bec5238ae70a5e0e0423f80ad01850a7e2b18499093a53cc52d84890d1e16842ae817a842b08540198499087a03ec757427384de09ca13ac28d1ce509ce793821f1ce509be0ff824304cb12744de912f049f1224126c06b23f9090e24e823f8c0208d624e941d225e135c04d8489078232a2116d12f195250720e1cf3300363cd2064ccb100bd018626b849d225e507430085ff0a2e018203fce33019201fc0ff81c30c9608b47a6823509c222e425e8053201e3edc2df859b030a474a11ad4e5211908b60b2924b045a43740b289f709c23d3484690cd00a60b5414488dd12a609cc89b88b521c202eca2c845f278908b6a38801d2a0d070e064822d046a070c82c422b8536137420c41c38b4e070c11f890b030a08ac7db423f8b4e3e1448580fb030a073442688b3059108d682c80c9045a3d3430e900e84670b2445888010a3108b6116823180ce0c12116cf4d20b2126416488b110020c047db422182aa0882064c0c91c6508a6128915e8437139c11440c98192086c03f80c9045a3d3482c8fb7093213d2116c0c921be2eec7a6822d211a0a4c45c8e9d097e04ec80790cd0a9612649ce88bb055e26cc870422da48e4232115ca0d227908a600d90dc8127523c9aa951723f618144fd823080ff3b34719807f01260876846821ba9ca3d32049c0c90436024c064421b859222bc4058bb920b24b8c807421982c6082a10bca2511590326a4790de80ff3b3403f80c91c662a4c4f3880b115e47247a640c980fe222c0648a930415032610b85a7043637bc72a8067058e03240c281ab0431086e10f8217a91e3f5c83a92e30435024e27092fe80ff0e840fd856300fe06d4049821718fa31e46df8e8f043a3bb4110c0fb0b4e0b2424c88af116222dc03d8801109e4aac9278079227a0744287800b00ae015412e8409228a1f2210ec0fb0066169c10e955b1cf108762d382c7018e06145e489f92279085e03f821709c2087497f8dee843b138498642178ac606d40498217043a3f5c7858def09c64e44018818511ce) (ReplayFast.packedGroup 6 0x50b424a8163210642dc7f280fb15761462076c0d9291e03b20dccfbf10564182076c0ed010a036401681ff037208c40f3809380960a4c04941e7892a079c01b84950bd211dc44e88b1179241820f3c46d096e40947fd41b9805a523487640ed81da036606c81e70372139c00d8f52837307fc016808501b206e40f3821109ce006c24a827513ee491c45c84bd0b7e470412e8d8913a109d6273801b006e125423793e908ee22744588bbb24520974355812e84bb26844cd8f128423084479341e78372139c06c801b010a00b410a825d09c612540f387cd1f79079e01b849503ce3e7212ec4e70036138c12e88b9097a16fc137c7f92546166a12ec03709c6125445381e71f5908568d0802c83730364042802d1ea206e427184e7003600dc24a91a121023f8c07d87f1263a4c5481d85a3043506e627184e7003646842df88a70ff206e485a418f89c600dc24a889d113622c496f81d681b30364042802d031e0852120c037092a079a10ac2151ea908be0b28520843b27642a5897d013108562708037092a08548c281e71f9e3c0a10ac4e1006e12540f394571e1d080e24a90850f9a3fa20c7c02d010a063c06c41e78a1a4d8a0dcc95d055222e20c7d1a1092a063c8c2954f13e1063e24a954f240609ba06cc02d010a03648759185031e3dd47e78f40831f229c84840d9a326138c2708f74810b139c016808501b2125400d948f002d0366042948f01b1049e01b849503cd03662738127005a021400d849501b2063c75d87cd1d29063e01680372a4608447374127810a00b406c84e7003612540938e7d09c62eec3fc8ea912ba061493c8efd0b4a4aa474a4127a32612c42718203287103662738085003600b401b8e7b2a463bda042c0d9005a049c042818f092a483c7df418fa85a00dc1188107820e2bb2042d0ed285a08c4042810882c73f3c8484127805a3b4409384951d5e1f34744412781b203b60ff864a81b300b406c80ed21da3d5424a8d63241e1b6427187f909c6070405a8cdd228103b606c802d092a3be40768ebd0f9a3a5a076c25f1cfe358c0da80531912125427781c1016a22bc3fc837104a6226c4ae93d701da03a441640d989c206e40168037092a11b40938095002e0164a928fcf2a52179c2f688af116a09049b1880b11de4d7c06c932326c2058c285856f0ad212ec31b828f10be217443c883d10c21c5438b833b067a0cfc0c78689257e0ae206cc4952a4a22bc405935f09c200dc9b18f51016a03647dd41279ce600b40dc82151da6125401b82952a9e11dc2f2805309c213bc0e080b50fd6049c456825106e2168c2de9137045e4afc9eb836501d20adc15a83410c4a2c4a10ac2150059086e0c28bbe842b3f3c7604127852a00dc24a94d126c6070405a85e50a12094407c822f0a861c0c0938727273e551a0dcc02d0372549ca468ef9285a3af4108d12d0e522f220dcc02d2a4e097c8c9405f80ce136c04d895903d21fbc247873b0c22190a016c05f005a430202fcc9100bd045e0ba922680bf017c01690c48193046c08b402d805a032471941b7851a2c1a064c02d00be324471b407f9b5e01fc6e340a789b6026c9a083c10b6618fc4a1839a805b017c064802d0422436c26d948f11720872030c04d09ae12740db912f0c020852016c0c900c2026c02f806726aa0afc01690db09b61fba030c0c900be07fc03090db014e046e0b6855701aa136c2d9914907c6262c95987d0814f029c08bc4db013615441ae881503d213244b784292a7206cc1ac9460814f136c04d85cb138e05cc00c85f503d2282c3f7848f0a2a18440534061809a09247a8811f022e018410d804d0492046c13a81b884370134124905c822f047c0268249022e420c7f281192079045e08f804d0492126408b905c837309247dd41a7806a00cc7d3411b806a00cc7d54117a67622b489b8117202503260d3948f0372069c02f80c91e9a0b2c10d8f4d21b6126408d85cb09c62cec229948a819306e40d3805f192203247a8829f20b903266488f5109ce006c8758031023609e45668453019106e602f825d1d99069e02f81ff0372069c86d90df0f060b54166c4d905990b562708067032647ec0f484ef0c1a1e1445a88ef0d0618d486e42cd813a15444b984c90c7616cc4a194250fa5069e0dc8ecd034e3d34165d059053f126414e41e98b66505a0d3c1b921be017c0dc90db1d9a172c0d381e905923c2c457880b13ce01740ae89f51ec107a62e5830d13ce04ec24c805309c200c499d843d115a03e489b926903d1069e24c8f4d267622b489b803109c20f3c13c84e728fe09440d382af053e114ca4582fb0ba21ada14fc4e1083e0f3a0dcc9ab037102fe8b184910ad602fa0dcc05f03710a7662393b0837306e46488f508373324412e81ff00a6047c82e81b91f7509d607d8499087909766488ed08453066c66540c989324e74114947e80bf017c0648e2e845b06ac2ae80c70b420abca2e40c98192017c86040c99356032210fc1eb0d1e1c9c3ec41f983f213ca096c69713f62702064c05f019204b4108c1ff0485032602f812d041645ec26b804d015e0324108829d015908462b1817c81930844096891d09ce1aec86390bf09ae0134057809b0ac607fc3a88b2b00c20322108c1ff054904b609682111d9208b410f8f28845b138c97f868104e5))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec24a93c880b3139c00d8047010a00b40ff805901d2036406440e989ce006c01b84950bea272428480ad83ee4d8a02cc4e70036011c042802d092a01640568ee120d6123486585ab01d207dc7af8c47280503a6273801b1afe07fc16640ad80b2011c2a884d9010a00b401b849503fe036482a8103099225cc31d80ad01d2432c2d587c5263a311c07d8e8a81d315442db94251316250a056ce751e0e12340a880ac81b3011c273801b03fe06a2056c10d21950166023855109b2139c00d8085005a12542dc9535217e01647708fc9091a0574a8985090b0a1d840f4933310290166023808500b213840b18f4880b3021402384e7048e006c9aa842702960b3a023c059010a00b427380470a9a02b488191a11eb502b6273854d006e125406c84e328ae41a43e68fc6808f02148628059008e02140168495015a03647d9929f20a9036679487cd1e0d02b626e80ad016b06ac8a48067026e031a056c495015a3fbc3e68f80815b019c26e84e70036125424780ad217e0a8c09680c7030a4a22056c4e7092a006c1d0852713aa05f49268fa280b302148628085005a016405685bf036a00dc24a846d09ce07fc46c8629016a025c271805301b2432c0f585a51232500c98e92bf115e22b445880e9113644dc185880108ea11dc9eb93a10a1217bc11d841306e20bd41a093190a860d945f740d989c6080493c40b58b7e18a446c84e70a9a00dc23781ff082a32740939457225a17a42d284b11142432c4a9878f24f2193c0cf874706be265c51740ad89ce15340fb8037092a4d8c28682931f8d0166023942d010a46140564047810a011c0168059010a3b2202cc49509ce016483380b5003615348818f5b0106359a05ad067220a02d414f8f5a816b019c18295250576407202cc037092a139c90780590a9a03ac0fb80d92646168c2de80b481d7139c2a6849508de03ac36c815924a61052075c68104e63ca206cc49503ee03649918d1480b31254907803709ce006c02c80d90b46041c254906b0432019c182849a81b3125490780eb01b2041e0fb93232806345c79488ad1162014c4da941e81b300dc24a84a901b241aa075c495241e00dc2d3906b1a2e138406c8f290fea4d7c2b7936281b34e6c08340b589ce1af40ef8aff198614dc29c850b1652292458880eb14320dd2023c08501b200b424a80471dba432c2d28bbb1d3e4aa47454047810a00b427381a3008e441400d9213220654bc7ad4047977640746bc8d75036a1254270933b115e22d4456880b11de44dc20280471eb602d48a081c0834716fc04280d9219606d4016849509ce483c2d281a30a9a077c34082b483bf139c35e8b18834716940168495241e0214273801b034607dca0188af10162ee45dd8f80834700b424a920f010a03d47e4414b849647ea07ac4e1267622d4477804681b303d406c80850b8a068c273801b00ce4d542cf848f0f26268a07ac0d9010a00b42e284e7003607dc24a814b08ae077c07a82a91eb63c646bb8f0685531254a45414b89ce006c5dd814b1eb639d47af8b1f0211052e5dd90bf092a052c5d595411d91052e76e901d0296550206cc02d09ce02142a681b5092a171406c845703be03d49d6849505521a0493c91c1030a152415a920f129a407215acfc504e63c1a154c4950526483ca4691048527468478340f59dba3a7c6bb8e8a81b300b427380850a9a125406c9103270e3b7a06cc037092a2eeca918b0c810b021406c825d01e908c62a8823112b10a3e358876b26e6172433d883111f616142ee8ab884eb136c2ab816d2572290c2c5425da6aa0afc03384db013a1fba07ac0d9010a07fc11580f4846316cc0478553131648e2115c4e703cf006c0d4c783059905d60ba87830b9d03d607a80d9010a00b424a81a90456079c2d988152736061466c935f1012202c89a88af291e3fa482084b309dd08ae76981a981b2139c07a8085005a00dca9391bd03520b1c0638185035607a43c79457225a049c44c85ab226a3ab42598e9883533a5c0d4912d024e22642d19135102a4e6c0c284b31d55079e2d9939b19b2042207ac0d9005a07fc325905f2a4e3aba06cc1ff005a021406c80f50aa2136c04d85b303ce08564c580a7042316cc2a8859b1dde450c0f441e7819203d626d931b26f205cc2fa85b90166281c28482790e8e511c450889b12a603d40eb8f55228e3d4a0ebc4db02e6281c2fa85510136470428940f5806e138c0eb40d9810a00b424a84e701b2005c00d848d03ce080c1088f351ef216ac07a8f108423125426c85512a4a22bc2d9945084071364273801b0aa216e4a2888af2a4a3d5206cc0d9010a00b401b849509ce080c73e801b09b2097c9b18509284a07a440a82d32519080e0f38084840306143fc895c83cf138c0b1c7f907f903b696a88150796236498c40d9805a549c10a8e728127006c876408581b2523c04280d903fe00b40768093121606149aa82bf00ce0c143c1849502c6192c04d81e7052e08448fd91fd28c24d74371820309ba514c33e923709920fd417685930456169c3e682011f5d08ae7f785031f3d08460b184950c96079c14b9355057e026c01b84e123f647f4a30821109ba514c33e84c902761d1c2a4933b26c622bc28689d90af2169c7c841e780ce0c1411581e721e108467e7875483cf3f3c84941638126) (ReplayFast.packedGroup 6 0x125499d881f115e202c7a89321110a125499d88af1016207c9078bb917763bfa03fc4e7008e0b64033801b27110006056808500b2011c01681ff019e154440a818501aa01fc8e080d90926005c0868db51b5e372400084e3260e4d2206cc5512382019c0818193026203646e28dc90bd219fa06cc1911bea26dc734407f81aa07a43c285b308da139c06c88471b8a371c03f825f0c6a549445a88ad11de1fec0a3868281b3139c05b8067273601fc0c981911c3a399c70582bb267503562d9855109ce006c14c80d509b21ddc0f381690b0a04c4248850901b2097c9b140d989ce006c364848d115e549470f93491cd5033e0568059008e00b4249846f09ce033c26f80d901ce03b400b80e91b6a37142f489692292169c6e486330e9607e2076c103026e1f340c88db081d3005c6d78db5231236ca073c0d909ce039c6da8dc51b8e01fc270809729be336c45740e7807a064470e80ed1ccd033e71b84e7003604c4067920f1bca508c99c40d99b86064473040cf9b6a1f346d840ad810a0164023802d03fe02b4249947102e20074923937915ca114ca838019066e11bc06780e701b217a42358afd292216fc52581a503e2236474d40e7a04a03a471440d99c1a398c6bb8df6819f382c7308d771be902b60428059008e00b40ff80d9019e124c273801b25c602b2067c493020e4b8c0b3846d002e04246168daf04be371c6e286cd012e4cec67f8291115e152444d946d01de55440988db101ce534490185090bca0f7c0674107892654d46dc80eb9c6e483c6f440d983fe00b40238059010a036424980eb2a6a02b2075c06726aa2acc15f817481b30164023802d020e0164023802d01d603646dc40eb810a0164023802d092603aa086c0171b5e548c6e24109802e371c00b90251b8903ae0758dc71cc6483c6fb40eb9bfe04c4a929529115e1794405939f01d6370c6d884eb1b9103ae4dd84051be50216097808501d607fc08d4085810a03ac02c8047005a36e4112810c810b011c718802d008e02147088db91c76055c084412790a2377206ac4d9229218ec04f81e901aa023c38e833281d7049c02c8085025e03ac12e809b09b60842093c1ff00b2021409780eb04ba0322075c059008e00b40a58127005a011c7188db90afa03aa0a5c059008e00b4083812f010a016402384e703fe052c70a8e4d237a06a4869414b825e021402c8047005a07fc05b84e7035201fc2be935f101622bc0a58191092205a20a5d5251ccd04be023812f1c6d051e3068316826f139c00d8df509261f32097c02d008e021470884930f9a37a2093cdb9021b139c00d8846820f139c00d84931b72064471c410389ce006c6da94b51c3903b62709338805737346ee802b1bbd035e14492ee810b02142dc80ed01ae066c11489150b3d03b60238e3081af0214023802d01ae191407693ed09b6271c0b985f503ae09e45038019005e14243a381931c76288423a40ed805a016406b8047011236e206bc08500b2011c06b931b1c71035e0428059008e00b40ff8e3901ae0a54273801b09b216e42a8898b0aaa07a440a81a5033e0b4caa8879b140e18f44b981d50cfa008410b82f881d7042471d40d79c46035c24983c91b71035e06b8db3028e36c2042c047010a38c2057d48f1ba5021604280eb02ca066c39e84ff003a02bc48a85bf175103ae023802d1c6e124c6ff85271bd103a6270846d096e1e1c6f14085808e36e40428047005a016406cc0891c71033e6e180891cc102b600b8db8810b02140238e3100b2011c0168e37253a00640c9929d00324c2c9258165230a0a6c273801b0c8a02b40678e0d0a4e278a067ce3d09d637a2056c45f0d624c2416282fe810b011c01684931b72139c00d80cf2a260424a0540599c5e011e04284e7005a01642a6804703fe154406c80ad0136136c2d9821509ce153407440ad808e16cc016808509ce01642a680ad2196036407581eb163216ac794952f1d6103ae24a846f09ce3b7c20a906909c6311c2d5940281b3011c2a881ff0b7203644c580eb0136136c2fa83c113b61322075c0470b72154404284e7005a01642a68037092a03ac2849447113244d49b18bbb0b3612bc27181851cea3c1c8e88f1881d700b42738059010a011c2a885b901b2262c96a81b5015a11bc0ff80eb03d207ac09788d9162203b458481fb26320d9452486cb15a503ae23784e7082a138c13740d9808e16e42a88085015a139c01680590a9a00dc24a81f726c613bc28488af0bea202c081935f027616242cd82d303d102b602380d909b6026c05681d9268102b602380d9010a139c01680590a9a02b4074c1ff0191036602388a5015a0214273802d00b2153401b849503ee040c06c8509288e544c44e88b1280604340dd906b291a41a206cc0470b6e00b404280590206139c2a680ad006e125423780d90b121dbc07481fd053a465c83440d9805a021402c810309ce15340fb80d881d3139c07580e8815b02140168059008e041c26d84e70a9a00dc24a85f50a2214240eb80ac820f00b402c8085008e041c28488a5288e227445884e70a9a125408195130276063c086d33b1ebd041e02388a5005a02140238059279e154427385d10a9a00dc24a846f03ee040c27781fd115a166c96d80ea82073b84a468ede81d739d48cb841481d339d4a158f5e81b3)) (q (ReplayFast.packedGroup 6 0x11c08e82a500b102162718dde80b30004719404384b6010a023c047015e047424e823f00b202147a9849900a60004016820921e102be000802d00b202147a9947d1da502b615990f0812b127424c8001005a0b641388990810b000401682d9008e127490e825b04e231da02cc9ab008d015e000802d059222b489b91b11e99011e00090dd00ae46140234057800200b402b8ecd28fa3d3202bc00121ba139c00d8001005a0b6495391fa808f000402390dd000200b416c84e70036141402b8f3f00a64f5c40c8801034e275a02bc001005a06fc7a684990a61011e00090dd00024234273801b21be50b482c81950465010e019838a805f0b6412d88948003010c00084e3005e41b2021c02f01a5000602b84e700020b640178974800300bc02c80af005e000471d402f806e011c1958047005e125401b921f0bd2096c0289076805f015c02384e70129000600080be8057122c24480510c1a452c948812a8003000402180c6800302140008059052e1384063802b27ce00bca2b402b816238dc27080b1015a0214000802b017e033c2488e11294622b489b816b09160356011805124d213fa067c0c7017e025c06740bf817e02c46e9402b892602b405f802b012e02c471b80c7019f4cec45784e119b500ae058868100ae11b46e7802b1bb502fe05f80c781a602c6023805709ce207ca46809585b22a32000c0c71b72015c273800105b2153406380b109c211b404a803d019e18d4504943b01161244408880911de4e4c2a4812909c2373c2d58de1020a459424440cf80ae38e4063c0b109c2015c2738495008e207c99d82d9115e153440580c7232639f2063c4e705b2153401b8495141222144b88f0e8163015c05684e705b202c4063854d019e37146d780438566010a067c563036a138401e80cf01a60a1431a943b0116267c408880911de44dc135831f1d41034e02b8e38819f015c27382d90a9a049a063c495267622bc44d881f09ce0b642a680c7225a39f2063c81f006e125427382d90a9a13845048f5281632eec0568057016211b40638dc51b8636cc24984b6818f124c01e84e100ae2ada058c4e705b2153424a8037103e4cec457880b09c202c473d82411cd902c6a1d822080ff119c598405789ce006c02b8e3b00fe015c8c28fcf1c4501fe273801b00ae38ec03f80b081270f3406981c480ff024c03f8777092600f499d83f92651024e04980b180ae36e2049c49300ae03aa03fc4930002015c6dc82d9007a2abc994405780fe024c02b8645023a139c00d80c909b2026c2a884c912e605cc2dc8bbd0fa501fe03f80ef016246140498047103e3f3c79c40b18126011c40f80b08127035402bc07f008e024c02b80d9019e533c02580ed09ce006c063825503823d5206cc093008e207c7a8804709c2125401b9363103e024c2868f04816301fc73940578126015c02384e7003602c407384e70036011c06c807f01de461406340d984aa09ec0e08f64818f12547a28faf07a2480a058c047006e1254270881f26c63c142868f508127139c05880930162031c273801b01b226540dc40d989ce006c058807f1da902c60638047092a4cec458880101b202c44ca80e88163036424a8047267622c4400807f1d2602c46d38eb881b3125499d84e102161794457803726c6031c02b82790a1a03d426e899501fe493447b813b08da3e4406c8f7e81ff125401b84e126c614347e78fa081eb01fc24a803709c23e2c9b140c7818e015c02380f5230a139c00d90d509ce006c13d909481eb01fc07740c780ae011c24a84e700364cec4588801018e03d407f80e981d2417207fc4dd04f20b648c291a3121602cc65c81dd03aa0d1c19283ab21a103d6063807f1da1031e24a804709c200dc9b1850d285a3ed424a803709c24d8c286933b116e213c45a89871f22169c21889f3030a0cbc06340d98b4e0872058c49501e9015e02b80b101b1039e23d8f7481b3139c00d80d909c63d5206cc0d9092a13bc4588801008e139c00d918501ce47bc84a40e780363d5206cc07f008e033e01b84e700360cac73f40b1808e207c02b807f01623f3c8c28f388163207c739405789ce006c07390ed285a015c073807f008e0b6424a84e70036033c06c82a309ba508c4159203113244d48fd80b1025a031a06cc047092a3af49aa896d04b60abc4df40cf892a0364023405781ce019c03f8047092a139c00d942d00ae3be488490830862096c24789c30c1a168c47c939b019e42da02bd42d01ce01fc0238037092a139c00d80ff04b6040c4b685a7116248344e18801085a10dc218891113ae361c85385bd00ae01541a082a1179d040e273801b008e039ca16807f01fe096c24a906f111a47ec843860d0b7a23e49cd80cf20a103fe02384951dce3af421885a710d503be27380fe81db139c04940e99b4e3eea073c495008e138406cd35504b60abc6ae40cf82fa493203fc04709ce006c03f80cf01ce03640738037092a139c00d8645138a202c457863101d2070c24693491ef103a624a80370c62080a073c037092a4cec40f9329115e09e414086c90eee3d2a06ac645023a08aa067c78300fe191408e84e700360b3203fc04709ce006c03f80cf01aa03667aa849509c64ec40e088ad05b6309206ac037092a139c00d86311eea125490784e7003600dc3188f10819f) (q (ReplayFast.packedGroup 6 0x102a071c14901c500be036802e809f013c0914241850e0902053d55f014d08feaaf823e804b0d1c012424986aa0d42123d3430035090e89d801a848300e43cb423f89b6177a052c167014a043211dc05d014508ce72180a51cc108b68d880d8845702540528180802b18d401a84e5012e17ac12c8655002a4b1a114c14b0bc602ba10ace3f014a394a106d43b10222024477913704d63a843c2821480770a1c3ac8811101a21644128a29098e083401d41f582ea0224067403b807607d2112c03500a60954910422189b60cb4384870f19c5087e1d081b5030e29c43118ab4843b00dc10cc4970ef5085e1418a3719be2342015c187019600aa10ac185295108460228c7a841316d450540338066166a000c00115b5080e0008ad68403000454041fd800221020fcc001144d07de00085ae83cf000448d41df8002128a0eec001299907560008cfa8397000467b41c5800244820e1c00118a507060008cfc837f00046cf41bd8002366a0ddc001219d06e60008c7e8353000477941a7800241f20d1c0011ab106860008da0833f00046e0419780023ada0cac0011d49064e0008da2831f00042d841818002396a0bac00121c905ae000912282cf00047ee4163800243fa0b0c00121ed055e00091008297000487e414780023bc20a0c001223504de0008d98826b000488f41318002393a097c001221904b60008fb8825700047ef412980023f6a093c0011be104860008e90823b0004667411b80023e62086c0011f85042e000910e8213000472e410780024472082c0012249040e000906481ff000483c40fd80023e1a07ac001202103be000903481db000481b40eb8002400a074c0012065039e000903881bb000470340db8002406a06cc0011c69034e00090c281a3000487140cf80024362063c00121d10316000905a817f00047a740b18002439a057c0011cb102ae0008e18812b00047204093800242a2045c0011c4d021e000904a810b00048474079800242ba02fc0011f51016600090b080ab00046a0404780023b3a019c2d30b3100b626c828e803f136c2ab801e8057072c42580dc80531434090401f82da162a003c9d91471000695d801f0002001c719401f992200a4019802b09c6007c00389ab137a376c6e7801902b200ac25884af000200b400f8047050a240a015cc91005600a60148033800e0152014c5a30052127430080070156024c3c789bd0912041400c82f30c1e12f49df402b808e0004016801f011600e40038de88053001c4d5802909c20212014c9ab006600ac24e8007000200b40238029023d00ae019849d1356007c6488001005a011c14280070056373ca7f8dda8067001c62f8033023e387a019c001005a011c00f8285000e53fc6488e62803f26ac0038db9009a09241328007003e00cc62c8c57046900ce003803300ab311408f4033800e02ac07e401f80aa015c003803300be016400f84e302c2372a02fc0071c6d007e0238001005a0a0c00f405584ca011c322805f093a122408f912f0c1e1b543014033800e38c2014c02b185d007e4718058800f007c000802d008e001c142803112a220344058801115e00a412d84991d8a51f44c789d7059201e41b68ca71946101c02a82bc8053011c000802d000e0a141b94007803e001c0008ecc803f000401682d9008e1914273825b09321274a798a8700921aec0f582710e561b7c00f840f0f3a07ec7fa80c308b62d3c496837f148e2b2c5808ae706d2532c06d88fd15ee224c28f830914622c0c1d086c310cd00262ac91c0800f00240038001005a0cac0198fb68013002400380011e99001e0268249000200b402384990052001c271832b09de00cc4578979093a44bc7da8a771f75001e24e8007000200b416c80090052126412d8047010e0a0c09a8049023d021e64f811e800f001c0148095015646d4030817c80531264000802d04b6135c0268009008e0e8402b808702e2251c13c80af09c64e74a7284ef056242446998d2f115e22d445688b10d9e261c89b880105d2163c03c8029037902be64c811e810f001c02fc0ab0485015e26b94a08013002426d8067000e026c7774009a85a26ac00480570002416202bc001005a011c02b88b5130e274c8664009800200b43c1800705b2139c0048171018a491c0178049034207aa004c9ab000241644d58499000200b412d8009116220040cb4009800e26ac0048499000213a4a50400989320004016825b008e017c4588009100225147d3405f89ce011c000802d04b6126416c82710c8a11ac05587831792273c9a480870b4647ec88b8ba50c1e26c4068855908a2087a02bc0011792436a004c8b1100222bc429825b04fe00d40a0400789ce011c3228001005a0b6435d800700ae017c00484e1015e52c42828a0304b60aaa057c047000200b416c864504e2096c2358ba5015e4fa2004c00900bf55d40034057800e011c322805e800f001c1328057001102be159939c8013000486f4007800200b44d5942d00121264003933b20e622c412d880100f203ec7e9400789c2000416488af116a22b445888ef1002001c8fd860d045a403a004c001222a41d40008499005a096c5e488b1100201e407d8fd6800f13840238635000200b42a580990012001c4eb4059808e000401684f1115e27644bc8180808f01640238e3880b3) (ReplayFast.packedGroup 6 0x65413789bd030e01a4037401d8006006c003856300c6027c02384d7123a45ec1e081bb054e013c030830f06220d0c1a684610471001e0318b5700c6021c0a381bd026e08d2001c063023a03140038063023a006c00e8003025205d4050856302fe04740f389210376006c146875114a229a43bf82ad01e60a02004cc91015d000e031811d003605d4003801d02524aec039812900c60b6402d80dd000616f4004878f0d56115448c87db0ebe076489581448007000c031811d018d0376031811d01f901ce003801d014202dc031811d02b2158c01c897102f620344078801109a456c0998185030e062c0c481d50396037402980fb00e249e452f825300e6039a099c0a10ac605ec0ac8881149a03744b780fb147628f2001c54b02b216a43a5942f119a2314001913528f104a6031811d1922034206ac039120212bc099401d80c6047400d8175000e0354031811d003a06ec3a881590ac602840c1811d003629a44b4877e803b001c06a81590aba018c08e801b257600740c0805300624c844b4880d101e059c0b58801109a03ec45485a9039a01c4248818504a226f424480230b421a3c444401d82b2018c08e8969025a25c400e880f0a12456c094401d80c625a42ae811d012e25c44088809101e254c8ad8139018e50bc25784b502de179424e801c82df0564080413992e2203c8ad803900c625a40ac811d030a04cc9ab80c6826702ec92e401d8906250400e81dd027204cc1f083e515422a9c556864728dd04a695b80c681ab001c031811d02de06ec00d92bb010e050414680a1015e27144068801101244dc0188053030604a445480fb00e226f406a862709624bca0b7c063023a03440adc55d0b6605bc4ee400780c6047400380c4823b132c25394ea800f06cc003804700c6158c520406f833e04840bd80fb147a29344b78112800f06cc031806f008e24740dd815b0aba006c0e081bf038604744dc898b12d206142d180070325070603182d900b608d2037c0630956006c037804683670344043cc9100c501bea8884d709d9001e07d913d04ba21242578006807706ec28d84d302363fd423e8087246a179401d8319000a01bc5654143816e4e2a080ca390972092207bc46704022a72053c29d0295020e83f91ba80c7018c00d84a10485018e03180a7019d01ce2d492b703a203dc292406380c63ef40e080630202020c05b849700e64e2c90781432206096c93d8bbb00b901ce24b81430366170c154803700a643ac90188a3100e01cc9d080f9262e096c80f88a70a4e42741f490d28367050c2e18ef70a1a47d40d98ede8107070403181010106014c0a18497241e22a484040838382018c080806d016e020c75d8497253e050c77b41c180c605d20d9c6ad2979018e03180a78b76075a041c4d10381018e09681b30202029c0318089245617a424b925324920174149808280c7040405380532456125c03188a920a9075e25082ca8367040405381b301120ae20d9c0532456125c45482bc814f029c08085bb03661284244840f0c0218a4306922b225a17a424b804511424c643f485450e4218aa0d9c0a7020201b405b81b3038212f426894872382061489685e9092e228444c929f12a644dc75f82b704910706250848b00d20084244860f0c0216ec99883c100921a3c345859f229209dc4b786e9022615043808544836716ec0368497028644b4451880706023ae415482aa814f040405388d903662eec24b922b0382036c2a581490a0607840c2874b24f2432a0e0c0450ac6075c4cd85bf0c5206540e080e726321aac3c7845f14e60bcc0b889de8367125c0d941d78bd2480c45089530e96092432b8649029203d20d9d29f0189029e05380d10b7e15444c5922b008a075c02340a7814e125c16240a7816e125c0538237032d029e2d985511316256405381b2858b08dc07f4083892e020a160d22b1d910a4e51180451a9e0a4a15ec06302050a660b993848527171c266809f2a5a4cac14c873513b508de69f830083af16fc26d817303ae185c4ac41458f1e1aac34f8621058211243938236824b0e240894101858a040415d92bb1c6638e42508e2f028a202489b85bb0916050c02882931c6e0af46fc874b02490a4e3548292828712842458021099a2f440f485510d19040616282bb25760b1c71984a11b721344164934f028638746fa8e690b5216ec7be84890d161a3c8a4859f0202382a0a1c2c91c5e384425084d1269e16ec7be84890d161a3c8a4859f1bfe06140a18e3c859712241459352858f0aec95d82c71b710b26268858c858f12842688f7d09121a2c4ac8e36858b0aec35685bb29790af62f4924885774aec06c40a984fa02a410342b9819e48ac06940938bd217ac04942b78962257215ad2bb01290a4e14984f6856313349a042aba0ce386c915908084931d2c32741b38aa2262ca0b859b0f321a5412481b285531ab4575429f8d662baa0a1c1432376231c57c429da45602ba14cc09f2a890a4e25f86a90b821e3c4f2944516b50a3e72a8fd70fe240ba140c735009d020e04188e8843f10c410f427390de24a2137c14302b20652131c2b304c6084a135c4c5010907de0a881f684bf0604262808a84bb499c4ae40998132205c981424b85022d5210ac2830885074e0e9821482470acc31a826b0ca60dac172935112d6)))) (q (q (ReplayFast.packedGroup 6 0x2f631a84a129d9010e04a85bb00d618d427280071f2205648c3891304363dfa010c4a10916008402140a9899e16ec4b980a8814b001c052812a817709a405cc0071f7902ae0038fba815324dc374409f9f8e08647ea4095800e04b2037c0071bd101ae00180071f7d01a6245802101b900660d680190b310076250803a800f007425080032576001c2dd848909160084034806b01820164a3086e30da20ac42919411024a150200cc4a10916006424486010db60164aa4943513025042031c4a10912180402486b501b50186250944c80b34a6c2454043899a037201dc4cf289900e626685848047129ca1e401d8576008c00e80ce8047014c00384971152031200ec2bb0006001c01c80530046007401d815101f6010c02c815704aa02a2021c02301a6001c011803b01f6014c01c914b10322004519403b8006069c08184e504c5007600e8007243a1244a0c80c480470b640ff82a5003b05d4043801d0072008c4c981ba8047007401192bb26ca20344008809226e1394001803900760184157826b01b20a4402980fb0085018605d80bc808701c412889048077001c06240238392034a00ec175000e00740ef81bb051a06dc408885901a245b401180ab093a00ea011d16d09a606dc40688011022254c146800300460184084805900a6010a030c1110bca1d5a011d16d0a36134c0018ff527c612442f28301141e042200ec17501a2001c062916d00060074084949d04bd00764b88809226a44dc0a8800300a622a493084911fea056c07688f501d5001e011801d000e0acc1054043901a2094400881110b20964143831922ae09040028491098d007603780cf003a008c0308497241e01bc06884d90b96010c99589f50a124e640dd404380c2125c907806f01a2139402e82271225008e0378086803b001c037800300c2014c00e81c50216022490f8156803b01bc05082b30046139403780610072058c0b080e7225a17a424b85cb1136516ca7d400780c20074272806f000e0254067400780c200742728949102e202c9b2806f0072028c003805c803b010c037800300c2071400e815700de022403180030342047a031c0630215010e037806100a6006c02181ff013e0354404880d226e227405c8185102a047c083814f02150356037801b26ca041ca9a81bb2a0a1d64085917d00b1027e037806109ca252440b880b26ca034403084e51292205c405806f007254d49fa81ba8087018406a849100860354248806f0036018401c825b27421ffc4059365013e041ca9a81ba81ab01bc03080d501de46c440b880b013e06eca9a82d900de01840368229008601e424b921d025d03be06a82d900de006c139810709b20376244848b19d64d0206ac06f00360184029815f26ca202489b914b0342096c152927b092e042a037cb5701aa018403785d509420a2c272819d21b6057caa5891281ab01bc0018cf521bd02365ab911480df0354030806f011a51d48d8406f89420374037819d01ce018206ec0dd01de03740ce80f1011a440a078c0dd00c2014c9b28809226e452c86340ef89ca11b42ea806100a618d407793650ff62022077c0610072014c134819d2189039e24b920f218903760a1806081ab067400184a100c202dc06e80d52706441206ec19d000643b432d806081b72304aa440d580de4e2a046c06100a613948a582b3102e202c04680d501b6271416c8061012a037405081c681bb133428d811681b7035403080532296205c40585d5007227d411d40d580c2014c8a588171016027c01c826921a6035406d80dd26be2a3a06ec4cd0baa018402e932b0a1247d454740db80a61de48a540d5813e1114a73805d16aa09f4845408d80720184029826921d601840468043092e436a046c2d9014211140468442812b125c04a409f82ba092a04ac03912921e9440b880b1136547c9af406180c20aea043c00301610186a2580610baa18647194061816e11bc03192bb00c20b6404481ff010e005c0c08c5d09221754a85828b290e122c24481a50b3223049314087857654dc030406f8d665082030c061257638ba030d2bb00de11bc03181b50072021c322943b050a0184408820d12a6261c47782331926048a043c06f05664aec272808701b2175403e84a11c7a03c4718809526be202489b80bd00a2122a04ac15f00ba27d471b4087a57638e2039c5e905c501be037944b08de018c058406f88de018c71d4061a57608ac084404f894e3dea011c1f5008d0076142898e8013033c096852701e9000e031800319ea018c00181a3023d001ea7380d08007018c5ab80c50012001c00d8063000603bc0c38c91028222040b34003801206cc0018007050a52dc4049135226e4aec06c80f500a649840964003800e0024001806301b6061c09f80d50219002606292bb000e000c00d80630012058c0c08087137a00c40a0802312d24c7c0ac816b03d6203c2d4843b14ca213458c8aef039e25840c288e080134aec001800700c6002400e8bc712d2031a00ec159012a4c8424e89bd1022203c00c896912a6456c86592b7133a0402004d2bb000e018c004801d12a20a144088987192225a412d8c550269007600180870295001e0318b57018a006c0038063003a013c030849d09125074662912e80c3018c8da856300ae05f2027c01d016e4aec003856300c6) (ReplayFast.packedGroup 6 0x1ce915801480d705cc701853326b1013e2e3804e80b7000c1479074809f4de413a4045802a17c42368097266e142432891832589010e164944b1c3500f63a38012807701cca208052804f130c31d863d0cb2510a00ac045004e512c00a800f1c6d005600180ad00d6010c0138015001e016c01d8255056608948d880fb103a261ca1882e708763f9a01dc0ad00b600f403680430076009c00a81fb001e013c937827121f217bc24b848b002e09345c8405b8942009a01ec06b0086009c01d84d101360054007804d007a089429880f901f61244a0e84810e1617cc28b8cd3015100f6013803b00864804268800f00b635ec253803c80d7003c01d802705924172021c043008b5104013403b808a00ea029c00f000e3b42022c0270b761824013c02700e500d600380530089009e00a802702e900ae00780d0804f003c068802b004e26540dd4027800602c401380d3005640c413d844101b100ae062802b004e000c0fd81b504ce06ec01a8557044201ac0ab812b012210c418c807e80d702dc0da826700060b440fe809108ce080455a4035804e099c01a81ba805700ac0bb81bb02da009c01ac0b700060b4405881fd01a6087c07a402b82e60312013d31b018a0a6c16c81ff26f613740018027021204ac016803501f604140598003027605dc0b681bb01da0c6421a802a804f04b4925937b02ee05b40dd806b102e01ec013406b89ca03642f080f4804f03643e180f4802b009c00a806b02e9009e00a8027230a025205cc55304ed02b600790ec812b009ca27800f016e000c04a8d4d22060a640644095815a025486940ad87d2009a04ac00f21d6025480a8027047e12843004095801e43ac00180ad004e513c14c8115016e000c168821f20bd010e00790ea804f00ec00780071da2512c0218027012900e64a18038804f01b42228007004e454c7644015800e3b04042800f016e00546a290b50006026606480238aa216ec268949924aa05cc2fa82090a6607cc0194015801e000c2dd9195002a0a7c92a80990092008c84d90b71c5208748554023813615440b9898b250d005600780030b76465414f8015213642dc714821d04ca42aa00ac5bb053e465400184d1013615440118939099225ec00a909f20a238b47d790a71036401a00ace23002a425c8248fa72142206c8004015892e08748228fa30fe23ff2007c00f002a018626880608157134435984fa814b1f4c2cc809f8ab64e3a04cc4a70f9d013e3599380807b026c0269284801f4aec007403b800e3b4a007c003002a158c00780198aba16ec00c8bbe801f013c44c803d012a00ec04f912d001d013e01d809509ca44dc4ae818510f6005404f85bb0179004e00991832259003e04f8099000e3ad40078ea28077001c04c8c2d0006013c16c8211002a16ec05285490a9636cc01d84a10912500411e403b814a005400385bb013e02646df85e90076000c6e38635009e1ad405581e51b6102ae6df85e90ac6159c2b28c0b0eb6303a052c015000e16ec04f80991b7e000c6e3846d0c6a139404b84bb102e23ac250848b049e53b2027c09f000e36e41608099009d027e003803b1da502665ab801480df4a5c8d8403b802a128401d8014804f001c766821d1b7100560398015257604b401380c501b24a84067402780060992009c5e91f61003e013800f09ca004c013c54b0c6a139404c8027001620eca3c4013802649b2035d18500e5018e0d38109025604640764045a576067a01ec00700c6011c00ac06f00c6034c2df8063000600f407a801500c604b200ac01500de011403185bf0a1a010404f81bb0a4e12440358459088e030a035c01500c616fc2868041013e06ec0a480cb0a9606d403581ef01f2037c4108825226a23248bb91db24e615ec0c683a9075e1d3c0c788d5117e166c29484bd17d622e4a4a406b802a01bc02280630b7e1434020809f0376149c248820f0292032c2a5806b08de11b40c281a523b620dc89a883b104a231401380df0af603e43a3874f126e125c34d81812a921ac44c6409f8292032c0b8845303da07c40c280f9106501ae0318086807b066c0b2806b0e7a00f49528ba880df005404f865b00c6000c04f8015092e01ba04fd2bb00c60362037c0370ef604aa031c2c900c600540378037012a125c3bd80071d91025600180071da9018e00185bf094252f4145859b0b320694031406fa896010e0038db8802b010c5ab8043057601cc037800309ae025413088b913da45ec0dd8279016203d42a58751002a021204ac06f010e0254105849f00aa047a04ac06f010e015c0dd821501a501be00180b100de01ce003804680df01bc0ba920101a501be221806f1b3a047a037c279128e05c48c28001037501ae22f822e8087010c027c0071d99010e16480ce807b05949bb8976802f12842444007800e007404a4007800e04b401e8007002e3ecc0218023000e02dc9c58fb6802f4aec0218023099a00f40358681000e02dc6f58def002e1244034403d808601ac27292bb000e0b64159804f050a084c0938023041a00f40e9404fa576001c6fa803105b2010c0358681000e0294011809e8087010c0038fb3009e00c403580530175013e021806b2576001c15d8df51bd60b8c1c780730bca26bc02781d2808702ac02192bb00dd010e05c80070086022404a8b571f6d)) (q (ReplayFast.packedGroup 6 0x14402c854b029a26ec368880d101e20048ad807101f2543c2a283ed0a121a9443993130af623043a387a1002100f601e802f285a00b40028057003e133c2e18fc109f10026a168009008900b6016942d001200dc027801f289601ec1648057092e00b4004942d00fe00bc01b804f177601a404b814d03b601fa016cbbb005a50b40354035a896014a016c037003e170c017942d006a021c039850d00820524065802d00ae0f0c24892030a4e140c44f90d3030a209c0b890a501bd00b600f942d006a00bc01b808700e64e0c0164035806a00f400f942d007e00bc2a580370012007c2e1942d12a20a144c788f1101a061444e912d0942005ca43916f097a13dc3478504807b50b401d4035803e50b401e944b006900f6017854b006e007c0a4944b1c66143402081e10bd21d4423c88cb1132227c89a882722b6038a01bcb57003d002600f8cf5003e0024a9b942d007a00dc01fc06100ad00f6a25801e806f022c0448e328013007ca168009003e33d4a16801f2a6e4e2c02e402fa85a001c0ce801e805b512c0454021811e000c2668551099202e44b1401fa85a003a005c1b10fc9000e02485bb09fa07fc26784d101020124a6392d300ae008403c94f90005002616480568003461400080c5000a002c017800d019e007c0688009092215fc614401f93920012000c01b00160004069829b034600bc04680d1005a08c2000c00d00020aec21882d900160e840da802f011a034400f80370d8e24cca4a8a85148a095407d805e806f003400581b5005e023406882d90862000400f80370cbe256201bc00d0862002c1d0803703f229640028239048a242a01bc1b5057601b41d082d91c8a09b415d82d900da04b41018ac8803f0e8407b8a9d0ed624cc217810e801700bc00291a3001600341d0816d0aae007c5009258803f0014672801f0a56458a017c9ab00090036006804d299e00340dd917b005e06ec00684dd29e100be33294ee80232e3c5d887af0baa2e82006c00d0022099c0dd4011801a137404d883917a216d42a886af0079003600292d303762654005c0d109ba02440624005801e02ac04f8005132a02940218267014d00168c2802f013e0294022800527da016c2378075000d00160318037008600ec02d80fb02a6095413d8319001600fc002820508e200340088076814f125c0038d1b0075027e017809f00450296017917b00b900be00782c9005d01d6031805d00ea00ea017c0a50542016c1518063008a095c15082a3001e010c011843104e22a1423386af005d0296a25800e813f44c400740998dc647b204bc285008902564f0817d23c5024e8bd80ce8123003c05a808d81ea0aec067812d092e1ed201fc31902a600fc13d825501f6002c0708205104e00344018070801703ec42b8859104e2014879800b040d000e0018caa8117000c6ee408780063daa03fc0031eb901ee0018dd480f3000c652407380063c3a037c0031e3901ae0018f1680d3000c78c406380063d2a02ec0031e99016e0018f3880af000c739405580063dba029c0031bb1013e0018f58808b000c7a4404380063c9a01dc0031e0900d60018dca8047000c6e94021800630ba00cc1f702aa048200ac015032e017408d4015802a065409e8120802b017409f80fc801f000c05f40079ea2000e0108015006a48ac00a8021001e000c0038023257600ec7318635002e010c00c860d252a382201ad2bb0076001c001800f006a099472840358046001c001800f011a008400a80e50c1a005c011d2bb0076001c01082d9002a000c0078107015e127c03c80a7025e085402b81ba800f510400a80230042000c00381a9006a18d415986870f0a07a2011c045002a014c010802301ca183400b40238046011602780450aa216cc0dd817713ba033a027c055009e01140018265257604c202ac04f0047011400180b71b5246540118c4f0191013e0108053042a0052022c02100a600540228283009e0394a53861b00dd013e0298045009e000c02a8023232a02dc61e80c8808b0054001805500460084029863509ca16cc26d806300b609fc6be8045092205b40b44063802a0154010922b2962000c0119195016e3134064405b80aa46540318e2280ab014c26d8021002a01548188173140e1d1c034828300b606ea034c015004218d432988dd226e08b202dc053002a008402a85f50a12066481894b12456022a02ac0530042005400180b700b6013c0dd94b119de14240cc80550191016e00180b71a3a0322029c003016e016c0298da90046364406440538006014a02dc00301620054010922b00b5018e039802080b7000c8ca8e3a809f00841598217002900ae2f29175012500860158020807b0294264402b805615442d9803b09b6026c00180b703d24d0404f87d303fe03240358068804300ac01d84db0042005400180b71a9a013c0648c91056a05cc0b0803d140d013e6a6803b0056000c05b8098804300ac0018007009e00840d4404f8056000c05b804f1a9a02640ab404f809e021a029c10b276a45b46738062809f00ac0018da9009e4654011943d0922016c0298037008237da029c015289e36a4027800300464654a1e849100b617a42a884db0136132431985b318264de405b895508ee22844a9864f0e8e49f428e832d0b3643543a086c5106900ae02980610055) (q (ReplayFast.packedGroup 5 0x40234005a6ca203444e814f019d000e00180d0800300040124003a882008400180170942000ca1e80168007000c02484d9000e15442d9898b001d000e00e8003018e04b400180050016031415d843b01f62bbc0088a488007001400484d900061974003400983460332001c003074200342e489f5002a1ddc47d84d9106219ec33b9211006a18f431d85e50a12033c4a18bd30371000e0138003036a007400581bb0862000400d84d9001200540bc8ff70026296200ec4d911e5000e001801c804f2f442d9801b0ed615440194025803e008e00b8021805a033a008c021070201b4089400f897e009a001c00f000500260048010800f1034003402180121d92007c00f1071006600492ed000d005e00380090a99004e00484668017034c004c005005a008c16c81ff000e002c009801f019e458c248819102ea001c8b18491004200242f780848013002c95d8019006211dc45188130012028c007813b002e4a1c07f4021800e458c248800b014200bca8b80210bca00549284021852a078a009c00725a6001c00580cf002652d40ba4017801e002c050802f0276005c09f928701d1004e003800f0d62002448580d1036213642a8864d03d1002e00f80370016004c023800502ea0084042802f1482033c2f880c501ea0344014812c8043021401780f5000e4de40dd81752576006401080c5025a02c43e186351052254c9aa80d705d6024a010d379037605d435580c7005603141e9812c802700dc00580470026001c012804b05b207fc0338783291e4d5496682ed06421b948fd4013800a00840ba81bb2a22033c01792bb00321d4406280f5002602c43558083018d004e95d8013003100864f080d0801700dc0238005000e008c16c81ff005e06bc005802506be008401c81bb26f20a5c2268a4106060de41c2806712164ac436886dd01320e7c38d8a96807300bc1d08095004205d404280b1000e0a2495d80192a6626ac06740378002011a017c007291e001c01781ab0aba00dc16182bf00ce1684a3b92b0806f088c00340358a36134c908402f800e06ac5e2402d9356001a011c783000d0086a478006802301940034003800e003c266840d0c7625cc2a885b51316000c008401fa5a6001a00ec0050189003e04e8007803a001c0078021099616ec253801e80434aec00c80050076010c1e3805c803f13e4007401da882003a00cc02325a60aea008c0210ed6171c01c40098012001400e80110189005e2b180050031004695d80d91356033c1e3812c801300740074005a85a00bc00f85c3006e00b40028057001200f401a803104b62eec250807d0916005c037824700aa) (ReplayFast.packedGroup 0 0xf82bb0002008c00d80068003000409680050005001e24e80188003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35798 : (runProg 6 (evenMask 217) (s35798,get4 s35798 0) p35798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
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
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h47 h52 h56 h72 h74 h85 h99 h103 h108 h111
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u111 (R u108 (R u99 Z2201 99) 108) 111)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s35798 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,Z7310,(R u1 Z3 1)⟩,⟨Z898,(R Z4590 u107 107),Z898,Z898⟩,⟨Z1551,Z5774,Z1551,Z1551⟩,⟨(R Z2588 u116 116),Z6767,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z177,Z3591,Z7476,Z177⟩,⟨Z1109,(R (R Z4786 u8 8) u72 72),Z1109,Z1109⟩,⟨(R Z1761 u97 97),Z6078,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2806,Z6900,Z2806,Z2806⟩⟩,⟨⟨(R Z590 u44 44),Z3861,Z7665,(R Z590 u44 44)⟩,⟨(R Z1252 u72 72),(R (R Z4865 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u57 Z2067 57),Z6270,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2975 121),(R Z7038 u74 74),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4222 u107 107),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1426 91),Z5337,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2371,Z6489,Z2371,Z2371⟩,⟨Z3209,(R Z7176 u74 74),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3412,Z7343,(R u65 Z24 65)⟩,⟨Z923,Z4662,Z923,Z923⟩,⟨(R u91 Z1591 91),(R Z5871 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2657 52),Z6792,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z247,Z3639,Z7512,Z247⟩,⟨Z1140,(R (R Z4804 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u108 (R u99 Z1849 99) 108),Z6128,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨(R Z2858 u103 103),Z6921,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z645,(R (R Z3978 u8 8) u72 72),Z7815,Z645⟩,⟨Z1344,(R (R (R Z4890 u8 8) u56 56) u72 72),Z1344,Z1344⟩,⟨Z2160,Z6326,Z2160,Z2160⟩,⟨Z3052,Z7065,Z3052,Z3052⟩⟩,⟨⟨Z758,Z4310,Z758,Z758⟩,⟨Z1500,Z5402,Z1500,Z1500⟩,⟨(R u111 (R (R Z2434 u103 103) u107 107) 111),Z6622,(R u111 (R (R Z2434 u103 103) u107 107) 111),(R u111 (R (R Z2434 u103 103) u107 107) 111)⟩,⟨Z3267,(R (R (R Z7202 u21 21) u74 74) u85 85),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,Z7395,(R u1 Z44 1)⟩,⟨(R u91 Z964 91),(R (R Z4738 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1634,Z5974,Z1634,Z1634⟩,⟨(R u101 Z2740 101),Z6821,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z343,Z3722,(R (R Z7568 u21 21) u85 85),Z343⟩,⟨Z1181,(R (R Z4823 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u101 Z1893 101),(R (R (R Z6184 u21 21) u74 74) u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2911 u116 116),(R (R Z6946 u21 21) u85 85),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z674,(R (R Z4046 u8 8) u72 72),Z674,Z674⟩,⟨(R u27 Z1377 27),Z5085,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 (R Z2271 u107 107) 108),Z6370,(R u108 (R Z2271 u107 107) 108),(R u108 (R Z2271 u107 107) 108)⟩,⟨(R u121 Z3149 121),Z7089,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z787,Z4426,Z787,Z787⟩,⟨Z1516,Z5443,Z1516,Z1516⟩,⟨(R u111 Z2469 111),Z6723,(R u111 Z2469 111),(R u111 Z2469 111)⟩,⟨Z3300,(R Z7227 u74 74),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3536,(R (R Z7421 u21 21) u85 85),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1018,(R (R Z4761 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1653,Z6026,Z1653,Z1653⟩,⟨Z2790,Z6871,Z2790,Z2790⟩⟩,⟨⟨Z482,Z3813,(R (R Z7596 u21 21) u85 85),Z482⟩,⟨Z1212,(R (R (R Z4845 u8 8) u56 56) u72 72),Z1212,Z1212⟩,⟨(R u37 Z1961 37),(R Z6230 u74 74),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2941 121),Z6980,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z690,Z4138,Z690,Z690⟩,⟨Z1394,Z5162,Z1394,Z1394⟩,⟨(R u101 Z2322 101),(R (R Z6438 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3192,Z7118,Z3192,Z3192⟩⟩,⟨⟨Z816,Z4510,Z816,Z816⟩,⟨Z1534,Z5574,Z1534,Z1534⟩,⟨(R u121 Z2529 121),Z6747,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3317,(R Z7271 u74 74),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3372,Z7319,(R u1 Z8 1)⟩,⟨Z906,(R Z4606 u56 56),Z906,Z906⟩,⟨(R u27 Z1559 27),(R Z5783 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2592,Z6773,Z2592,Z2592⟩⟩,⟨⟨(R Z188 u72 72),Z3603,(R (R Z7489 u21 21) u85 85),(R Z188 u72 72)⟩,⟨Z1113,(R (R (R Z4791 u8 8) u72 72) u107 107),Z1113,Z1113⟩,⟨(R (R (R u99 (R Z1812 u97 97) 99) u103 103) u107 107),Z6095,(R (R (R u99 (R Z1812 u97 97) 99) u103 103) u107 107),(R (R (R u99 (R Z1812 u97 97) 99) u103 103) u107 107)⟩,⟨(R Z2831 u56 56),(R (R (R Z6904 u21 21) u74 74) u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u108 Z600 108),Z3873,Z7721,(R u108 Z600 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2117,Z6293,Z2117,Z2117⟩,⟨(R u121 Z2979 121),(R Z7042 u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z729,Z4254,Z729,Z729⟩,⟨(R u91 Z1430 91),(R Z5369 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2378,Z6526,Z2378,Z2378⟩,⟨(R Z3234 u47 47),(R Z7182 u74 74),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3418,Z7354,(R u65 Z29 65)⟩,⟨Z927,(R Z4678 u56 56),Z927,Z927⟩,⟨(R u91 Z1598 91),Z5922,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2667 52),Z6800,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z272 u38 38),Z3668,Z7523,(R Z272 u38 38)⟩,⟨(R Z1144 u85 85),(R (R (R Z4809 u8 8) u56 56) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1857,Z6146,Z1857,Z1857⟩,⟨Z2893,Z6929,Z2893,Z2893⟩⟩,⟨⟨Z654,(R (R Z3994 u8 8) u72 72),Z7842,Z654⟩,⟨(R Z1356 u74 74),(R (R (R Z4898 u8 8) u56 56) u72 72),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R (R Z2195 u35 35) u44 44) u47 47),Z6343,(R (R (R Z2195 u35 35) u44 44) u47 47),(R (R (R Z2195 u35 35) u44 44) u47 47)⟩,⟨(R Z3100 u116 116),Z7070,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u111 Z763 111),Z4342,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1504,(R Z5408 u56 56),Z1504,Z1504⟩,⟨Z2451,Z6670,Z2451,Z2451⟩,⟨Z3274,(R Z7207 u74 74),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3470,Z7401,(R u65 Z65 65)⟩,⟨(R u91 Z977 91),(R (R (R Z4747 u8 8) u56 56) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1641,Z5982,Z1641,Z1641⟩,⟨Z2760,Z6833,Z2760,Z2760⟩⟩,⟨⟨(R Z352 u103 103),Z3745,(R (R Z7576 u21 21) u85 85),(R Z352 u103 103)⟩,⟨Z1193,(R (R Z4827 u8 8) u72 72),Z1193,Z1193⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u103 103),(R Z6194 u74 74),(R (R u101 (R Z1904 u97 97) 101) u103 103),(R (R u101 (R Z1904 u97 97) 101) u103 103)⟩,⟨(R u57 Z2925 57),(R (R Z6959 u21 21) u85 85),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z678,Z4078,Z678,Z678⟩,⟨(R u91 Z1381 91),Z5091,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2276,Z6398,Z2276,Z2276⟩,⟨Z3161,(R (R Z7095 u21 21) u85 85),Z3161,Z3161⟩⟩,⟨⟨Z796,Z4442,Z796,Z796⟩,⟨Z1520,Z5462,Z1520,Z1520⟩,⟨(R u108 Z2473 108),Z6730,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3305,(R Z7236 u74 74),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3546,Z7431,(R u99 (R u65 Z129 65) 99)⟩,⟨Z1029,(R (R Z4766 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1657,(R Z6034 u74 74),Z1657,Z1657⟩,⟨Z2794,Z6882,Z2794,Z2794⟩⟩,⟨⟨(R u27 Z518 27),Z3818,(R (R Z7611 u21 21) u85 85),(R u27 Z518 27)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4850 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2016,(R (R Z6241 u21 21) u85 85),Z2016,Z2016⟩,⟨(R u121 Z2945 121),Z6995,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z701,Z4154,Z701,Z701⟩,⟨(R u27 Z1398 27),Z5191,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2336,(R (R Z6446 u21 21) u85 85),Z2336,Z2336⟩,⟨Z3197,Z7131,Z3197,Z3197⟩⟩,⟨⟨(R Z825 u72 72),Z4526,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1538,Z5596,Z1538,Z1538⟩,⟨(R u52 Z2553 52),(R (R (R Z6751 u21 21) u74 74) u85 85),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3326,(R Z7290 u74 74),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3378,(R (R Z7324 u21 21) u85 85),(R u1 Z15 1)⟩,⟨Z910,(R Z4626 u107 107),Z910,Z910⟩,⟨(R u27 Z1566 27),Z5851,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u99 Z2636 99),(R (R Z6780 u21 21) u85 85),(R u99 Z2636 99),(R u99 Z2636 99)⟩⟩,⟨⟨(R Z192 u72 72),Z3615,(R (R Z7495 u21 21) u85 85),(R Z192 u72 72)⟩,⟨Z1132,(R (R (R Z4795 u8 8) u56 56) u72 72),Z1132,Z1132⟩,⟨Z1818,Z6106,Z1818,Z1818⟩,⟨Z2839,(R Z6909 u74 74),Z2839,Z2839⟩⟩,⟨⟨(R u108 Z611 108),Z3879,Z7747,(R u108 Z611 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R (R Z4879 u8 8) u56 56) u72 72) u107 107),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2138 u44 44),(R (R Z6299 u21 21) u85 85),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2998,(R Z7051 u74 74),Z2998,Z2998⟩⟩,⟨⟨(R Z749 u47 47),Z4270,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1476,Z5376,Z1476,Z1476⟩,⟨(R u111 Z2411 111),Z6562,(R u111 Z2411 111),(R u111 Z2411 111)⟩,⟨Z3246,(R (R (R Z7189 u21 21) u74 74) u85 85),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3434,Z7361,(R u1 Z36 1)⟩,⟨Z932,(R Z4710 u56 56),Z932,Z932⟩,⟨Z1620,Z5960,Z1620,Z1620⟩,⟨(R (R u52 Z2673 52) u56 56),(R (R Z6807 u21 21) u85 85),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨(R Z296 u72 72),Z3691,Z7544,(R Z296 u72 72)⟩,⟨Z1154,(R (R Z4813 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u37 Z1880 37),Z6164,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2900,Z6934,Z2900,Z2900⟩⟩,⟨⟨Z665,(R (R Z4010 u8 8) u72 72),Z665,Z665⟩,⟨(R u27 Z1363 27),(R (R Z4902 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2263 108),(R (R Z6350 u21 21) u85 85),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3118 57),Z7076,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u111 Z770 111),Z4362,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1508,Z5417,Z1508,Z1508⟩,⟨(R (R Z2460 u44 44) u47 47),(R Z6714 u74 74),(R (R Z2460 u44 44) u47 47),(R (R Z2460 u44 44) u47 47)⟩,⟨Z3283,(R Z7214 u74 74),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z88,Z3477,Z7409,Z88⟩,⟨Z989,(R (R Z4753 u8 8) u72 72),Z989,Z989⟩,⟨Z1645,Z5998,Z1645,Z1645⟩,⟨(R (R Z2776 u38 38) u56 56),Z6842,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3758,(R (R Z7582 u21 21) u85 85),(R u65 Z450 65)⟩,⟨(R Z1197 u85 85),(R (R Z4832 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1935 101),(R Z6209 u74 74),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2932 121),(R (R Z6965 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z682,Z4102,Z682,Z682⟩,⟨(R u91 Z1385 91),Z5116,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u111 (R u101 Z2304 101) 111),(R (R Z6405 u21 21) u85 85),(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,⟨Z3178,(R (R Z7101 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨(R Z803 u8 8),Z4462,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1525,Z5488,Z1525,Z1525⟩,⟨Z2477,Z6734,Z2477,Z2477⟩,⟨Z3309,(R Z7249 u74 74),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3566,Z7445,(R Z162 u8 8)⟩,⟨(R Z1038 u116 116),(R (R Z4770 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1726,(R (R Z6050 u21 21) u85 85),Z1726,Z1726⟩,⟨Z2798,Z6887,Z2798,Z2798⟩⟩,⟨⟨(R u91 Z544 91),Z3830,(R (R Z7630 u21 21) u85 85),(R u91 Z544 91)⟩,⟨Z1238,(R (R Z4856 u8 8) u72 72),Z1238,Z1238⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6250,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2950 57),Z7010,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z711,(R Z4174 u56 56),Z711,Z711⟩,⟨(R u27 Z1402 27),Z5321,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2345,Z6462,Z2345,Z2345⟩,⟨Z3201,Z7146,Z3201,Z3201⟩⟩,⟨⟨(R Z829 u72 72),Z4542,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1542,Z5661,Z1542,Z1542⟩,⟨Z2560,(R Z6756 u74 74),Z2560,Z2560⟩,⟨Z3337,Z7296,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3385,Z7333,(R u65 Z19 65)⟩,⟨Z918,(R Z4646 u107 107),Z918,Z918⟩,⟨(R u91 Z1584 91),Z5862,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2650 52),Z6785,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3632,Z7504,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1136,(R (R Z4800 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u52 Z1837 52),(R (R Z6118 u21 21) u85 85),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2850,(R Z6916 u74 74),Z2850,Z2850⟩⟩,⟨⟨Z639,Z3883,Z7768,Z639⟩,⟨Z1324,(R (R (R Z4885 u8 8) u56 56) u72 72),Z1324,Z1324⟩,⟨Z2148,Z6305,Z2148,Z2148⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7056,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z753,Z4290,Z753,Z753⟩,⟨(R Z1495 u85 85),(R Z5386 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u111 (R (R Z2429 u103 103) u107 107) 111),Z6606,(R u111 (R (R Z2429 u103 103) u107 107) 111),(R u111 (R (R Z2429 u103 103) u107 107) 111)⟩,⟨(R u111 Z3257 111),(R Z7194 u74 74),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3446,Z7376,(R u1 Z40 1)⟩,⟨Z936,Z4726,Z936,Z936⟩,⟨Z1625,Z5966,Z1625,Z1625⟩,⟨(R u101 Z2729 101),(R (R Z6815 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z321 u8 8),Z3710,Z7556,(R Z321 u8 8)⟩,⟨(R Z1169 u21 21),(R (R Z4819 u8 8) u72 72),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1885 37),(R Z6173 u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2907 u116 116),Z6940,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z670,(R (R Z4026 u8 8) u72 72),Z670,Z670⟩,⟨(R u27 Z1372 27),Z5077,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2267 108),Z6357,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3138 121),(R (R Z7082 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z780,Z4398,Z780,Z780⟩,⟨Z1512,Z5431,Z1512,Z1512⟩,⟨(R u111 Z2465 111),(R (R Z6718 u21 21) u85 85),(R u111 Z2465 111),(R u111 Z2465 111)⟩,⟨Z3294,(R (R (R Z7219 u21 21) u74 74) u85 85),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3495,(R (R Z7413 u21 21) u85 85),(R Z113 u35 35)⟩,⟨(R u52 Z1005 52),(R (R Z4757 u8 8) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1649,Z6008,Z1649,Z1649⟩,⟨Z2781,Z6857,Z2781,Z2781⟩⟩,⟨⟨Z472,Z3763,(R (R Z7589 u21 21) u85 85),Z472⟩,⟨Z1201,(R (R Z4838 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u101 Z1939 101),(R Z6223 u74 74),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2936 121),Z6971,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z686,Z4122,Z686,Z686⟩,⟨(R u91 Z1390 91),Z5148,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u111 (R u101 Z2313 101) 111),(R (R Z6418 u21 21) u85 85),(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,⟨Z3182,Z7108,Z3182,Z3182⟩⟩,⟨⟨Z809,Z4486,Z809,Z809⟩,⟨Z1529,Z5545,Z1529,Z1529⟩,⟨Z2481,Z6738,Z2481,Z2481⟩,⟨Z3313,(R Z7256 u74 74),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3575,Z7462,(R Z166 u8 8)⟩,⟨Z1095,(R (R Z4781 u8 8) u72 72),Z1095,Z1095⟩,⟨(R Z1737 u38 38),Z6061,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2802,Z6891,Z2802,Z2802⟩⟩,⟨⟨Z565,Z3854,Z7646,Z565⟩,⟨(R Z1248 u72 72),(R (R (R Z4860 u8 8) u72 72) u107 107),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2059 u72 72) u103 103),Z6262,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨(R u57 Z2954 57),Z7025,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4190,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1422 91),Z5330,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2353 u38 38),Z6471,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3205,Z7172,Z3205,Z3205⟩⟩,⟨⟨(R Z878 u85 85),Z4562,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1547,(R Z5747 u56 56),Z1547,Z1547⟩,⟨Z2584,(R Z6763 u74 74),Z2584,Z2584⟩,⟨Z3343,Z7304,Z3343,Z3343⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3355,Z7312,(R u1 Z5 1)⟩,⟨Z901,Z4594,Z901,Z901⟩,⟨Z1552,(R Z5775 u56 56),Z1552,Z1552⟩,⟨(R Z2589 u116 116),Z6768,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z181,Z3593,Z7477,Z181⟩,⟨Z1110,(R (R Z4787 u8 8) u72 72),Z1110,Z1110⟩,⟨(R Z1762 u97 97),Z6080,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2827 u56 56),(R Z6901 u74 74),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z591 u44 44),Z3863,Z7675,(R Z591 u44 44)⟩,⟨(R Z1253 u72 72),(R (R Z4866 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u121 Z2096 121),Z6272,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2976 121),(R Z7039 u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4226,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1427 91),Z5339,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2374,Z6494,Z2374,Z2374⟩,⟨Z3210,(R Z7177 u74 74),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3413,Z7347,(R u65 Z25 65)⟩,⟨Z924,Z4666,Z924,Z924⟩,⟨(R u91 Z1592 91),Z5890,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2661 52),(R (R Z6793 u21 21) u85 85),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3641,Z7514,(R (R Z269 u8 8) u38 38)⟩,⟨Z1141,(R (R (R Z4805 u8 8) u72 72) u107 107),Z1141,Z1141⟩,⟨(R u99 Z1851 99),Z6129,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2887,Z6922,Z2887,Z2887⟩⟩,⟨⟨Z647,(R (R Z3982 u8 8) u72 72),Z7816,Z647⟩,⟨Z1351,(R (R Z4891 u8 8) u72 72),Z1351,Z1351⟩,⟨(R Z2168 u74 74),Z6337,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R Z3075 u44 44),Z7067,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u111 Z759 111),Z4318,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1501,Z5403,Z1501,Z1501⟩,⟨Z2435,Z6628,Z2435,Z2435⟩,⟨Z3268,(R Z7203 u74 74),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3464,(R (R Z7398 u21 21) u85 85),(R u1 Z45 1)⟩,⟨(R u91 Z967 91),(R (R Z4739 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1635,(R (R Z5977 u21 21) u85 85),Z1635,Z1635⟩,⟨(R Z2748 u85 85),Z6823,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3724,(R (R Z7570 u21 21) u85 85),(R (R Z348 u72 72) u103 103)⟩,⟨Z1182,(R (R Z4824 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u101 Z1901 101),(R Z6185 u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2915 57),Z6947,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z675,Z4058,Z675,Z675⟩,⟨(R u91 Z1378 91),Z5087,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 (R Z2272 u107 107) 108),Z6378,(R u108 (R Z2272 u107 107) 108),(R u108 (R Z2272 u107 107) 108)⟩,⟨(R u121 Z3150 121),Z7092,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z789,Z4430,Z789,Z789⟩,⟨Z1517,Z5452,Z1517,Z1517⟩,⟨(R u111 Z2470 111),Z6725,(R u111 Z2470 111),(R u111 Z2470 111)⟩,⟨Z3301,(R Z7230 u74 74),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3539,(R (R Z7422 u21 21) u85 85),(R u65 Z125 65)⟩,⟨Z1021,(R (R Z4762 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1654,Z6029,Z1654,Z1654⟩,⟨Z2791,Z6872,Z2791,Z2791⟩⟩,⟨⟨Z484,Z3814,(R (R Z7606 u21 21) u85 85),Z484⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4846 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z1962 37),Z6233,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2942 121),Z6982,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z691,Z4142,Z691,Z691⟩,⟨(R u27 Z1395 27),Z5175,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2329,(R (R Z6441 u21 21) u85 85),Z2329,Z2329⟩,⟨Z3193,Z7122,Z3193,Z3193⟩⟩,⟨⟨Z819,Z4514,Z819,Z819⟩,⟨Z1535,Z5578,Z1535,Z1535⟩,⟨(R Z2537 u97 97),(R Z6748 u74 74),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3319,(R Z7280 u74 74),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3373,(R (R Z7320 u21 21) u85 85),(R u1 Z9 1)⟩,⟨Z907,Z4614,Z907,Z907⟩,⟨(R u27 Z1560 27),(R Z5798 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2593 u116 116),Z6776,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R Z189 u72 72),Z3604,(R (R Z7490 u21 21) u85 85),(R Z189 u72 72)⟩,⟨Z1114,(R (R Z4792 u8 8) u72 72),Z1114,Z1114⟩,⟨(R (R (R u99 (R Z1813 u97 97) 99) u103 103) u107 107),Z6098,(R (R (R u99 (R Z1813 u97 97) 99) u103 103) u107 107),(R (R (R u99 (R Z1813 u97 97) 99) u103 103) u107 107)⟩,⟨Z2833,(R Z6905 u74 74),Z2833,Z2833⟩⟩,⟨⟨Z608,Z3874,Z7730,Z608⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4874 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2122,Z6294,Z2122,Z2122⟩,⟨(R u121 Z2980 121),(R Z7043 u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z732,Z4258,Z732,Z732⟩,⟨(R Z1469 u21 21),Z5370,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2379,Z6538,Z2379,Z2379⟩,⟨Z3239,(R Z7185 u74 74),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3420,Z7356,(R u65 Z31 65)⟩,⟨Z929,Z4686,Z929,Z929⟩,⟨Z1606,Z5954,Z1606,Z1606⟩,⟨(R (R u52 Z2668 52) u56 56),Z6803,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩⟩,⟨⟨Z290,Z3670,Z7525,Z290⟩,⟨(R Z1145 u85 85),(R (R Z4810 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u108 Z1859 108),Z6158,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2894,Z6930,Z2894,Z2894⟩⟩,⟨⟨Z656,(R (R Z3998 u8 8) u72 72),Z656,Z656⟩,⟨(R Z1357 u74 74),(R (R (R Z4899 u8 8) u56 56) u72 72),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2260 108),Z6345,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3105,Z7071,Z3105,Z3105⟩⟩,⟨⟨(R u111 Z765 111),Z4346,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1505,Z5409,Z1505,Z1505⟩,⟨Z2455,Z6672,Z2455,Z2455⟩,⟨Z3276,(R Z7209 u74 74),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3471,Z7403,(R u65 Z67 65)⟩,⟨(R u91 Z980 91),(R (R Z4750 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1642,Z5984,Z1642,Z1642⟩,⟨Z2762,Z6836,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z411 1),Z3746,(R (R Z7577 u21 21) u85 85),(R u1 Z411 1)⟩,⟨Z1194,(R (R Z4828 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u101 Z1932 101),(R Z6201 u74 74),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2929 57),(R (R Z6960 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z679,(R Z4090 u107 107),Z679,Z679⟩,⟨(R u91 Z1382 91),(R Z5098 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2285 37),(R (R Z6401 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3172,(R (R Z7096 u21 21) u85 85),Z3172,Z3172⟩⟩,⟨⟨(R Z798 u8 8),Z4446,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1521,Z5467,Z1521,Z1521⟩,⟨(R u108 Z2474 108),(R Z6731 u74 74),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3306,(R Z7238 u74 74),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3550,Z7432,(R u99 (R u65 Z130 65) 99)⟩,⟨Z1032,(R (R Z4767 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1658,Z6038,Z1658,Z1658⟩,⟨Z2795,Z6883,Z2795,Z2795⟩⟩,⟨⟨(R u27 Z522 27),Z3820,(R (R Z7620 u21 21) u85 85),(R u27 Z522 27)⟩,⟨Z1231,(R (R Z4852 u8 8) u72 72),Z1231,Z1231⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z6242 u21 21) u85 85),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2946,Z6998,Z2946,Z2946⟩⟩,⟨⟨Z705,Z4162,Z705,Z705⟩,⟨(R u27 Z1399 27),Z5199,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2339,Z6449,Z2339,Z2339⟩,⟨Z3198,Z7134,Z3198,Z3198⟩⟩,⟨⟨Z826,Z4530,Z826,Z826⟩,⟨Z1539,(R Z5600 u107 107),Z1539,Z1539⟩,⟨(R u52 Z2554 52),(R Z6752 u74 74),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3327,(R Z7291 u74 74),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3380,(R (R Z7326 u21 21) u85 85),(R u1 Z16 1)⟩,⟨Z911,(R Z4630 u107 107),Z911,Z911⟩,⟨(R u27 Z1570 27),(R Z5853 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u99 Z2639 99),Z6781,(R u99 Z2639 99),(R u99 Z2639 99)⟩⟩,⟨⟨(R Z193 u72 72),Z3616,(R (R Z7498 u21 21) u85 85),(R Z193 u72 72)⟩,⟨Z1133,(R (R Z4796 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u52 Z1830 52),Z6110,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2841,(R Z6911 u74 74),Z2841,Z2841⟩⟩,⟨⟨(R Z612 u74 74),Z3880,Z7756,(R Z612 u74 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z4880 u8 8) u72 72) u107 107),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2140 u44 44),(R (R Z6300 u21 21) u85 85),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7052 u74 74),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z750 u47 47),Z4274,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1483,Z5377,Z1483,Z1483⟩,⟨(R u111 Z2412 111),Z6566,(R u111 Z2412 111),(R u111 Z2412 111)⟩,⟨(R u111 Z3247 111),(R Z7190 u74 74),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3441,Z7371,(R u1 Z37 1)⟩,⟨Z933,(R Z4714 u56 56),Z933,Z933⟩,⟨Z1621,(R Z5961 u74 74),Z1621,Z1621⟩,⟨Z2700,(R (R Z6808 u21 21) u85 85),Z2700,Z2700⟩⟩,⟨⟨(R Z297 u72 72),Z3692,Z7545,(R Z297 u72 72)⟩,⟨Z1158,(R (R Z4814 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u37 Z1881 37),Z6166,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2901,Z6935,Z2901,Z2901⟩⟩,⟨⟨Z666,(R (R Z4014 u8 8) u72 72),Z666,Z666⟩,⟨(R u27 Z1367 27),(R (R Z4903 u8 8) u72 72),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2264 108),(R (R Z6351 u21 21) u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3132 121),Z7079,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z771,Z4366,Z771,Z771⟩,⟨Z1509,Z5421,Z1509,Z1509⟩,⟨(R u111 (R u108 Z2462 108) 111),Z6715,(R u111 (R u108 Z2462 108) 111),(R u111 (R u108 Z2462 108) 111)⟩,⟨(R Z3289 u56 56),(R (R (R Z7215 u21 21) u74 74) u85 85),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,Z7410,(R u1 Z89 1)⟩,⟨(R u52 Z999 52),(R (R Z4754 u8 8) u72 72),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1646,Z6000,Z1646,Z1646⟩,⟨(R (R Z2777 u38 38) u56 56),Z6845,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z455 u74 74),Z3759,(R (R Z7585 u21 21) u85 85),(R Z455 u74 74)⟩,⟨(R Z1198 u85 85),(R (R (R Z4834 u8 8) u56 56) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1936 101),(R Z6210 u74 74),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2933 121),(R (R Z6968 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z683,(R Z4106 u56 56),Z683,Z683⟩,⟨(R u91 Z1387 91),Z5125,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2307 101),(R (R Z6406 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3179,(R (R Z7104 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z804,Z4466,Z804,Z804⟩,⟨Z1526,Z5494,Z1526,Z1526⟩,⟨(R u108 Z2478 108),(R (R Z6735 u21 21) u85 85),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3310,(R Z7251 u74 74),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3570,Z7447,(R Z163 u8 8)⟩,⟨(R Z1039 u116 116),(R (R Z4771 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1733 u38 38),(R (R Z6052 u21 21) u85 85),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2799,(R (R Z6888 u21 21) u85 85),Z2799,Z2799⟩⟩,⟨⟨(R u91 Z550 91),Z3833,Z7637,(R u91 Z550 91)⟩,⟨Z1240,(R (R Z4857 u8 8) u72 72),Z1240,Z1240⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6252,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2951 57),Z7014,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z712,Z4178,Z712,Z712⟩,⟨(R u27 Z1403 27),(R Z5323 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2348,Z6464,Z2348,Z2348⟩,⟨Z3202,Z7160,Z3202,Z3202⟩⟩,⟨⟨(R Z852 u21 21),Z4546,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1544,Z5674,Z1544,Z1544⟩,⟨Z2573,(R Z6758 u74 74),Z2573,Z2573⟩,⟨Z3339,Z7297,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3386,Z7335,(R u65 Z20 65)⟩,⟨Z920,Z4650,Z920,Z920⟩,⟨(R u91 Z1585 91),(R Z5863 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2651 52),Z6787,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3633,Z7506,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1137,(R (R Z4801 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u99 Z1845 99),Z6122,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2853 u103 103),Z6917,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z640,Z3886,Z7805,Z640⟩,⟨Z1329,(R (R Z4886 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u108 Z2154 108),Z6317,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7057,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u111 Z754 111),Z4294,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨Z1496,Z5397,Z1496,Z1496⟩,⟨(R u111 (R (R Z2430 u103 103) u107 107) 111),Z6608,(R u111 (R (R Z2430 u103 103) u107 107) 111),(R u111 (R (R Z2430 u103 103) u107 107) 111)⟩,⟨Z3259,(R Z7196 u74 74),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3449,Z7385,(R u1 Z41 1)⟩,⟨(R u27 Z941 27),Z4730,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1626,Z5968,Z1626,Z1626⟩,⟨(R u101 Z2732 101),(R (R Z6816 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3713,Z7564,(R Z322 u8 8)⟩,⟨(R Z1170 u21 21),(R (R Z4820 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6178 u74 74),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2908 u116 116),Z6943,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z671,(R (R (R Z4034 u8 8) u56 56) u72 72),Z671,Z671⟩,⟨(R u27 Z1373 27),Z5078,(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R u108 Z2268 108),Z6358,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3142 121),Z7083,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z781,Z4402,Z781,Z781⟩,⟨Z1513,Z5432,Z1513,Z1513⟩,⟨(R u111 (R u108 Z2466 108) 111),Z6719,(R u111 (R u108 Z2466 108) 111),(R u111 (R u108 Z2466 108) 111)⟩,⟨Z3297,(R (R (R Z7221 u21 21) u74 74) u85 85),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,(R (R Z7415 u21 21) u85 85),(R u65 Z115 65)⟩,⟨(R u52 Z1008 52),(R (R Z4758 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1650,Z6018,Z1650,Z1650⟩,⟨Z2784,Z6860,Z2784,Z2784⟩⟩,⟨⟨Z475,Z3799,(R (R Z7591 u21 21) u85 85),Z475⟩,⟨Z1202,(R (R Z4839 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u101 Z1940 101),(R Z6224 u74 74),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2938 121),Z6974,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z687,Z4126,Z687,Z687⟩,⟨(R u91 Z1391 91),Z5151,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u111 (R u101 Z2316 101) 111),(R (R Z6420 u21 21) u85 85),(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,⟨Z3184,Z7112,Z3184,Z3184⟩⟩,⟨⟨Z810,Z4494,Z810,Z810⟩,⟨Z1530,Z5546,Z1530,Z1530⟩,⟨(R u121 Z2516 121),Z6742,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3314,(R Z7266 u74 74),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3578,Z7465,(R Z167 u8 8)⟩,⟨Z1106,(R (R Z4782 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1752,Z6062,Z1752,Z1752⟩,⟨Z2803,Z6895,Z2803,Z2803⟩⟩,⟨⟨Z576,Z3858,Z7649,Z576⟩,⟨Z1249,(R (R Z4861 u8 8) u72 72),Z1249,Z1249⟩,⟨(R (R Z2060 u72 72) u103 103),Z6263,(R (R Z2060 u72 72) u103 103),(R (R Z2060 u72 72) u103 103)⟩,⟨(R u57 Z2956 57),Z7026,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z719 u74 74),Z4202,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1423 91),Z5333,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2354 u38 38),Z6472,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3206,(R Z7173 u74 74),Z3206,Z3206⟩⟩,⟨⟨Z883,Z4570,Z883,Z883⟩,⟨Z1548,(R Z5748 u56 56),Z1548,Z1548⟩,⟨Z2585,Z6764,Z2585,Z2585⟩,⟨Z3345,(R (R Z7307 u21 21) u85 85),Z3345,Z3345⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,Z7314,(R u1 Z6 1)⟩,⟨Z904,Z4598,Z904,Z904⟩,⟨(R u27 Z1554 27),Z5776,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2590 u116 116),Z6769,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨Z182,Z3596,Z7486,Z182⟩,⟨Z1111,(R (R Z4788 u8 8) u72 72),Z1111,Z1111⟩,⟨(R Z1763 u97 97),Z6090,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z2829 u56 56),(R Z6902 u74 74),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z596,Z3866,Z7676,Z596⟩,⟨Z1254,(R (R Z4869 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u121 Z2100 121),Z6285,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2977 121),(R (R (R Z7040 u21 21) u74 74) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z724,Z4246,Z724,Z724⟩,⟨(R u91 Z1428 91),Z5354,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2376,Z6509,Z2376,Z2376⟩,⟨Z3211,(R Z7178 u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3415,Z7350,(R u65 Z26 65)⟩,⟨Z925,Z4670,Z925,Z925⟩,⟨(R u91 Z1596 91),Z5894,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2662 52),Z6796,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3661,Z7516,(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1142 u85 85),(R (R Z4806 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u108 (R u99 Z1853 99) 108),Z6130,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨Z2888,Z6924,Z2888,Z2888⟩⟩,⟨⟨Z648,(R (R Z3986 u8 8) u72 72),Z7817,Z648⟩,⟨(R Z1354 u74 74),(R (R Z4892 u8 8) u72 72),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2193 u44 44) u47 47),Z6338,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,⟨(R u108 Z3094 108),Z7068,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u111 Z760 111),Z4322,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1502,(R Z5404 u56 56),Z1502,Z1502⟩,⟨Z2449,Z6664,Z2449,Z2449⟩,⟨Z3270,(R Z7204 u74 74),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,Z7399,(R u65 Z62 65)⟩,⟨(R u91 Z970 91),(R (R Z4740 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1636,(R (R Z5978 u21 21) u85 85),Z1636,Z1636⟩,⟨Z2753,Z6826,Z2753,Z2753⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3742,(R (R Z7572 u21 21) u85 85),(R (R Z349 u72 72) u103 103)⟩,⟨Z1183,(R (R Z4825 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u101 Z1902 101),(R Z6186 u74 74),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2918 57),Z6948,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z676,Z4062,Z676,Z676⟩,⟨(R u91 Z1379 91),Z5089,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 (R Z2274 u107 107) 108),Z6390,(R u108 (R Z2274 u107 107) 108),(R u108 (R Z2274 u107 107) 108)⟩,⟨Z3155,Z7093,Z3155,Z3155⟩⟩,⟨⟨Z790,Z4434,Z790,Z790⟩,⟨Z1518,Z5458,Z1518,Z1518⟩,⟨(R u111 Z2471 111),Z6728,(R u111 Z2471 111),(R u111 Z2471 111)⟩,⟨Z3303,(R Z7232 u74 74),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3542,Z7426,(R u65 Z126 65)⟩,⟨Z1026,(R (R (R Z4764 u8 8) u56 56) u72 72),Z1026,Z1026⟩,⟨Z1655,Z6030,Z1655,Z1655⟩,⟨Z2792,Z6873,Z2792,Z2792⟩⟩,⟨⟨Z485,Z3816,(R (R Z7609 u21 21) u85 85),Z485⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4847 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z1974 37),Z6237,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2943 121),Z6986,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z699,Z4146,Z699,Z699⟩,⟨(R u27 Z1396 27),Z5177,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2332,(R (R Z6442 u21 21) u85 85),Z2332,Z2332⟩,⟨Z3194,Z7126,Z3194,Z3194⟩⟩,⟨⟨Z822,Z4518,Z822,Z822⟩,⟨Z1536,(R Z5581 u56 56),Z1536,Z1536⟩,⟨Z2541,(R Z6749 u74 74),Z2541,Z2541⟩,⟨Z3321,(R Z7281 u74 74),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3375,(R (R Z7321 u21 21) u85 85),(R u1 Z10 1)⟩,⟨Z908,Z4618,Z908,Z908⟩,⟨(R u27 Z1564 27),Z5805,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2594,Z6777,Z2594,Z2594⟩⟩,⟨⟨(R Z190 u72 72),Z3613,(R (R Z7491 u21 21) u85 85),(R Z190 u72 72)⟩,⟨Z1115,(R (R Z4793 u8 8) u72 72),Z1115,Z1115⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z6100,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨Z2834,(R Z6906 u74 74),Z2834,Z2834⟩⟩,⟨⟨(R u108 Z609 108),Z3875,Z7742,(R u108 Z609 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z4876 u8 8) u72 72) u107 107),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2135,(R (R Z6297 u21 21) u85 85),Z2135,Z2135⟩,⟨(R u121 Z2981 121),(R Z7045 u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z735,Z4262,Z735,Z735⟩,⟨Z1470,Z5371,Z1470,Z1470⟩,⟨Z2380,Z6546,Z2380,Z2380⟩,⟨(R u111 Z3240 111),(R Z7187 u74 74),(R u111 Z3240 111),(R u111 Z3240 111)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3432,Z7359,(R (R u65 Z34 65) u97 97)⟩,⟨Z930,Z4690,Z930,Z930⟩,⟨Z1614,Z5956,Z1614,Z1614⟩,⟨(R (R u52 Z2670 52) u56 56),Z6804,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨(R Z294 u72 72),Z3689,Z7530,(R Z294 u72 72)⟩,⟨(R Z1146 u85 85),(R (R Z4811 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u108 Z1862 108),Z6160,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2895,Z6931,Z2895,Z2895⟩⟩,⟨⟨Z657,(R (R Z4002 u8 8) u72 72),Z657,Z657⟩,⟨(R Z1358 u74 74),(R (R (R Z4900 u8 8) u56 56) u72 72),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2261 108),Z6348,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3106 57),Z7072,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u111 Z766 111),Z4350,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1506,(R Z5412 u56 56),Z1506,Z1506⟩,⟨(R (R Z2457 u44 44) u47 47),Z6706,(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩,⟨Z3277,(R Z7212 u74 74),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3472,Z7405,(R u65 Z68 65)⟩,⟨(R u91 Z982 91),(R (R Z4751 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1643,Z5986,Z1643,Z1643⟩,⟨Z2771,Z6837,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z443 65),Z3749,(R (R Z7578 u21 21) u85 85),(R u65 Z443 65)⟩,⟨(R Z1195 u85 85),(R (R Z4829 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1933 101),(R Z6202 u74 74),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u121 Z2930 121),(R (R Z6961 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z680,Z4094,Z680,Z680⟩,⟨(R u91 Z1383 91),Z5100,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2294 37),(R (R Z6402 u21 21) u85 85),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3173,(R (R Z7097 u21 21) u85 85),Z3173,Z3173⟩⟩,⟨⟨(R Z799 u8 8),Z4450,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1522,(R Z5469 u56 56),Z1522,Z1522⟩,⟨Z2475,Z6732,Z2475,Z2475⟩,⟨Z3307,(R Z7242 u74 74),Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z141,Z3563,Z7438,Z141⟩,⟨Z1036,(R (R Z4768 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6042,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2796,(R Z6884 u74 74),Z2796,Z2796⟩⟩,⟨⟨(R u27 Z531 27),Z3823,(R (R Z7621 u21 21) u85 85),(R u27 Z531 27)⟩,⟨Z1234,(R (R Z4853 u8 8) u72 72),Z1234,Z1234⟩,⟨(R (R Z2033 u8 8) u38 38),Z6245,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2947 57),Z6999,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z706,Z4166,Z706,Z706⟩,⟨(R u27 Z1400 27),Z5282,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2341,Z6450,Z2341,Z2341⟩,⟨Z3199,Z7135,Z3199,Z3199⟩⟩,⟨⟨(R Z827 u72 72),Z4534,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1540,Z5606,Z1540,Z1540⟩,⟨(R u52 Z2555 52),(R Z6753 u74 74),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3331,(R Z7292 u74 74),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3382,(R (R Z7329 u21 21) u85 85),(R u1 Z17 1)⟩,⟨Z913,(R (R Z4634 u56 56) u107 107),Z913,Z913⟩,⟨(R u27 Z1572 27),Z5854,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2642 u116 116),Z6782,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3619,(R (R Z7499 u21 21) u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1134,(R (R Z4797 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1831,Z6114,Z1831,Z1831⟩,⟨Z2843,(R Z6914 u74 74),Z2843,Z2843⟩⟩,⟨⟨Z618,Z3881,Z7757,Z618⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z4881 u8 8) u72 72) u107 107),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2144 108),Z6301,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7054,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z751,Z4278,Z751,Z751⟩,⟨Z1489,(R Z5378 u56 56),Z1489,Z1489⟩,⟨(R u111 Z2418 111),Z6568,(R u111 Z2418 111),(R u111 Z2418 111)⟩,⟨(R u111 Z3251 111),(R Z7191 u74 74),(R u111 Z3251 111),(R u111 Z3251 111)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3443,Z7374,(R u1 Z38 1)⟩,⟨Z934,(R Z4718 u56 56),Z934,Z934⟩,⟨Z1622,(R Z5962 u74 74),Z1622,Z1622⟩,⟨(R u37 Z2703 37),(R (R Z6810 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z298,Z3694,Z7554,Z298⟩,⟨Z1167,(R (R Z4815 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u37 Z1882 37),(R Z6169 u74 74),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2905,Z6936,Z2905,Z2905⟩⟩,⟨⟨Z668,(R (R (R Z4018 u8 8) u72 72) u107 107),Z668,Z668⟩,⟨(R u27 Z1368 27),Z5073,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2265 108),Z6354,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3136 121),Z7080,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z777,Z4374,Z777,Z777⟩,⟨Z1510,Z5426,Z1510,Z1510⟩,⟨(R u111 Z2463 111),Z6716,(R u111 Z2463 111),(R u111 Z2463 111)⟩,⟨Z3291,(R (R (R Z7216 u21 21) u74 74) u85 85),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3491,(R (R Z7411 u21 21) u85 85),(R u1 Z90 1)⟩,⟨Z1001,(R (R Z4755 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1647,Z6005,Z1647,Z1647⟩,⟨(R Z2778 u38 38),Z6846,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z466,Z3760,(R (R Z7586 u21 21) u85 85),Z466⟩,⟨Z1199,(R (R Z4835 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u101 Z1937 101),(R Z6221 u74 74),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2934 121),(R (R Z6969 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z684,Z4114,Z684,Z684⟩,⟨(R u91 Z1388 91),Z5127,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2310 101),(R (R Z6410 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3180,(R (R Z7105 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z806,Z4470,Z806,Z806⟩,⟨Z1527,Z5496,Z1527,Z1527⟩,⟨(R u108 Z2479 108),Z6736,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3311,(R Z7254 u74 74),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3572,Z7451,(R Z164 u8 8)⟩,⟨(R Z1040 u116 116),(R (R Z4774 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1734 u38 38),Z6054,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2800,Z6889,Z2800,Z2800⟩⟩,⟨⟨(R u91 Z555 91),Z3837,Z7641,(R u91 Z555 91)⟩,⟨Z1242,(R (R Z4858 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2054,Z6254,Z2054,Z2054⟩,⟨(R u57 Z2952 57),Z7015,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z713,Z4182,Z713,Z713⟩,⟨(R u27 Z1404 27),Z5327,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2350 u38 38),Z6469,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3203,Z7161,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z859 65),Z4550,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1545,Z5677,Z1545,Z1545⟩,⟨Z2574,(R Z6761 u74 74),Z2574,Z2574⟩,⟨Z3340,Z7299,Z3340,Z3340⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,Z7337,(R u65 Z21 65)⟩,⟨Z921,Z4654,Z921,Z921⟩,⟨(R u91 Z1586 91),(R Z5869 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2655 52),Z6790,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3635,Z7509,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1138,(R (R Z4802 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6124,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R Z2855 u103 103),(R (R Z6919 u21 21) u85 85),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z643,Z3891,Z7806,Z643⟩,⟨Z1330,(R (R Z4887 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u108 Z2155 108),Z6318,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7058,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z755,(R Z4298 u56 56),Z755,Z755⟩,⟨(R Z1498 u85 85),Z5400,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u111 (R Z2432 u103 103) 111),Z6618,(R u111 (R Z2432 u103 103) 111),(R u111 (R Z2432 u103 103) 111)⟩,⟨Z3264,(R Z7199 u74 74),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,Z7386,(R u1 Z42 1)⟩,⟨(R u27 Z947 27),(R (R Z4733 u8 8) u72 72),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1627,Z5970,Z1627,Z1627⟩,⟨(R u101 Z2734 101),(R (R Z6817 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3716,Z7566,(R Z323 u8 8)⟩,⟨(R Z1174 u21 21),(R (R Z4821 u8 8) u72 72),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1891 101),(R (R (R Z6181 u21 21) u74 74) u85 85),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2909,Z6944,Z2909,Z2909⟩⟩,⟨⟨Z672,(R (R Z4038 u8 8) u72 72),Z672,Z672⟩,⟨(R u27 Z1375 27),Z5081,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u108 Z2269 108),Z6362,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3143 121),Z7084,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z783,Z4414,Z783,Z783⟩,⟨Z1514,Z5437,Z1514,Z1514⟩,⟨(R u111 (R u108 Z2467 108) 111),Z6720,(R u111 (R u108 Z2467 108) 111),(R u111 (R u108 Z2467 108) 111)⟩,⟨Z3298,(R (R (R Z7224 u21 21) u74 74) u85 85),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3527,(R (R Z7417 u21 21) u85 85),(R u65 Z116 65)⟩,⟨(R u52 Z1009 52),(R (R Z4759 u8 8) u72 72),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1651,Z6020,Z1651,Z1651⟩,⟨Z2786,Z6861,Z2786,Z2786⟩⟩,⟨⟨Z480,Z3810,(R (R Z7594 u21 21) u85 85),Z480⟩,⟨Z1203,(R (R Z4842 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u101 Z1941 101),(R Z6227 u74 74),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2939 121),Z6976,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z688,Z4130,Z688,Z688⟩,⟨(R u91 Z1392 91),Z5154,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u111 (R u101 Z2317 101) 111),(R (R Z6425 u21 21) u85 85),(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,⟨Z3186,Z7115,Z3186,Z3186⟩⟩,⟨⟨Z813,(R Z4498 u56 56),Z813,Z813⟩,⟨Z1532,Z5548,Z1532,Z1532⟩,⟨(R u121 Z2519 121),Z6745,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3315,(R Z7269 u74 74),Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z175,Z3579,Z7466,Z175⟩,⟨Z1107,(R (R Z4784 u8 8) u72 72),Z1107,Z1107⟩,⟨(R Z1759 u97 97),Z6063,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2804,Z6898,Z2804,Z2804⟩⟩,⟨⟨(R Z588 u44 44),Z3859,Z7661,(R Z588 u44 44)⟩,⟨(R Z1250 u72 72),(R (R Z4862 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R Z2061 u72 72) u103 103),Z6264,(R (R Z2061 u72 72) u103 103),(R (R Z2061 u72 72) u103 103)⟩,⟨(R u121 Z2973 121),Z7035,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4206,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1424 91),Z5334,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2355 u38 38),Z6485,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3207,(R Z7174 u74 74),Z3207,Z3207⟩⟩,⟨⟨Z894,Z4582,Z894,Z894⟩,⟨Z1549,(R Z5749 u56 56),Z1549,Z1549⟩,⟨Z2586,Z6765,Z2586,Z2586⟩,⟨Z3351,Z7308,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3359,Z7318,(R u1 Z7 1)⟩,⟨Z905,Z4602,Z905,Z905⟩,⟨(R u27 Z1558 27),Z5780,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2591 u116 116),Z6771,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z187,Z3602,Z7488,Z187⟩,⟨Z1112,(R (R Z4789 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u99 Z1801 99),Z6094,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R Z2830 u56 56),(R Z6903 u74 74),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u108 Z598 108),Z3868,Z7720,(R u108 Z598 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4870 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2112 u97 97) u107 107),Z6289,(R (R Z2112 u97 97) u107 107),(R (R Z2112 u97 97) u107 107)⟩,⟨(R u121 Z2978 121),(R Z7041 u74 74),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z726,Z4250,Z726,Z726⟩,⟨(R u91 Z1429 91),Z5366,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2377,Z6525,Z2377,Z2377⟩,⟨Z3233,(R Z7180 u74 74),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3417,Z7351,(R u65 Z28 65)⟩,⟨Z926,Z4674,Z926,Z926⟩,⟨(R u91 Z1597 91),(R (R Z5902 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2663 52),Z6798,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3663,Z7520,(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1143 u85 85),(R (R Z4807 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u108 Z1855 108),Z6131,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2889,Z6926,Z2889,Z2889⟩⟩,⟨⟨Z650,(R (R Z3990 u8 8) u72 72),Z7840,Z650⟩,⟨Z1355,(R (R (R Z4894 u8 8) u56 56) u72 72),Z1355,Z1355⟩,⟨(R (R Z2194 u35 35) u44 44),Z6339,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨(R u108 Z3097 108),(R (R Z7069 u21 21) u85 85),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z761,Z4326,Z761,Z761⟩,⟨Z1503,Z5405,Z1503,Z1503⟩,⟨Z2450,Z6666,Z2450,Z2450⟩,⟨Z3271,(R Z7205 u74 74),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3469,Z7400,(R u65 Z64 65)⟩,⟨(R u91 Z971 91),(R (R Z4741 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1640,(R (R Z5980 u21 21) u85 85),Z1640,Z1640⟩,⟨Z2758,Z6829,Z2758,Z2758⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3743,(R (R Z7575 u21 21) u85 85),(R (R Z350 u72 72) u103 103)⟩,⟨Z1184,(R (R Z4826 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u101 Z1903 101),(R Z6189 u74 74),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2924 57),Z6953,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z677,Z4070,Z677,Z677⟩,⟨(R u91 Z1380 91),Z5090,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2275 108),Z6394,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3158,Z7094,Z3158,Z3158⟩⟩,⟨⟨Z793,(R Z4438 u107 107),Z793,Z793⟩,⟨Z1519,Z5461,Z1519,Z1519⟩,⟨(R u108 Z2472 108),Z6729,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3304,(R Z7235 u74 74),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3545,Z7428,(R u99 (R u65 Z127 65) 99)⟩,⟨Z1027,(R (R Z4765 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1656,Z6031,Z1656,Z1656⟩,⟨Z2793,Z6881,Z2793,Z2793⟩⟩,⟨⟨Z512,Z3817,(R (R Z7610 u21 21) u85 85),Z512⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4849 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2011,Z6238,Z2011,Z2011⟩,⟨(R u121 Z2944 121),Z6990,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z700,Z4150,Z700,Z700⟩,⟨(R u27 Z1397 27),Z5180,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2335,(R (R Z6445 u21 21) u85 85),Z2335,Z2335⟩,⟨Z3195,Z7129,Z3195,Z3195⟩⟩,⟨⟨(R Z824 u72 72),(R Z4522 u107 107),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1537,Z5587,Z1537,Z1537⟩,⟨(R u52 Z2544 52),(R Z6750 u74 74),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3322,(R Z7282 u74 74),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3376,(R (R Z7322 u21 21) u85 85),(R u1 Z11 1)⟩,⟨Z909,(R Z4622 u107 107),Z909,Z909⟩,⟨(R u27 Z1565 27),(R Z5839 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u99 Z2632 99),Z6779,(R u99 Z2632 99),(R u99 Z2632 99)⟩⟩,⟨⟨Z191,Z3614,(R (R Z7493 u21 21) u85 85),Z191⟩,⟨(R Z1117 u21 21),(R (R Z4794 u8 8) u72 72),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R (R (R u99 (R Z1817 u97 97) 99) u103 103) u107 107),(R Z6102 u74 74),(R (R (R u99 (R Z1817 u97 97) 99) u103 103) u107 107),(R (R (R u99 (R Z1817 u97 97) 99) u103 103) u107 107)⟩,⟨Z2837,(R Z6907 u74 74),Z2837,Z2837⟩⟩,⟨⟨(R u108 Z610 108),Z3876,Z7746,(R u108 Z610 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z4877 u8 8) u72 72) u107 107),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2136,(R (R Z6298 u21 21) u85 85),Z2136,Z2136⟩,⟨(R u121 Z2982 121),(R Z7050 u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z747 u47 47),Z4266,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R Z1472 u21 21),Z5372,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2381,Z6558,Z2381,Z2381⟩,⟨(R u111 Z3245 111),(R Z7188 u74 74),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩⟩,⟨⟨⟨Z35,Z3433,Z7360,Z35⟩,⟨Z931,Z4702,Z931,Z931⟩,⟨Z1616,Z5958,Z1616,Z1616⟩,⟨(R (R u52 Z2672 52) u56 56),(R (R Z6806 u21 21) u85 85),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨(R Z295 u72 72),Z3690,Z7540,(R Z295 u72 72)⟩,⟨Z1148,(R (R Z4812 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u37 Z1879 37),Z6162,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2899,(R (R Z6933 u21 21) u85 85),Z2899,Z2899⟩⟩,⟨⟨Z660,(R (R Z4006 u8 8) u72 72),Z660,Z660⟩,⟨(R u27 Z1362 27),(R (R Z4901 u8 8) u72 72),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2262 108),(R (R Z6349 u21 21) u85 85),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3112 57),Z7074,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u111 Z768 111),(R Z4354 u56 56),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1507,Z5415,Z1507,Z1507⟩,⟨(R (R Z2458 u44 44) u47 47),Z6713,(R (R Z2458 u44 44) u47 47),(R (R Z2458 u44 44) u47 47)⟩,⟨Z3280,(R Z7213 u74 74),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3475,Z7408,(R u65 Z71 65)⟩,⟨Z985,(R (R Z4752 u8 8) u72 72),Z985,Z985⟩,⟨Z1644,Z5990,Z1644,Z1644⟩,⟨(R (R Z2774 u38 38) u56 56),Z6840,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3756,(R (R Z7580 u21 21) u85 85),(R u65 Z447 65)⟩,⟨(R Z1196 u85 85),(R (R Z4831 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1934 101),(R Z6204 u74 74),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2931 121),(R (R Z6963 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z681,Z4098,Z681,Z681⟩,⟨(R u91 Z1384 91),Z5115,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2296 37),(R (R Z6404 u21 21) u85 85),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3174,(R (R Z7099 u21 21) u85 85),Z3174,Z3174⟩⟩,⟨⟨(R Z801 u8 8),(R Z4454 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1524,(R Z5481 u107 107),Z1524,Z1524⟩,⟨Z2476,Z6733,Z2476,Z2476⟩,⟨Z3308,(R Z7245 u74 74),Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z161,Z3564,Z7442,Z161⟩,⟨(R Z1037 u116 116),(R (R Z4769 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1712,Z6046,Z1712,Z1712⟩,⟨Z2797,Z6886,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z541 91),Z3824,(R (R Z7622 u21 21) u85 85),(R u91 Z541 91)⟩,⟨Z1236,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1236,Z1236⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6249,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2949 57),Z7000,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z707,Z4170,Z707,Z707⟩,⟨(R u27 Z1401 27),(R Z5294 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2342,Z6461,Z2342,Z2342⟩,⟨Z3200,Z7136,Z3200,Z3200⟩⟩,⟨⟨(R Z828 u72 72),(R Z4538 u56 56),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1541,(R Z5625 u107 107),Z1541,Z1541⟩,⟨(R u52 Z2557 52),(R Z6754 u74 74),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3333,(R (R Z7294 u21 21) u85 85),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3384,Z7332,(R u1 Z18 1)⟩,⟨Z914,(R Z4642 u107 107),Z914,Z914⟩,⟨(R u91 Z1580 91),(R Z5857 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2649 52),Z6783,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3620,Z7502,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1135,(R (R Z4799 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u52 Z1834 52),(R (R Z6117 u21 21) u85 85),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2845,(R Z6915 u74 74),Z2845,Z2845⟩⟩,⟨⟨Z621,Z3882,Z7758,Z621⟩,⟨Z1307,(R (R Z4883 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u108 Z2145 108),Z6303,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7055 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z752,Z4286,Z752,Z752⟩,⟨(R Z1494 u85 85),Z5379,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u111 Z2424 111),Z6605,(R u111 Z2424 111),(R u111 Z2424 111)⟩,⟨Z3252,(R Z7192 u74 74),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3445,Z7375,(R u1 Z39 1)⟩,⟨Z935,Z4722,Z935,Z935⟩,⟨Z1623,(R Z5964 u74 74),Z1623,Z1623⟩,⟨(R u37 Z2714 37),(R (R Z6812 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z300,Z3696,Z7555,Z300⟩,⟨Z1168,(R (R Z4816 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u37 Z1883 37),(R Z6170 u74 74),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2906 u116 116),Z6938,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z669,(R (R Z4022 u8 8) u72 72),Z669,Z669⟩,⟨(R u27 Z1369 27),Z5076,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2266 108),Z6356,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3137 121),Z7081,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z778,(R Z4390 u107 107),Z778,Z778⟩,⟨Z1511,Z5428,Z1511,Z1511⟩,⟨(R u111 Z2464 111),Z6717,(R u111 Z2464 111),(R u111 Z2464 111)⟩,⟨Z3292,(R (R (R Z7217 u21 21) u74 74) u85 85),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,(R (R Z7412 u21 21) u85 85),(R u1 Z91 1)⟩,⟨(R u52 Z1002 52),(R (R Z4756 u8 8) u72 72),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1648,Z6006,Z1648,Z1648⟩,⟨(R (R Z2779 u38 38) u56 56),Z6847,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z471,Z3762,(R (R Z7587 u21 21) u85 85),Z471⟩,⟨(R Z1200 u85 85),(R (R Z4836 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1938 101),(R Z6222 u74 74),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2935 121),(R (R Z6970 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z685,Z4118,Z685,Z685⟩,⟨(R u91 Z1389 91),Z5136,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2311 101),(R (R Z6417 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3181,(R (R Z7106 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z807,(R Z4482 u107 107),Z807,Z807⟩,⟨Z1528,Z5507,Z1528,Z1528⟩,⟨(R u108 Z2480 108),Z6737,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3312,(R Z7255 u74 74),Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z165,Z3574,Z7452,Z165⟩,⟨(R Z1041 u116 116),(R (R Z4777 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1735 u38 38),Z6058,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2801,Z6890,Z2801,Z2801⟩⟩,⟨⟨(R Z560 u107 107),Z3840,Z7644,(R Z560 u107 107)⟩,⟨Z1245,(R (R Z4859 u8 8) u72 72),Z1245,Z1245⟩,⟨(R Z2058 u103 103),Z6261,(R Z2058 u103 103),(R Z2058 u103 103)⟩,⟨(R u57 Z2953 57),Z7024,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z717,Z4186,Z717,Z717⟩,⟨(R u91 Z1421 91),Z5328,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2351 u38 38),Z6470,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3204,Z7170,Z3204,Z3204⟩⟩,⟨⟨(R u65 Z866 65),(R Z4558 u107 107),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1546,Z5740,Z1546,Z1546⟩,⟨Z2577,(R Z6762 u74 74),Z2577,Z2577⟩,⟨Z3341,Z7301,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,Z7340,(R u65 Z22 65)⟩,⟨Z922,(R Z4658 u56 56),Z922,Z922⟩,⟨(R u91 Z1590 91),(R Z5870 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2656 52),Z6791,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3637,Z7510,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1139,(R (R Z4803 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u99 Z1848 99),Z6126,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2856 u103 103),Z6920,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z644,(R (R Z3974 u8 8) u72 72),Z7807,Z644⟩,⟨Z1331,(R (R Z4888 u8 8) u72 72),Z1331,Z1331⟩,⟨(R u108 Z2157 108),Z6325,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7060,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u111 Z757 111),Z4306,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨(R Z1499 u85 85),Z5401,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u111 (R (R Z2433 u103 103) u107 107) 111),Z6620,(R u111 (R (R Z2433 u103 103) u107 107) 111),(R u111 (R (R Z2433 u103 103) u107 107) 111)⟩,⟨Z3265,(R Z7200 u74 74),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,Z7387,(R u1 Z43 1)⟩,⟨(R u27 Z954 27),(R (R Z4735 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1629,Z5972,Z1629,Z1629⟩,⟨(R u101 Z2738 101),Z6819,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3719,(R (R Z7567 u21 21) u85 85),(R Z324 u8 8)⟩,⟨Z1180,(R (R (R Z4822 u8 8) u56 56) u72 72),Z1180,Z1180⟩,⟨(R u101 Z1892 101),(R (R (R Z6182 u21 21) u74 74) u85 85),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2910 u116 116),Z6945,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z673,(R (R Z4042 u8 8) u72 72),Z673,Z673⟩,⟨(R u27 Z1376 27),Z5082,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 (R Z2270 u107 107) 108),Z6369,(R u108 (R Z2270 u107 107) 108),(R u108 (R Z2270 u107 107) 108)⟩,⟨(R u121 Z3144 121),Z7085,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z784,Z4422,Z784,Z784⟩,⟨Z1515,Z5441,Z1515,Z1515⟩,⟨(R u111 (R u108 Z2468 108) 111),Z6721,(R u111 (R u108 Z2468 108) 111),(R u111 (R u108 Z2468 108) 111)⟩,⟨Z3299,(R (R (R Z7225 u21 21) u74 74) u85 85),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3530,(R (R Z7420 u21 21) u85 85),(R u65 Z117 65)⟩,⟨Z1016,(R (R (R Z4760 u8 8) u72 72) u107 107),Z1016,Z1016⟩,⟨Z1652,Z6022,Z1652,Z1652⟩,⟨Z2788,Z6862,Z2788,Z2788⟩⟩,⟨⟨Z481,Z3811,(R (R Z7595 u21 21) u85 85),Z481⟩,⟨Z1206,(R (R Z4843 u8 8) u72 72),Z1206,Z1206⟩,⟨Z1957,(R Z6229 u74 74),Z1957,Z1957⟩,⟨(R u121 Z2940 121),Z6979,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z689,Z4134,Z689,Z689⟩,⟨(R u91 Z1393 91),Z5159,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2320 101),(R (R Z6426 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3188,Z7116,Z3188,Z3188⟩⟩,⟨⟨Z815,Z4506,Z815,Z815⟩,⟨Z1533,Z5572,Z1533,Z1533⟩,⟨(R u121 Z2525 121),Z6746,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3316,(R Z7270 u74 74),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z176,Z3589,Z7467,Z176⟩,⟨Z1108,(R (R Z4785 u8 8) u72 72),Z1108,Z1108⟩,⟨(R Z1760 u97 97),Z6070,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2805,Z6899,Z2805,Z2805⟩⟩,⟨⟨(R Z589 u44 44),Z3860,Z7664,(R Z589 u44 44)⟩,⟨(R Z1251 u72 72),(R (R (R Z4864 u8 8) u56 56) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2062 u72 72) u103 103),Z6269,(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨(R u121 Z2974 121),(R Z7037 u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z721,Z4210,Z721,Z721⟩,⟨(R u91 Z1425 91),Z5335,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2367,Z6488,Z2367,Z2367⟩,⟨Z3208,(R (R (R Z7175 u21 21) u74 74) u85 85),Z3208,Z3208⟩⟩,⟨⟨Z896,Z4586,Z896,Z896⟩,⟨Z1550,Z5768,Z1550,Z1550⟩,⟨Z2587,(R (R Z6766 u21 21) u85 85),Z2587,Z2587⟩,⟨Z3352,Z7309,Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35798 ok35798)
