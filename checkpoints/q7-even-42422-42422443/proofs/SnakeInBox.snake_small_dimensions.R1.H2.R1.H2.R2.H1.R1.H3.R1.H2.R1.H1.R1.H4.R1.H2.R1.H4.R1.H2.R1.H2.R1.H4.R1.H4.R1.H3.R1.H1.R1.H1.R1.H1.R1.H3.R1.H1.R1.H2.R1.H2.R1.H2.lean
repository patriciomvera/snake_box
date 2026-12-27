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
private def s14107 : Store4 := (node (node (node (node (node (lf 57349) (lf 4362543145) (lf 70926889590849) (lf 114359947362336)) (node (lf 14161240211) (lf 127556839325832) (lf 3293515) (lf 8191147090228696973344)) (node (lf 1318945) (lf 6510338129) (lf 13423296570) (lf 1318945)) (node (lf 4094009381) (lf 17248919785) (lf 140746616209416) (lf 4094009381))) (node (node (lf 1335443) (lf 137451705696443) (lf 3326221) (lf 122057602613296)) (node (lf 101165808427158) (lf 1712209) (lf 3342687) (lf 122056797306916)) (node (lf 319523) (lf 141302345474209) (lf 900814493943431196) (lf 319523)) (node (lf 103915728511141) (lf 2007267) (lf 122055186694156) (lf 103915728511141))) (node (node (lf 9597689991) (lf 17114341567) (lf 3195173) (lf 1933420)) (node (lf 33537319477275) (lf 118211594469526) (lf 3342703) (lf 108864268189756)) (node (lf 1384489) (lf 61029942616135) (lf 9371954913417183887446) (lf 1384489)) (node (lf 4228243471) (lf 8389615707) (lf 127552744914956) (lf 4228243471))) (node (node (lf 1155085) (lf 9445602264933595480224) (lf 3473719) (lf 90170288537626)) (node (lf 121508719730829) (lf 12839492374438441861148) (lf 1135030259721961539) (lf 130856648556636)) (node (lf 128104447385737) (lf 1941613) (lf 122054918258696) (lf 128104447385737)) (node (lf 11879702701) (lf 139104127525053) (lf 108861181181966) (lf 11879702701)))) (node (node (node (lf 155655) (lf 12953526441) (lf 9482770506747171569856) (lf 103365099356196)) (node (lf 10268893331) (lf 876635) (lf 3244369) (lf 122056528871456)) (node (lf 10625756967207516225560) (lf 53332689952801) (lf 138551351017536) (lf 10625756967207516225560)) (node (lf 7315365933) (lf 15906513073) (lf 78074720927756) (lf 7315365933))) (node (node (lf 2483101701) (lf 35738221912093) (lf 3260687) (lf 140749300564016)) (node (lf 50031738740763) (lf 22549364817) (lf 3539303) (lf 8781641061171104284708)) (node (lf 88255274378863047984037892) (lf 6913040483) (lf 7896161319033439420456) (lf 88255274378863047984037892)) (node (lf 130304007577741) (lf 8121131061) (lf 6493992581253686394892) (lf 130304007577741))) (node (node (lf 1122313) (lf 17114325151) (lf 3195179) (lf 129755660517446)) (node (lf 33537319477261) (lf 8120967255) (lf 3252619) (lf 129754989428796)) (node (lf 31338833158153) (lf 128108608413863) (lf 6493884492663606050824) (lf 31338833158153)) (node (lf 131403519221927) (lf 16980598971) (lf 90169483231246) (lf 131403519221927))) (node (node (lf 94568470126724) (lf 811075) (lf 3350935) (lf 103364428267546)) (node (lf 52229017165839) (lf 138553297895580) (lf 123155503644696) (lf 130856782774366)) (node (lf 8560081976655523119240) (lf 1639378441399517228) (lf 87970057289736) (lf 8560081976655523119240)) (node (lf 1482805) (lf 70927023726687) (lf 127552879132686) (lf 1482805)))) (node (node (node (lf 548883) (lf 16711622809) (lf 3178761) (lf 122056797306916)) (node (lf 14429642887) (lf 1958097) (lf 3195229) (lf 8191345248612301635616)) (node (lf 106113677893785) (lf 70925010313297) (lf 17047289982) (lf 106113677893785)) (node (lf 59926672416805) (lf 17248690353) (lf 9445372553860781031436) (lf 59926672416805))) (node (node (lf 11074117765) (lf 9298023808194401632412) (lf 3195163) (lf 122058407919676)) (node (lf 10404369013426366930962) (lf 6107586579) (lf 3195245) (lf 127555160834096)) (node (lf 8412490009117514285188) (lf 64328745951333) (lf 9150548923247225389096) (lf 8412490009117514285188)) (node (lf 1062952877965025444) (lf 16980549845) (lf 96766418878476) (lf 1062952877965025444))) (node (node (lf 1188972293469052934) (lf 70922862567457) (lf 3178801) (lf 122060555403356)) (node (lf 88521223397517) (lf 6241869907) (lf 3416479) (lf 127556637229126)) (node (lf 89464347826477860678582308) (lf 1621353597059760168) (lf 78074452492296) (lf 89464347826477860678582308)) (node (lf 1071961176731410574) (lf 70926889492573) (lf 122055320911886) (lf 1071961176731410574))) (node (node (lf 94568470126724) (lf 1468229558381068294) (lf 3227975) (lf 127553684439066)) (node (lf 86441664369572614550798358) (lf 69825364451359) (lf 125354929586206) (lf 130857722298476)) (node (lf 1342130966965370924) (lf 1648378493627318318) (lf 8707655911099364409352) (lf 1342130966965370924)) (node (lf 1396149973103722518) (lf 1153061709118423230) (lf 87971265249306) (lf 1396149973103722518)))) (node (node (node (lf 1204357) (lf 8254873627) (lf 3178765) (lf 103365904662576)) (node (lf 2214797321) (lf 1630351) (lf 3211615) (lf 103365099356196)) (node (lf 1008911880453079196) (lf 70925010214945) (lf 138555109113976) (lf 1008911880453079196)) (node (lf 33538124849165) (lf 1153052362061512880) (lf 1146892) (lf 33538124849165))) (node (node (lf 1543626759) (lf 4228243487) (lf 3440927) (lf 1704016)) (node (lf 102265051635858) (lf 16376365269) (lf 3162479) (lf 8191246178216592326704)) (node (lf 6912548903) (lf 130307497681061) (lf 8265105214304626065460) (lf 6912548903)) (node (lf 3288719375) (lf 1153058410180968632) (lf 108861046964236) (lf 3288719375))) (node (node (lf 900812293645844612) (lf 106115557171361) (lf 3375413) (lf 140752253354076)) (node (lf 121508719730843) (lf 6376087579) (lf 11677491246) (lf 130855843250256)) (node (lf 101716705222821) (lf 15638012073) (lf 96766150443016) (lf 101716705222821)) (node (lf 1369121227842879528) (lf 68726792364093) (lf 87970459942926) (lf 1369121227842879528))) (node (node (lf 148437157003279) (lf 128107132035209) (lf 3162443) (lf 90170691190816)) (node (lf 105014166282383) (lf 6510338141) (lf 13423181868) (lf 9445723872015111913552)) (node (lf 3288703013) (lf 16040960177) (lf 122054918258696) (lf 3288703013)) (node (lf 1564839) (lf 70927023841401) (lf 122056126218266) (lf 1564839))))) (node (node (node (node (lf 155653) (lf 3825541145) (lf 14167680482238421467232) (lf 120957017227296)) (node (lf 115459056910483) (lf 127557309112456) (lf 3342667) (lf 108862389141536)) (node (lf 10625612834976808796184) (lf 8657838175) (lf 13423345728) (lf 10625612834976808796184)) (node (lf 3020201997) (lf 15906709713) (lf 8781713103371979554824) (lf 3020201997))) (node (node (lf 89070240841860) (lf 137451571470490) (lf 3162383) (lf 127555160834096)) (node (lf 101165338640520) (lf 22549364817) (lf 3391845) (lf 129753378816036)) (node (lf 1351717) (lf 1153045214564942032) (lf 963880282023968798) (lf 1351717)) (node (lf 97318390243469) (lf 2007251) (lf 130851279847436) (lf 97318390243469))) (node (node (lf 10134560903) (lf 17114325179) (lf 3326245) (lf 1949806)) (node (lf 51129505521691) (lf 122060220711062) (lf 3482023) (lf 120958896275516)) (node (lf 22542605918217) (lf 57731273252903) (lf 5239505895649074839560) (lf 22542605918217)) (node (lf 7449468943) (lf 8389615675) (lf 129751768203276) (lf 7449468943))) (node (node (lf 147336437276676) (lf 9445602263833815416992) (lf 3522871) (lf 8781388854094412939290)) (node (lf 1302559) (lf 12839492372788973043740) (lf 1135043453861691459) (lf 140752253354076)) (node (lf 101716705222793) (lf 68726792478765) (lf 127552476479496) (lf 101716705222793)) (node (lf 106114751766697) (lf 9445872513900345131196) (lf 114358739402766) (lf 106114751766697)))) (node (node (node (lf 286727) (lf 12953526425) (lf 3195139) (lf 1343524)) (node (lf 10671562903) (lf 181426532859970) (lf 3293521) (lf 127554087092256)) (node (lf 10625756967207516209176) (lf 6510321745) (lf 139650862661696) (lf 10625756967207516209176)) (node (lf 7315234829) (lf 17248886993) (lf 7305550241306580729868) (lf 7315234829))) (node (node (lf 2483134469) (lf 68723839311901) (lf 3293455) (lf 1540156)) (node (lf 10404224882845128286226) (lf 22549364817) (lf 3211625) (lf 108863462883376)) (node (lf 88255274414894044227608580) (lf 7181492323) (lf 8265096200508301541416) (lf 88255274414894044227608580)) (node (lf 103915460010125) (lf 8389566565) (lf 90169349013516) (lf 103915460010125))) (node (node (lf 9740061028098481635332) (lf 1581121) (lf 3309867) (lf 120960238452816)) (node (lf 51129505521677) (lf 6510272537) (lf 3449251) (lf 130854501072956)) (node (lf 57727112224777) (lf 1908841) (lf 76974940848136) (lf 57727112224777)) (node (lf 105015240155279) (lf 17114816699) (lf 96766553096206) (lf 105015240155279))) (node (node (lf 10470137988) (lf 1630279) (lf 3547567) (lf 108861986488346)) (node (lf 17044242358287) (lf 53332690034775) (lf 92369580261406) (lf 140752387571806)) (node (lf 8560118009301034107016) (lf 13429788191944845590572) (lf 90169080578056) (lf 8560118009301034107016)) (node (lf 1387172460931514421) (lf 14093889002893577273406) (lf 129751902421006) (lf 1387172460931514421)))) (node (node (node (lf 548899) (lf 1531963) (lf 3211529) (lf 127554355527716)) (node (lf 1253401) (lf 1712271) (lf 3277149) (lf 96768029491236)) (node (lf 123705863938201) (lf 53332555735073) (lf 123159664394326) (lf 123705863938201)) (node (lf 33538393350157) (lf 1153052362330144976) (lf 84671790792716) (lf 33538393350157))) (node (node (lf 1105927) (lf 4362592303) (lf 3277083) (lf 129754989428796)) (node (lf 10404369013426501148690) (lf 14430150867) (lf 3260781) (lf 129754184122416)) (node (lf 8412526037914533249156) (lf 59930430971941) (lf 9150593959243499175976) (lf 8412526037914533249156)) (node (lf 8707709976289488437388) (lf 16443547829) (lf 8560081960708442816524) (lf 8707709976289488437388))) (node (node (lf 1188972293469052932) (lf 70922862469153) (lf 3211569) (lf 127558113624156)) (node (lf 121506840682651) (lf 8255152219) (lf 3383707) (lf 129755660517446)) (node (lf 97318121824421) (lf 1621361843598295080) (lf 78074452492296) (lf 97318121824421)) (node (lf 1450033) (lf 70926889492541) (lf 129751902421006) (lf 1450033))) (node (node (lf 1171471) (lf 1035945575462789254) (lf 3260743) (lf 129752707727386)) (node (lf 88521357615247) (lf 12913153249393756520478) (lf 136350046027806) (lf 140753461313646)) (node (lf 1342130966965354530) (lf 1648386740300103726) (lf 103363220307976) (lf 1342130966965354530)) (node (lf 1564857) (lf 1153061708313116862) (lf 103364428267546) (lf 1564857)))) (node (node (node (lf 1335429) (lf 11585104751533025091610) (lf 3195149) (lf 1441840)) (node (lf 88520954929289) (lf 1958111) (lf 3244383) (lf 7305757420083579682852)) (node (lf 1008911880453062808) (lf 141302345490653) (lf 139654620758136) (lf 1008911880453062808)) (node (lf 59927477723173) (lf 1153051262549885104) (lf 108861046964236) (lf 59927477723173))) (node (node (lf 2617368583) (lf 8523341855) (lf 3178785) (lf 1802332)) (node (lf 102265185853586) (lf 6376054855) (lf 3211631) (lf 8781541988576371720240)) (node (lf 6912598055) (lf 134706081079461) (lf 1008923977697722454) (lf 6912598055)) (node (lf 7449485359) (lf 140754200461496) (lf 114358605185036) (lf 7449485359))) (node (node (lf 7379454317793297612932) (lf 106115557105825) (lf 3359031) (lf 129757271130206)) (node (lf 103914654638221) (lf 8255135771) (lf 15033172035) (lf 122060555403356)) (node (lf 97318121808009) (lf 7449976939) (lf 1114120) (lf 97318121808009)) (node (lf 1369129474381430828) (lf 141304224653533) (lf 90169483231246) (lf 1369129474381430828))) (node (node (lf 1215997190170861574) (lf 127557309112518) (lf 3195211) (lf 96767761055776)) (node (lf 8191075032088930599054) (lf 53332690051153) (lf 123156845821996) (lf 9445732879214366670928)) (node (lf 4094042157) (lf 17248936169) (lf 127552476479496) (lf 4094042157)) (node (lf 1564823) (lf 70927023841345) (lf 129752707727386) (lf 1564823))))) (node (node (node (node (lf 286725) (lf 12416622745) (lf 141304359002305) (lf 129753110380576)) (node (lf 2080579607) (lf 745539) (lf 3178833) (lf 114359947362336)) (node (lf 10625756950164884652056) (lf 6510338081) (lf 123158187999296) (lf 10625756950164884652056)) (node (lf 7315234853) (lf 15906709681) (lf 78074720927756) (lf 7315234853))) (node (node (lf 1089541) (lf 1548349) (lf 3211535) (lf 129754184122416)) (node (lf 101165808427144) (lf 22549364817) (lf 3408231) (lf 130852890460196)) (node (lf 55528894308389) (lf 1013431976714698912) (lf 1008916278297755678) (lf 55528894308389)) (node (lf 130304007577765) (lf 2056403) (lf 84671790792716) (lf 130304007577765))) (node (node (lf 11208302727) (lf 12819226783) (lf 3375401) (lf 2097280)) (node (lf 33537051025421) (lf 6510272597) (lf 3391859) (lf 122058407919676)) (node (lf 26940786647049) (lf 13208364209916567371814) (lf 76974940848136) (lf 26940786647049)) (node (lf 91277957943850287122137102) (lf 8523833435) (lf 130851279847436) (lf 91277957943850287122137102))) (node (node (lf 147337511018500) (lf 581699) (lf 3522875) (lf 96767358402586)) (node (lf 18144022454287) (lf 123160135106716) (lf 1144050653250650179) (lf 127558247841886)) (node (lf 128104984289417) (lf 1639378441399517284) (lf 129751499767816) (lf 128104984289417)) (node (lf 11879686313) (lf 9445872513899808129212) (lf 120955809267726) (lf 11879686313)))) (node (node (node (lf 548871) (lf 12416524441) (lf 3318163) (lf 108862657576996)) (node (lf 14429659287) (lf 1712327) (lf 3342673) (lf 129753110380576)) (node (lf 88521357631641) (lf 8657838173) (lf 15034024032) (lf 88521357631641)) (node (lf 33538393350181) (lf 17248886961) (lf 8190993956846249820172) (lf 33538393350181))) (node (node (lf 9463472261) (lf 95507501207548606221221916) (lf 3326223) (lf 108864268189756)) (node (lf 10404368998033204142098) (lf 22549364817) (lf 3309929) (lf 120958090969136)) (node (lf 6641602578041397330052) (lf 1876069) (lf 9150539916047970631720) (lf 6641602578041397330052)) (node (lf 130303739076749) (lf 16712114405) (lf 8707601870102859120652) (lf 130303739076749))) (node (node (lf 1188963496369373188) (lf 35738221944865) (lf 3326251) (lf 127557308317776)) (node (lf 51131384602653) (lf 8120967253) (lf 3187075) (lf 120959567364166)) (node (lf 57727649128457) (lf 57731273498665) (lf 8559919828922833928200) (lf 57727649128457)) (node (lf 131404458762415) (lf 2072701) (lf 1163278) (lf 131404458762415))) (node (node (lf 11543879812) (lf 1468229559387742274) (lf 3162439) (lf 120956614574106)) (node (lf 34636696870927) (lf 69825498701915) (lf 95668115193886) (lf 129757942218856)) (node (lf 1342104577880981538) (lf 1639378441399468076) (lf 96766150443016) (lf 1342104577880981538)) (node (lf 103366442524836) (lf 1153061709118554334) (lf 130851414065166) (lf 103366442524836)))) (node (node (node (lf 9518817198302440767492) (lf 4094124059) (lf 3227913) (lf 129753378816036)) (node (lf 18143619768329) (lf 1827015) (lf 3293533) (lf 7305703376888051138596)) (node (lf 1008894837821505688) (lf 8657838161) (lf 125359358771296) (lf 1008894837821505688)) (node (lf 59927477755949) (lf 1071986469257216176) (lf 90169349013516) (lf 59927477755949))) (node (node (lf 1006706695) (lf 8523358271) (lf 3293467) (lf 140750105870396)) (node (lf 86871888846994) (lf 14765695186) (lf 3309933) (lf 130853695766576)) (node (lf 8412526040113757855876) (lf 64328745918501) (lf 1008916279237279788) (lf 8412526040113757855876)) (node (lf 1433647) (lf 8658034793) (lf 8707655913298387664908) (lf 1433647))) (node (node (lf 756688309476966532) (lf 106115691421857) (lf 3309873) (lf 129757136912476)) (node (lf 103914386186381) (lf 6241869851) (lf 3441023) (lf 130855172161606)) (node (lf 97318121824393) (lf 15638241481) (lf 87970057289736) (lf 97318121824393)) (node (lf 26941189365801) (lf 70926889361469) (lf 130851414065166) (lf 26941189365801))) (node (node (lf 148436083138566) (lf 114912455614601) (lf 3293511) (lf 130852219371546)) (node (lf 105014166282395) (lf 12913288357932669026334) (lf 95668786282536) (lf 8191345269503022563398)) (node (lf 1342130966965370914) (lf 16040960233) (lf 108860778528776) (lf 1342130966965370914)) (node (lf 1515687) (lf 1148555359906676926) (lf 1261594) (lf 1515687)))) (node (node (node (lf 1204359) (lf 105016045559963) (lf 3244301) (lf 108863462883376)) (node (lf 101715631349897) (lf 1826959) (lf 3277151) (lf 108862657576996)) (node (lf 1335331) (lf 123710025212065) (lf 139654889193596) (lf 1335331)) (node (lf 59926403915789) (lf 1666398940121808978) (lf 114358605185036) (lf 59926403915789))) (node (node (lf 4764852231) (lf 12953575599) (lf 3277089) (lf 1818718)) (node (lf 1286173) (lf 5839052823) (lf 3285391) (lf 8191345257408394657840)) (node (lf 11745419427) (lf 1062977070778040484) (lf 1144037464077221984) (lf 11745419427)) (node (lf 61026184060943) (lf 140754200363192) (lf 120955675049996) (lf 61026184060943))) (node (node (lf 900812294652502150) (lf 141300197630113) (lf 3408183) (lf 130857722298476)) (node (lf 121506840682637) (lf 1810525) (lf 16643981379) (lf 127558113624156)) (node (lf 128104984289445) (lf 893035) (lf 114358336749576) (lf 128104984289445)) (node (lf 1369129474381414440) (lf 141304224653501) (lf 96766553096206) (lf 1369129474381414440))) (node (node (lf 95668115988614) (lf 114362699792520) (lf 3244363) (lf 7674638256163890004000)) (node (lf 8191210140627843104910) (lf 70925010329693) (lf 13423198254) (lf 8781650099156684619868)) (node (lf 3288702989) (lf 16040927409) (lf 129751499767816) (lf 3288702989)) (node (lf 104465954029718) (lf 70927023808577) (lf 96767761055776) (lf 104465954029718))))) (node (node (node (node (lf 548869) (lf 16711622837) (lf 17249018081) (lf 96768029491236)) (node (lf 5838725143) (lf 876611) (lf 3211601) (lf 120957017227296)) (node (lf 10625756967207516225564) (lf 70925010329681) (lf 136352327729216) (lf 10625756967207516225564)) (node (lf 4094009357) (lf 17248919729) (lf 6051171644292049518604) (lf 4094009357))) (node (node (lf 872488965) (lf 35738222026781) (lf 3244303) (lf 130853695766576)) (node (lf 50031738724379) (lf 2752593) (lf 3457383) (lf 8191345250811324891172)) (node (lf 88255274414894044227608610) (lf 1153045214564843680) (lf 1117002669354844190) (lf 88255274414894044227608610)) (node (lf 103915728511117) (lf 137455329886418) (lf 87970325725196) (lf 103915728511117))) (node (node (lf 13355786375) (lf 17114325167) (lf 3162411) (lf 120959567364166)) (node (lf 51131384569883) (lf 8120885333) (lf 3539315) (lf 127555966140476)) (node (lf 57727649128485) (lf 13208337187768711561254) (lf 6051162634893771505672) (lf 57727649128485)) (node (lf 97318524477583) (lf 17114833147) (lf 140746884644876) (lf 97318524477583))) (node (node (lf 147337511141389) (lf 680003) (lf 3195197) (lf 8191147086930162090010)) (node (lf 52229017165851) (lf 138553499295900) (lf 13423018008) (lf 129757271130206)) (node (lf 128105521160329) (lf 1639370194860933164) (lf 84671522357256) (lf 128105521160329)) (node (lf 864788446912544936) (lf 9445872510601273245884) (lf 122055320911886) (lf 864788446912544936)))) (node (node (node (lf 286739) (lf 16711622825) (lf 3383707) (lf 120957285662756)) (node (lf 14429642899) (lf 1827025) (lf 3178845) (lf 130852622024736)) (node (lf 123705863954585) (lf 6510321697) (lf 16644636792) (lf 123705863954585)) (node (lf 26941055082509) (lf 15638077617) (lf 8559928838321111941132) (lf 26941055082509))) (node (node (lf 11074084997) (lf 139100906021037) (lf 3162395) (lf 120958896275516)) (node (lf 10404369013426501156891) (lf 15101206729) (lf 3178861) (lf 122057602613296)) (node (lf 8412526040113757855906) (lf 59930162520101) (lf 8265105207707556298792) (lf 8412526040113757855906)) (node (lf 130304812884109) (lf 16712114357) (lf 8781388846397831544844) (lf 130304812884109))) (node (node (lf 1188972292462395396) (lf 70922862567473) (lf 3440943) (lf 129756331606096)) (node (lf 51131384569869) (lf 6376104027) (lf 3219847) (lf 122059079008326)) (node (lf 57728185999369) (lf 66527500738601) (lf 8781280757807751200776) (lf 57728185999369)) (node (lf 1071953480082833550) (lf 68727732019293) (lf 120955809267726) (lf 1071953480082833550))) (node (node (lf 11544002701) (lf 1468220762288046086) (lf 3211591) (lf 122056126218266)) (node (lf 52228882915343) (lf 69825364451415) (lf 123155906297886) (lf 130857453863016)) (node (lf 1342130966160048162) (lf 1957999) (lf 7305703361494888349704) (lf 1342130966160048162)) (node (lf 134153036562613) (lf 1153061709118554302) (lf 140747018862606) (lf 134153036562613)))) (node (node (node (lf 1106053) (lf 4228341787) (lf 3326217) (lf 130852890460196)) (node (lf 31338296188937) (lf 1958087) (lf 3162463) (lf 8707655926492527198244)) (node (lf 8265006124671624773784) (lf 6510223393) (lf 136354475212896) (lf 8265006124671624773784)) (node (lf 59926672416781) (lf 1153052362329948336) (lf 96766418878476) (lf 59926672416781))) (node (node (lf 4764803079) (lf 4228341807) (lf 3326235) (lf 1622086)) (node (lf 102265185861787) (lf 16376307922) (lf 3342701) (lf 8117459201921619902512)) (node (lf 3154452519) (lf 13134604255219359170596) (lf 8265006131814288850990) (lf 3154452519)) (node (lf 4228259887) (lf 140754200461544) (lf 103363488743436) (lf 4228259887))) (node (node (lf 900803497552822404) (lf 106115691323553) (lf 3326257) (lf 130856648556636)) (node (lf 121506572230797) (lf 6376087635) (lf 3211649) (lf 140750776959046)) (node (lf 128104447402121) (lf 16712016073) (lf 90169080578056) (lf 128104447402121)) (node (lf 35737416622121) (lf 68727329366109) (lf 84671925010446) (lf 35737416622121))) (node (node (lf 148437156880390) (lf 128106595147913) (lf 3342663) (lf 140747824168986)) (node (lf 88521357582479) (lf 1843297) (lf 13423149096) (lf 8191345275000580702288)) (node (lf 1417261) (lf 16040960209) (lf 120955406614536) (lf 1417261)) (node (lf 1515671) (lf 2105473) (lf 120956614574106) (lf 1515671)))) (node (node (node (lf 1335431) (lf 138001394393243) (lf 3293453) (lf 120958090969136)) (node (lf 87971199107208) (lf 1958031) (lf 3318163) (lf 120957285662756)) (node (lf 303139) (lf 123709890896033) (lf 1008916277895102488) (lf 303139)) (node (lf 59927477723149) (lf 2056437) (lf 120955675049996) (lf 59927477723149))) (node (node (lf 4764917767) (lf 12953575583) (lf 3326241) (lf 1900648)) (node (lf 18143888236557) (lf 122060220809366) (lf 3309935) (lf 8781650074967428808752)) (node (lf 11745419399) (lf 1099008067021611172) (lf 8412724221582542372950) (lf 11745419399)) (node (lf 3154436111) (lf 8523849851) (lf 122055186694156) (lf 3154436111))) (node (node (lf 900812294652502148) (lf 7121298999747529801888) (lf 3424567) (lf 6936714446720102334490)) (node (lf 121508719763613) (lf 68725718605853) (lf 138551887888451) (lf 129757136912476)) (node (lf 101716168319113) (lf 909419) (lf 120955406614536) (lf 101716168319113)) (node (lf 97318524526761) (lf 141304224522429) (lf 103363622961166) (lf 97318524526761))) (node (node (lf 10403111059) (lf 1044949476249747592) (lf 3260747) (lf 8117360113933724549152)) (node (lf 8191210140077751713934) (lf 53332690051105) (lf 123156980039726) (lf 9445732885811436437596)) (node (lf 7315267629) (lf 17248936113) (lf 130851011411976) (lf 7315267629)) (node (lf 8120639541) (lf 70927023611969) (lf 1310752) (lf 8120639541))))))
set_option maxRecDepth 524288 in
private def p14107 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f1618980e50f820a923e1c42d09191f06242870d099d110e22184b68f7f1d641ad847a8f7b121415147bb80521e3c15387b9882e12323dbc47109111c161b3870500c91056153841500c91ed616a84788f671c3422847b186360b9a3d7c00b0f411eb638687a8846f00a41ce41c5846e07123d5c48308c11ea601e807488f711c423d47a7885a1e4a3d2c35d08f11e8e0de80788f430d740bf816e8f3f0d740b7479d83861c4a3cdc1a900d91e660e187708ed71d8c38387128143028402b42c5858a09ba0b3c15702cd119601780410e290e7622e803705761daa10dc21b08ca0e723cbc35f02dd1cde16a80e50e6e02b23cac0e902091e4e07480748f230d6c1b3478f82961c7a10cc0990ea9085e0dc8076826b085c10c81348f1b06b43c5c03100e11e260d4806e875f063c0324207875e081a3bac02f0ee91e1e07780788f0b04b4098833b03dd1e0e0c187628f030aec137476386be047c3b1477f82fa0d7c37b8731089d1df60be86f68ef70d7c23c404b8ece07dc0254207840e0eea235c16909ed0fd601081308797107c20c844b0e1a11aa121c24307960fd2385c1b90e250f9e0e184cc83e30f9c0f8449d813a1c2a239c2f3093a11ca3bcc46d08211dde01881a300d11dd60b080548ee71c3403a4737886610a403a422181ea02e4110873705d30e941cf82b705d11dc603d870702dd1dbe08f816e8edb06e43b6842500ed1db6224835d037211e4009816e8ed71044236826e8ed305bc226844e8ecf00d43924765892e12923b1c1c302dd1d8620c80668ebf0da43aec28905c11d6e38482d50162004422f4759868209c23abc27106e211d624f84748ea700bc3a94755806a01323a9c15b00a91d46013806289a30aec25c44cf806a01d2266c03500ed132e03284c9800201da1f7c0ef07de131e0048074898b0d6c0de8372897300f413744a3806a1064386807688d701dc005816e8407009c101446982f20cfa136c26504d909c6132827084df0994137446588d61192205c4cb08151136234844c888711a4221443788d210da216c469085911e62678478802b133c00a4441899e110224bc4d10989120626884a288e31324238445f899a117a23fc4cd097111f62668496873b131c1ce428b88fe0a2a23dc47d051511e623d828a88c31204145445f88f20a2a0f8c46103e1102e22f81f0802b102c00a44bd81a201aa24ec4bd093912fe15d828b04de11ec267846e893f127c25f436d86660db2209c413084a013403a809301c604523a7c35b06e5080e299804d02a3080c0a8442181ba1cd220bc469082d017e2108469091a0a9a02ec165002f017400b805e8e9b0f64170471981320c3c085445d806e1d0a09ac1f1073a1c6422e412f826a006c097416782ce07f23a5c44b0869118e0f8846b08c510c626784308837133c20d474984a618d23a3c3d906d11d1620d84cf08261d0e04c804c89270f642494103887a040a3a0c24d03b5115e23484568927124c1b444c5898a0e7239fc0b1001e05ca39ec45d03e112c619683668143022c050443b8922121a029c4b1099e121a028c05300020142217c42f099a10ea39dc041005a016221fc469087d041e12681068e7300bc04e815f00bd1cde1e482208e6b00b40354467899e119a105c20b04bd0bf617e82e08e671ca4257473188d2108221ec4bd0879111e22384cd08a1124626784908e5f121c259c3170559124e259849305c11cb61d883e28dff033417046fb862a0ab237cc0dd00d51bde01380648d2f11542454691890e0ab22dac0df023507a60f481328a67009c0274433897a10ca298c3170b4d14be18b86868a5b051c396452b8342079a294c3d9033e033c1b4870500cd134e1b484c38906125225ac30b062e1a4222ac49f08a912b625684b506020c2c37f44b5895a1be417c86fa895b0c0c18a830d0ded028602c8057041a028207bc0f701f207f2255c1390e01129e18982ac8907127c25a43e584860f92211c04d03ef108c266841083e707dc0f980fe88b70c74173444f89060a2a222c065054a105621084690919103e264841487e3133c25843ef85b203bc05643ed88da12ba1e3c4710992109a05fc5ff0b3202fc2fa415182a207c4269844483f70f1c1f640fd81de17c207dc0fb03f603f21f3c4c3094d0ee61d7820707710f961e583f08743103c22d81f0867f060c0c285b4867b1a5c0c585a883f3062c1ae836883a30f1c1f741cf839e07e40e8426387ce0e7c1f242238792088a052c33d07420cfa04fc0a503ee027a130c26303e60982206c40d09590ef60d682cd806201b20e2c1c503e2113c265845e841f083c1de416b82d607ec1f942b986a612c426784aa856b0ad41d182b883eb068c036416b857e0e941f6416982d207d40b5421184220ef2163c2c70a6214cc162852c858f0b3429782c70a550b3616482cd0a510ede1d683b68e5b00ac0c780650e570764229c41b099e114a394c4cd088d124e25e8492889710342254449899e1122393c03d0e4b06f403b472380ee1c1e38384488e43051438fc037009d1c761af81bb02dd1c6e0b280588e331344262446d899a11b238bc35d06cd134e269845a8e2b056c02c4713807a01da388c16100b11c3e20c870d899a108a385c09b03f91c26266842e8e0f133c2124705896a127c20f470386660d9a380c3290689) (q (ReplayFast.packedGroup 6 0xc0c1f4854085eb105c3a1420785b203bc17a41cd81d21ea2029c89500a61bea099c20707760eb409941718e0e05c20e4c1c903991cbe20d872e84eb09d440d41cd839a07f244bc1a101b2072c05a489587a62182449c18b082914ae12d852a9123038c05b415d82ba00bc42a4273808e09ca447c32d039522361f4881491170c7c173488986b60d9220ec035083904de386840f026d221e15387c300f12216224816e83f3121c1f881f883cf06d40f34883890e0fc4430488183161bda045c11b0116046243fc1c307970f2c032487d80ca107c20c844b0e1a21de43b807690ab09dc40d4305860a215243dc0410e2102c610a80b09003034c05b472b8e56200243cc18b00c91c4601787108ff300c43fc40f381e612f243bc00b0f3d1f5e10a87d690eb0d6c1b840f3803203cc06880b490b70c2c42d87bc90e71fb43db878090e3014c15147f983561fe2421c1bb06be047c3b4416782ce127400b442f87b2031c1704405880a07420afc4890fd90276017809d02bd07a608e81e8820f0304421842f020d21be38e844710b91f360ca83d90f9921461ae818910a121b60608843842a210a435c195101521a61ae817f06d1219e126885c90cb05ec38e4863832a0f64430c35b06d1217e0ca83d90ebf03343af485d837605ec0ed44ab892e1294255485b85aa1f8a42cc3130d79215e07081b0814309ec050485585760bca3a0c1950e81041e07381068edf0d740c2876e85170b54063828a90a70c2425a484982f621221fac35f07e904b6010812c820f0304083485187a60da238bc17f0e2d213e0dd83728f9b0d6c3e6484d87e6123c403484b85aa129c3f1848485e7039c16c82f289a7201c1ec84d290930934060821503b602c422843f583760dc20e5c01907e903e60e580f900f9211e13d80588f2f047c3cb4845859e0d7c22f4759806e1d62421c2d901ce02ba0afc15f00a91fa624382aa8e970a9c226848c8e6f0f8406f845a8e3709ec232470581861cda1f2c1fb07c914760bd874a833b0674382451b84f21c6a008c013002113560cf87e8869b0d3426a44ab869a12aa285c35f02e50bde17b82e68803146c28584010a391c5602382750e29210606982e6821f043c101483f84a6076a41ec161002d04c6017813084af03d412b8118907712142534839835e01b2408c03d10221c9a38ac02f0e291ebe242870d090e11240dc87af042d104e01a8412906f00a40a285b487e709941f94835881e12243cd4833806e1e02418c14b00521c7a3e0c7c1094d10460a280350052013c208870d042d1efe01e87be87e70b3c22f43e587e60f9412082308263056c09840b18e521c240b8816d0512003c05843df87be0b9a01dc0390076102a417c1830889145e1da851690230f1c3ac42118422083c00b44a1885a12823a5c2d5042a20443a587d68f6701e43d981da8403076410081da905b038440e482b81ae01c21acc05706b20152414c11f0e390ebe01583ae904f121c1534825831a202a410c767037a20823f9c70d0fe5208e10b88218f66076240ec0311039207e01881ab00d91c6612680cd0e3120760d580708faf0d7c3eb45b5806e16d20f6c20503d9205640a80769037011c02c4819807a1d6240bc0410e6a043403e475188760b821cfc3a5073e0ada289c2bb0a25107620e804c822f00d401382a7090e1214244841b0e1a103c3a88075009a02f40718093022d1b262e181870d9114461f48510902b10ac24f83728f1f00a43c744c186e2113426047798a1e0abc28b471f806a16d615387b9009d10d6016806c82c7070c27e4155806e1c7c3bc875881ef01040b1815501ee01f2142c25b0b6900461428011050e204410a8435089605ca409c0db034e01a2408c215018e02c2407c0d70e691fe606d806886770cec19c83a685570bec15544d582720d1e194834688670c5c04c87f887d713541f5428b86ba062410a828b08c210cc22580b1001e1f6a406c1af00dd202e12681dc8f4f134401e87a708ed202616a80c30159201e06682ff059e1d32402c17f06ba1f2e154805306cd1c063e5870084e300dc1384803828a013a400c19700c91ffe0be806480a30c5c04c8051055907160e281728ffb035c17247fb818a0fba028c7b900a11fe601a87f78f8e01323fac0210265149e18482a4899f03bc267452581ba01ba291c5db0bd60ccc2f442c181c201c215fc2c1052a0afa07fc08b01fd0b2629285270592148a211c035084601da3f9c485054d0fbe384870d07dd1fc601e87d4811f023c01147ef807a01ea3f6c301055515be01e80350add1fae01a804e8fd3031403347e7806a1f523f2c1db0f661c4a3f1c35b08bd1f860cb83688fbf121c3cd47dd859e11e23cdc30b054914ce016879a85eb0fa417a44cd81c2069c0374221803201aa101c0d30169075611080b4826f009c01a84cd00ea14cc0268239010a075409b82028fb70d740b947d9806e09ba09ec023027a07f23ebc1bb02e11c1601583330e091f5615387c300ed0bf616782fc8f7f09943df47d3806e1f463ac87cf8f6e0a9a188c31105451f3622f84af06d107d601881f48f97048409d816e8f93034c172445d862e11743e3c7b905491dce06e8788883b1dcc20840a78892106c1ae818b08f2019c03280a7000a05ca165c41b0d2200dc20c841d08da103c02682cb04dd) (ReplayFast.packedGroup 6 0x85e127817b10dd05be0cb81b90eb20d74002800102de1c1c10b423d847a12d423485ac87bf0c841ef483b832e1052411c70d06b6117c006872483e7046404581f3014505ae15d830307d205aa0c7c18f082920861ae818506cd1e7e14483648ed7051401481f6831b093c0c681da8e6300a422e472d838606143b546f786b6062c0e183cb000a0004391879e833b0d6c0ce4481832e120202dc04704ee016a25bc1910c3111fe30c84578322051441044478fe61ea21ffc14d10410bae1a081bb05d50afe223880283ef00d43f581f70e490ace0de84af096e120c11a847f08ae122c26281db07fe0aa20b3c35d03121d1a048c17d0e5a1ffa047c091011d055e15982be80b3059442a405780ae0114021816680af015c02c81570939113e1af844e8d030d6c227467f8f061c1c1f344a389461bda252c03503861f52240c35b06ce12bc25b870d0e621c940008064878b200c225842b0e4d0efe0de8822846b12bc23f84b708ae1c340de84c50e4a01e40ed8201046a14e4178803b078a0faa19bc70d037a1314392807903b608041df82350a720bc401d83ea86530ca42528481066d0bfe34082ff0cfd0cf60bf818b0b6108fe0658598818717fc06185f4847b05fc19e4069805a01a2065c63b019617fa03ec23f047a01f209ec23d027919f601682c0896b05f419e407d808201f217fc2ff05f619f2102c3010969020e10280828f2f0d6c3cb41ef831216da041c1ef0746020a414c03100d50bf61e882fc903b00f43e8481b81ca155403a412b81d21e8a093c12b000a049a3f1c3330db91e661af87988d1b070c23a46798cf21a2a284c49107e2142233cc68d066619e23dec7e30f791fde01b87f6867f06143b1433d867e0cf23c9c7930f86149a390c0290e4120360a2814d0c25202608088528ef709943bd480382f220a23b6c17f0ed911ce07782d9060211ca400c0e304051fa6386845f001a1e4a3f0c0470e21131e24384c709091f3e01488028f970a9c3dc87548f6f00a4219479186b61eac3c847ad86b61f82081c10308511e5e0c5887e88eb206423a834110e9091633286af01de177207fc019003a016200fc24501fd006e00f801b00b11e062dc803d0b111d7618082a50f6e13423acc197037221f23a2c1af0581131e218870d098d1d0e18984a7090e12441f8885e8e7f035440e470581ca1ea2284c75d06d512e60bc884288e70aec23984b889570ca425543f987f2142220ec7250f860ab2001c03501ca1c14001841c886f10dc226873e8e7700ac20a472f8f9e09c2053c41b10f2001c053472d800a1c7238dc7c30f391c2606d880c8d8b034439a46858e3a06ec223c44703b1132e243848508361c34265439f873e1f52327c7af0551193634b883e887710ec25346058f5e0a9a2dac14d0b6915760dc87f08a83150441d45558e1a20ea2a0c70d0e12131a29fc7ad083114f638684850f3514ee18b850480e306bc0384539801a1f8a1d9c19f11290e9e1d983a68a37009c44945138906122c3cd450b8e5e019a260c18909810bd617a85fe89a71f743f442f580a618e417a84ad8ab600dc1538489081e12b430544c186260f6444182a2895b00a43a142f583ea12b42ce84ad00a615740138037098212b4342864d0eb20bd423b44c1895a014c2ae84c1004e00dc25683850c9e062c3a2806489831804256c59900a612b42ad802708b912b625684c1004e224c30244c18fa60e14345415f82be20ca256c0530aa9126e0c0849a82ab00a40aa449b842a142a0aac14b02a912661e8888888cb014c2ad4443877a19020e3c2990b71014e0e3805303ea16620e3c1c7074b0a6431b41c7838e0e9413582a100a6119424d827a874b0e9414e863c874b071c0c587ed090a11b43c0839f800210520e3c1c700a618e438a8636838f09ac0e3834b05261c6c02941c7893218fa07cc44306cd03de0c2835d06661f2a029c053015b0a7c32140a1864a144a029c04100a603e4050802d01ee02b402a40a185260e92029c29300a6071c016839f0141071e1d281c7071219021d2c5990c16060c31c859905e61052175c35f09821e5a0afc47102bd071e0e381ed830a062c2d541c78532014c1498639053a0bcc31f81c70f220ccc20a85aa838f12bc241846d091618f4293868304ca1f8c154834105d609b2092c3a507c5014e02081650a7200b402a805301f202b624e81c7102d014e29c802d00a605dc03640538a7214cc3208539005a014c0d3806c80a714e414e8041005a146c0b288550e7601540f6863906b6023402980ad101e17fc31b862b024a17d2029c6c500a60e3437540ad864a0ad43f68487015a1a0c36084d30d9902b6132838d06aa0d5c3ee869f095a0aec056853e811b023416145398a7216620b5c53d02d614ea29cc38f0a7218e2285c11f0a1514e6179889309370e143204499871e18e2179c59903bf00ac3054125862e0022056c2bb058e049429c40098576039c17982d90182126424d843108e2002405640f7805a03dc0ef806c873f00b4020829904f601b40ef80588143010414c80a100f902be057839f05c9056612e8321023502be172872d05cd02ae05580af001e0a240b9415382b2054c0fe40f581ea087440044c781ca131c404400980121e0209fc13d027e07f220bc18300c90f5604c860487770f5417e43ad8576))) (q (ReplayFast.packedGroup 6 0x334407829d0702041e35886e50d8e041c33841c1886a0e1c0e083810ac507062ff825100520e740e086e884a3027c2ff831b054209f418b80990a3d078e254862904a2186201bc037035206bc13085ff0542078c19382710c52186418c82510a0909c6254853a83c706a414e80cd8baa12cc24384491006172a01bc0370542033429981e3042f0bd42bf41e38a66154a066c037019a19f42ad40cd806e10d42bf85810ae615b408f8216806f00dc2ff82a1019a17340e2c2f50c85070615f86ae836f01f40f140cd8c36033418c82bf0de503363e387ce812b198c42e865e80a31464352404f8bfe0f4c0e0804f00a20a6c3d385be80a3013c16883d303820254028409783360f640668508812b1cb42d1405181da16ba027c3d3038217fc168833d06260144309858f009e1534029843b0b65013e2c78313054200dc25384970052121c24284890b661fdc224846d081e0bd4027405187a607042c483d3038201442ff833d06260b4402983350b6101462ff83d3038201442a187310b0d01462ff833d05a20f4c0e0809500a20df42a44051862609943a182a9090e01440db854680a30c4c154848706de099439782d300a1025618982a107f6074c17a854f0b5e00dc2538029090e121424487f7089211b4207804f812e0254138804f027207121fdc3fb0a93152439885a887f70c4c19ac743066a165219ec3d3038216f2168c3d30b86070632081c105a217fc19e861307f619c439085e90b6a1ac4256873d0d8d0fee39083fb0bd11c8618980530d6210ee3a18334867b19042ff81c105a210ec380860b0e420cf4399873d83360f6418984a7090e12441f8875e867b0354256833d023e1e6c243848508921c343ed87a904262242399c43b0c321cb41be86ca8e4317fc21d803d103619942ff803d10361cb41be86748e0317fc2dac3130c9d10ee2da87010e421ccc2ee84ad0bbe10ec403473380a60d74426861901aa1cd2390c6ff0b991c06132870100a619944258707853e1ad2380c2650bba175c425837d0bd91bfe02986fb853a1aba2dac3130e860aa4243860b04ca06da2c1c2a9090e147616787a4895b069c034c0d500d1042e12688250e0e042a1e7c5eb00a61aca0e0c1c10ca61954302860f0d5a1cb41be86e083830b4434f85e500a61ab414f81c10dc10cd613282a9036e121a197c7310bfd0b4625685fe81e303c4319421b87b21bfa0dbc44907e2064408f835d0e2e21a43b787a50fb61ed41978335079e06dc168821a8a330bd42e443c1800a144c30342d784ca1e9416b844907e20644132880510d20d743d28701065e0cd41e087648a2706ec3d0443785ea160a1e9c3d3086e14cc1c285c0886f0f4c2ff83850c261cc42b143d387a617fc1ba829f0bd21e9c14d86e487d71224207860b0e42156a1e9c5ff086e0f4c18985c50b5616c411c82ac87a717fc1e984a7091611541f5861b094e121c22488030c850fae01686930d4a20e420543d38bfe0fac1e987310ab10f4e2ff84a7090e112424b83d287d7181c2ff83eb094d12ae11c84b2886f10dc25944a9849a1d2224bc4a70f721c82231c0f10c3110e63eb85ec886f121c22486e10d5a200c34f43eb8c161224207848708920faa205c8670d310fae39083d3900615fa0fcc6fb07a607e2143c03d050d0dce1ae870285b70a9c243809188361124048428783860d7c3ab424f83021d8a0b6c7630e662182094c7a5104d03e60da87d481db1fcc3ce40b3842a0b640778787084a10c4224816d016500ee0bd835f037a10142258729089210ac230845109761e8c392878705b6076c100837301da00ec12783ea8027004c14380f902510ff6243848508921c3438e800b0e490f0e243848508921c34392800b10c90da61f78484801f147416a8011001e1da20b6c00f02d90d162898166865700441454239890e112440141c18e96200a0a4c35f05aa085421b80888277069c16040f183020702043c029006e0994243848509121c34236840f0e261ea413887d9009e04ec11c80870292102c231843909520d1419584790fba0b5407841c5823e06141ae81c50edd0b4e3d282d107e21e94434871705a60f5c2554367805216d2158c8350e41050e067874c810b0f644388368802b00d4014871f0f960a9c3ea81430292121c24283f108921c3403a808504721cf408f818506ba1f6c1b4836707860eac197849704ce005415887a48383070c391876282a300d424284890e1a103c03b80750fd61d540e081bf010a054215fc1bb028a05e415f43fb807a206a123c3fb07fa1462095c7c3025504fe123813e897f099416784be90a7051c2b54843896e1a4c41fc1950d3112de0cd84b68faf097c389407181aa01c2227c5b707b216f2202c17b0fad0f7e06f83de8113099422740838112020a120c24108091f8e31585f5018a1662364c6410c3618e432785cc867b061434941ed83da19020f7c6c9031607ba124c33d0c81074612481d084bf097c0e181bb0bb91d6637781c30bd11cee352872b83061cea211c02708451c1e0a0809300a907de0a681f68b5b036c03543bf890a1c341d1c1c300f104961d181248677020419d425f8d6a06e42f64235832e0efc0de80010e55082e11a88608413044410541e38412078c12f44c780be019a0ccc02b0332019225ac4c7055111a636f87e30d3d) (q (ReplayFast.packedGroup 6 0x504016805300da05dc1b985c8828304041358061006e0a9c24383f10aae02561ae81850e050026066813b012a06a42ac85cb0e6a038430c831700121bea066c0cd027704ec05585cd053a18f416c8233104d04ee0d485ff01ba108405586f900de00940bb855b03d618f418e845b0536104c1e683f110c2190a055c15f044607a40a081a9038a159401680530e6a04ec03685d3017a18cc0bb80aa838b040415081c50ba60bd414f865c838b1c1421284270862103c238878f1032185432e882d053618cc436865a82bf088c29981e902820404150815f06f207142a887d30ba9088e04a861a83d305040f4826b020201840fa810683d30504080826b00c2041c04a83bd0d65057e06681418bfe050404a81a902be1864384862482bf13343b98632828317fc04a81a9044605040f4829d0b961dcc2e94141835202540af81408113113404442238352025413585ff044a037421082a1042a09f423981e908b6088c28041e98c421dcc32d4141884215643b98564807f0a9c242846d0916103422a84870882064401f4095812a0a9c2458455090e119c22483f1050e06a411b85f5105a00c42ff862b049a21ac0608141032a1c5c10a832d0fb607a41164237850e09ac030803705420534143826b00c200dc04a82a7090a11b4245840d08aa121c22085ff086a08dc305414d8696074c13f816905a102562218095050e0124150826b00c200dc1a5827f029a074c024834b08d5042e0708734812b025414583bd0bf5025614585670ce600b4143826b00c200dc2ff81a90e8a0b4c2eb80410e6a0a7c05e8669012a0c2414e866e812b0ab4245848d08aa10fc126810b01290b4e01e88110f2619bc14d867485170a2c14384430ab6173421a817704d6018401b829f0c160bac321428b850e03342ff42878352108414380310df10a1e1f582a6846f05dc01f421786820a1a0d4c63b00a301440d485ff0bea0b5425382d3090d06a62fa823700a209940d487f9042e19020d4c2650c16190442d81a90ab600b44098217851618aa0d4c6430f7609b2028c5f5046e07d411b853305420b5c0d485ff094e1504244840f06f201443c782170aa506a6150853304d60d2c13f81a90e1213e430581810c550b5e030826b01421c24305863f0c56060406383750c8504a613281290d650b4e13287a50c8108de11b85f505aa1e6c243877b057b190c14f85cc8563157430d426f86d20aaa11bc53d0e16186a119c2650f4907fe32a85330abd07ae3f984ce81570394382821501561092056c06104d60284132808701e6156c056861b06be0a9c15f84870f6a1982043c0870aa6177415885da810f04042ad80ed010e0a9a0eec5530f76176a0ecc2371049049e1f8817f0f4a21a416f8520807f0ccc0a3880b06a2049c1a981dd03b20d0c1d481ff03d608cc22c83a1007e0af413742d189ee053442942c1891611540a388250bbe05e4175829f0d950aee2ed85dd06ce154a043c485010e1c34385869282931b2c1458674818f031c0a442378d2e12ca050c0a1046e09b61be863e846f09b42ff82370576129c3d7861a85770aec1be829f0bd10aee136823704ca17fc253848705760d743ee85e9053a1b9215dc26d0bfe129c243823704ca0d743ee82bb0d5e0a742ee42bb890e0fc443483d1053e0dec2f7426d846e09b4329837d0c0a187a136c29f0bc908de31f83750c81028605085ff0b9a08dc18986430e360aa211bc5cd01da195a050c5ff04da041c14e80a10b8a16841678313046e0ab2136c107053a167c050c5ff0142110c13284a7090a09b4422863c84db129c24382650a3a1ba211bc77b090d086e1de86f08143086c2ff82a10dba1b8417a86db0612149c243848b090a127c23682370aee01043ba808d014108de35682650fb206ec3d282ef0e9d086e1de86de83830f643cf821a820f00dc2cc404f809e00dc2ff84b3090a1c343ce85a2809f00dc2c280370b2a0a842d182f50b2e12ac2ff4037809e17fc01b829b020e07043d384b30e62121438687050ac2203c2fc41c18f4e1842083c107053617fc0e08361062e1cc4152848508fa08dc31e830504da203c2eb426d88ca03c211bc317054a121423684870e620dbc2bc85530576119413682d70ad9070614d85ff0d420c5c152848508da11f441983050ad6203c3304107853617fc08387a70c79041e14d85ff05820c5c0e085e90dca08dc08341c185a208dc0e081d306ea09c20e0c2d1046e0dd40e042d186ea1b9a160c61306ea1a8a138c3cf0af90706078857c815710c422480aa820f15ec0298735101e038408341af8536184201bc04f006e190c0768643038206ba128c177058212da0e0c5ff0e62156c18b82a90916123422a843f005a0a842e682f50e6a010430d80bd01c2042c31541af8c8617fc1b081af05420144078856a835f0a8415384870892172422e82f50781033606684b281e310d442b8734806f013c2ff8037007a06bc32e86150382133407841c1838218920d7c04f006e17fc32181af04a214cc2ad4251807a0944138802d0e8a0c5c20e846284e307042b642518d26070639387c3096506be2ff87b70c1503363e18704806f17fc01b80cd065e17ac15081af00a610da0d7c1af0de206c40708735095615c20d7c4350ac9033630a80378bfe182c01b81c1035206bc19783170ab6) (ReplayFast.packedGroup 6 0xaee15d82c1853208d431c42bb8576166215ec05f0c0a170a15dc5cd0562091c32142b18b9a0a2602f816f0c81065e0cb803900c909661cd805f073100e620f8039083109560de8474810b02141448751054504ee2ef813b0bad03de07b869e84570c2c36441fd84b209540fe41eb848e1b620edc3d904ca0b543da845f08de123c0f54193837a064c212842b07e211543d6822b03b507a613281e8801f190c2fa862b06be06ec00742ab855618c4167862d0c12099425c42ab8c6e031c2fa428b832618aa123c1bd06be05f404883cb084a091a143c477085a1fba13fc53f00cd09f614b862684e3002430e422d845a121a01cc455093e1c3401c426f8ff6106426a426d8612193a02dc16100b5093e210859c848f000439240898dc20224202423f847e099414c86cc847f12e414f86e084770a6414b85ec846f10940038478846b002431b41e983d21c9a119c823098a0bc43d142098012166a03ec07d0411088611086e4845b002c44242238c9e179a110c3330d41083e13b87e0841718142f341f1891607c42424207862e193a100c5b50df907fe14b86be83e3082c22a849f066d04e620f849f08aa10642f383370dd100e60cb835b037a120411a8725098a1c9c3d1820106e204e41a68039047607c20f5c13b058a0b8a0f4c42d0d01077606b806e8333017c321418d8332114c0c641d9849e1862068c3af083e112c401407b81de081c250807a810f074c04340a181a202820b6c18502d904be1db812e81cf044c00b40ad815a179c34480e50cdd02b605685d901ce175a097c3b9041e04ba0ebc2ff06122162096c01902590756200824707f2141a0e6c26f0be5071631f88310b99060e0c1802908290706015882e831f014c30d40fd862612d42fa40f98c9a0c42067c02d00e103360a381d880bf0a5c02f86368193034c0ea40bf893a0172056c0e901f9023e04782c280bf0ddc02f4069876a1de202fc6390013017c0568009110202b40048027059602fc320838506f20024034863e817f186c004877d015901a63e986428013156c056818f0382033400486f706fa190a00ec15b0a55002605681c100d2056c0178009054209ac06681c5017e03e4423862b0fc60074067863b1002111a05fc1c5019a02b40c781c100d2056c00485ff047e02fc064862b054e111c24380e303160d741f884b1112d071606680ad031e07142ff80f90c56067c26340f9838200f4034815b01f214aa0e2c0ad031e062c28540cd819a070630d81c10c0a063a0e0c61b031e02b441d80010b9a0a74439863c831f19040c781c1031e02b416d861a83830e14029863f103a17320c7c18f0c820de432141af8e1e1ffa0d4c323020d063e30d855d0579057e2a288330b41055627e81d70a0505361eb833106c905062c980ef0b4104ee16a842e825300643fa412786be213a083c3150a2d03b624383f11041033602985cc80d301a4056c0090b3101a6395860a809f00ac0c74037819e0eea004c037009e00240188068801302b401b80d7001102b61358061015a041c066804f0e6a0a840ee829f05ea15fc3dd86a4819b002422380e3044202d2056c04f006e0024050c6f9003213340ea4069834620ac004404f8c3600dc004880f006e002406b88290142002403082a104d601a4079814d009d028614f82b10b9901a61588551106e1722028c0d10eed00de31d805103ea00da028c051088600da028c0a1006e02b42ff805106c2033403485dd02520b3c37f406984ca1d0c07681ab00d103b62ef829d06ba134c31840cd854e12143868073039a1fc412f860505361aba050c03703ea00dc221803700c209ac05680a100a209ac2ff84a7090e0a841a5827f04ca033431581ab01aa049c30d40cd8e86186a056c05101e6173404bc6050c35021e25b883e807f0b3c17d8751055500de31d803700120a8401f81d30c1602b41a580870bfe0c4c25384870912103c3c7809700a60bd42bf837901ee09c204bc5530a6612b429185eb012e177a043c037010e002201fc037001202b430580cd005a021c2ff84a7090e00fc076813b0dfe0a7c167877b0d6904ee016864100e20b02076c31301ed00fe253848b08aa00242ee8147007e20942f580710bbd03363058009057603cc2ff84a70912103c3c7855a815b00dc004806104d60284043c0f30b9900de030826b006e17fc0508087015a04ec0a080ed0199050635688110dc104ee030826b006e028404385ff015a00f414d87930ca102b601e87d10c8604ec01e87d10f2602b43988641053614cc2bc413b894e1214386803d0fa201cc21c84a7090a1c3401e879305361c2c35740ad807a1e4c05640ed8cae05540ff40cd807a1e4c3e886a705361aa2056c1af0c2d021e030826b006e02842ff80870c760a9c24383f10922002418980ad0c160ccc0e0855b095a18aa056c31301ee16d430340ab81ee1822043c06104d600dc05580a0806f002401b8087015a02ac31d8009054e121c1f880950ad612b41a28608815b03443c48640810f021c0768642810f09b401bc037010e20c4305408780121b142ae856c806f00dc0568037010e187a056c08708221a7a043c049015900de03980090d8a021c2af40098bea04ec004822303ea0404030826b006e02ae3dd860a80130024055813b019a07d4080806104d600dc153848707e2)))) (q (q (ReplayFast.packedGroup 6 0xc9c0f081e506fe101c27684eb0eb20d3c2794015853a005402780890c7503b600786050bb1025604a869281a30a7c1ca409785420044042c00f0bfd013e2cc81f5009d01f61ec8084809f16640278059802200b402c8234809f166400a807d009e025c31f801100a6034425685cd01fa17fa068c30b0155025e185863f0d2201be1ec822507e201bc068404f80fa1f7c008802d10260fc4027407d88d21a7c07682a6809f18fc315807d0c15008e0dc810a802b0a6c02780150226008c04b410b8e82043c22840978d1e1ad414e82070bd9021e043882d03121862011c023105a0a7430d80970bb2177c18b82ad0916115412f87408047008c085801081b7035c1734023852a0024008802d01b61b0400486ab0bfe0a7418b85e1055a0acc0114113852a082200ac2950029043e386872910ed021e0e1835b054e08b43ea40158022014c104880f010e00242f080150cd5013e027801081ff0e342e340f3801e17f205ac0090d720d7405a40eb862e0702042c1890109036e1288695032a1a6a06ac7ed0916121424f80c58e1a08ca011c89503e1004600486370022008c14c85cc804718140114089854208aa041c48709160fc4224849f0e2e21a41d5851307ea048419483468047002404180230ae9020e00480230c92008c0418089077a0312044c01100460222062c02301060044011800905b6166a048c147012102a60bc83fd054d024608f81790d09008e2ad864101520ef400881d3004602442e182490bd606e42514091854200440e9802300be073c12f84d9018a0d7c14a80910b1216fc01a881507d2171c1c0828309f9024604882470efe121c25d85e705520bb409340c583a6097c2f685c5006a01dc01381ae8047190402f8011018a171401387ff0836121c14e80230551031600882db0b3102a6320860b0022017c15f86428113002415f860c8107002404140118c3600442ad401583860d6c15387d5090e121400584490e1a14e40ba80a900f1004611a80890252004414c81f50b9a00543054089846a0a642e684a50c850046008859900be0222008c0550021022628d86408023166400885cd094a009c04440118c8603541508011018a1664013828301b612942f4841502ee0e1c2f783b50306176c097850e81b7009c06d8027054203ac12d811706420e4a075c1ef0829035632183850b32009c06a80db912617aa06ac5990cfe0d2c0138415054e121409b8488818b179425286e0818714c4156407f84860f941ee82308023004430d407d87b201be0cd836c801b0d6c0e18185023e1da400687708023156c03f807d01aa030c03780c50886036c315860b05aa0d7c24d81810896004423040db81e617d2062c0c300de03cc062406f834e036c03740d580fe03542ff807f0b9a15541f340d585420bd41d240d182ce1a62061c4a50b9901fe03f855a816b0b3c3f4407f8c860df403f80d103890226044868e80ff01fc094864280ff01f406880ff0c8601fc0614081816a02dc040812d0396087c1d3407f8c1601fc1a2862a80ff068c2e680d50bfe0d7425387c1090e038c1f8837f016a02dc322807f043a0f440a9888f06c9030e2e680c301d60d2c2f8835d0f36121c0a880070f69030e06180eb8f8a17d2061c0350be21a2c1ae87e7037e0a9c243848507e21ed4386814d000e09a413380750e3e03ac0a7813501861d6a07fc113021e03fc062c0c5068a19a2062c0c50c55044e089812980be1902089c21b0d49043e028860a81ff1fe430540d180120a6414f86d4818b062419540b385321a72058c02b082e107c2258782811310cc2f6407d8b3201f4320851b0ab501f60cc80550b9a12942ad4055853208d2020c041036e01f402a403b8326019a007c61b058200ec007842101620344004820f011216e2058c00f0842096419080d1001202c42dc8589018a17141ca81bd07be0f6c2db884102f6169405982950b7d03160078421057902c6068800f04b20c84158839507be0f6c12f8841051603fc2ef85d7018a02c43b040ff85160e7a068c00f084216ec2f181eb0bc6003c21082890b750196139815705c900ee007803b009f10842cc403b809e0a6402782970076176c06885ec8077013c0078639052e097c01d8065070205f412384cb0d4a1bcc154818d060e1b2c39b86e880cb091c352852d0ddd00ee027800f084218e414b8641047a00ec1cb404f801e108403286390012013c34e40898bc205bc12386410107017c36a4065841216ea01dc3f708420bcc0328445052a1064386841f093e120c011882310c213143d182f10271008e18086e8802f005c07f810e801f0aec007829d01e6008c33686db05b200ec34f82990ff20a7c36680890d8500ee007829d00461b6c15d80f30cda0b6411f40238576003c0798041005a00ec1de82990ff20274320817f053e0e541cb835910f6058431b809b102e0d541ab82650292020c011813d027e047439a811308120f3443084af0e521c72041c083025100ee15d800f01e60a7401686390076017c41c806d053205dc155808780121b5201dc2bb001e03cc14e8641053e0a6401d80db0e6900ee043863704ca0aac0a4400f85760b0c02f86c5005a20e403681770076173c15d82c300be1b14016883900da05dc007403b839e097c26c800f0dc21b0c01d866c8587173432086050c71) (q (ReplayFast.packedGroup 6 0x3a431e4015802a008402e80590b31017601f82ac80b301cc006800100be097c0108011090a1c3403c80e500b2033c2fa40598c360f0c315403f82020c4c2974015802a016400682a1007e096202cc00d0042004400b802f10560c5c156806701ca17d201fc00d0042040403980650a6200fa00ac00d0042040400b800102ee06b42d883fd018500360108015001a015402881c3008d015608080ca80a312cc0104047890e121420d870d0992018a006c021002e00040238339096600540008017034a00440ad8021090a1c340e183a30996038c07281870bea003431540478042000400b81a50022056c09881cb023a0a9c243848508921c341af81c3074605d407180e5042602ec2fa40218bfe017401082dd00020a84008800f002e06941c38385025e0144322863f020e0a54191402180020a84008800f002e06941c3838500aa008436e86e3025e06a2010c2a7090a18f438682a10022003c00b800100be0e140d2815b070e04bc0288047013a008400e825b01be0f8403f81b503aa221c3c382e901c619dc02c82028043000400b82a10022003c0d2815b00c200bc3c2802101921f8c1f785f480a30024150827b00a1015600082a10022003c1c38385052a015202ec001002e016e1de859880b30cec44b403f8002017c18d81cf04be13fa00bc01700470664000401780b2008c01f805b002e02a400080110d5a16c42a084a7005a199424380710892076201fc05b002e000400885ab0d3e1a4c0168541094e1984245807108aa102a011c05900b6005c08080730542000402f80110c1608d4011829500ca00b43a28317039e097c01f826103c60c9c29b402380ba0c5c03282ad090e1124011810100e607740568067890a1c343d1861a80cb04042d880c3025616fa02ec31700e6000402f81cf04be0a8412c831b09fd016e000801700be016c352800100be004429980eb0b89016e02c8015802a004200bc01700b6000402f873a80b7005c02cc0b10c1501561508011001209ec10880518a1e1b441da86d6807f0e040004017802e17fa011c1770ec5005e00882a1001e005600085330b31003606c80808003190400080550b99002e0c780108003002c0b7861b001600340c5835d062e12cc2228487090a0014000841b0892029c386817300ea019c2fa821301c602f405b400d801a08d400580150c8617fc008804702b602743a9809b03920dfc295864503f218aa00ac6f700150036006800b03be1052006c00b00c207b2005c00b00b2005402882a10022003c01f800d046a0a5c14c85d5053209ac091834b012a17440418526801b014430d400b80220a84028800f002a002c00680170bfe09b42ff8023052e080200bc0171012193a011c0090e021bd2006c00b00b20054028800d012e09b404b882d0c62065401140178542004400780d50d11002e02c801500a2003402e800b002e09f400a805100ba0a84008800f0016075c1548485001202d435b40178542004400781d70552121438680650d7a150433384c10e7e18c2005c05d0012016400a805100220034016803f105a1864037807d061203a43c985270016121c24683f1089210fc042801700b50216028803f0d760dec428862880fb07fc35c406f80a200340438059802a014402c806f0542004400785ff00120214044800900fa08e4293409585321762037c06f00b2005402882a10022003c0eb86af0bba1ab438382990d56099416787bc8113002411d86d5053e1782042c0b30bb501f62f382990d9d01be006805101e20042036c2a10109019607483a280bb004402882a101e501660288059046a0a5c02e8309055201cc14b80e9090a1c3412f807880bb0a84008800f0cf603543474059802a0144006805900e60a84008800f0d421abc344819100121b3c14b86e9056606f443083cd00ba1b6c07c81f1094d017607082f70445016600a80510c620a84008800f0d5e1a24421802280a3003402c803e802f024c0848105044e08a43ed400d807e00542df800d0b4e005c2d885270012122c24285b9093e0a5c2e280c50532162200bc00d0b4e0c2400880530b12082407482970b8a0efc154400d80220a8400780530b121d74006820f0b7100362d5800d0b7a0044150800f00a616243ae85b9052e17140b683d101fd003600882a1001e005c2dc815d0019005e00882a1001e014c3ae8588801b16ac00882a1001e014c2c482970b8a005c2d282d901de003200bc27700ba026c0b280d3002e019412b8349017d013e36182fd0c6900fe00a803f0542074c068820b009e0c2415081d30d91013e00882a103a603b201fc01500220a8411a8599009e014400781d70d5e19ec35683250552121c24883f1100e186403681ab09b61e2c27d80bd007d01b604a86b080a3013c00880470542014c0288205064a136c036877703461d4c05e84fb01260a94246843f00de01f401fc4d306c600fa03ec01100a61a242f385410cde12b41a2863080df179436d87950d0d01b61508325040a136c052851508d2160c11040518022014c027802d102601b43bb8051017a0a9c242806f06160a9c243849100fa04ec0e6863080df179436d83ef0cd901b631f806d002200b440982a3090e03dc03780aa80db0c2c18086da809f186c0088421005a0a8402981f5101e01b405280fb015a13c433c831709de) (ReplayFast.packedGroup 6 0xbe400e81a10722171c09783d107d20ed420184d708f2138c0fd84e4803b01742df82f9059e0b741ad8017089e0e442e3826307d20ed420184d708f2138415784de8037003c08080730002006c2ad803f0c35006e00b828d002e0074009800f00360684016828107221b3401186d6805b134423b842d008218ea011c31f0045006e31b801706b60994268846f08f20b642fa801b0c75007603981010002003c02e8579002b009c3cb400f8c82005c0078735017a00b42d686c500e604040308001084201741ad801507160a341c7801d0c3618dc167835b04ca0fcc3e6848f009d0076367866f007a18c200ac0730202003c0308001002e00b42d686c500ba0a341ad843502ee1cd405e8015059e0be42498046802b1b3c33780c70c61003e320801d001e004c02e8015041e18f4167861b03d218da00ac017051a003c00e807300ba005401882cf00ae00e200ac5b90b8200542d8401d801e004c00b805d0e2a0e3c00e86e70da61bb4167835f0095007600b80130e2a00bc00e81b500c500be00b800f005e0d6c009871500ba00cc167803b008f1b043df86c680770be41678143091e0fcc31b40338c621b3c372881907da0142017c35b00e6004c38a805d0b7e16e43c084be801f190402f807302020004009801700ba0a340078033071609e441e808d02de0dbc3568629063e037c01780468067017c00b828d00ae0152018c16f0d5d003e080807300260004146805d0316003c01882790e2200cc315835b0c3606f431b81e90e2620540c982f104fd00e635887bf0d55003e0c586af0c62003c0de80390d9e00ec389405f8c82004c00b871500be00740da838f00c718dc23a863e80bf005c009871500be1b041c786c700ce1efa02fc01700261c541c78065002e0404039800100be09bc0314067802e017c009871505b2018c032c1c3002e006c36684750db9018e00987150cd60e3c346867080bf004c38a805d0d9e0e3c34686e480bb0a3c00b4059901a13d2026c60b0c7e0ccc0a5804d0c8900fe01381f7007d00f601e81da80af18dc408863e80ab1894311868d0c39014e0e1842280a30d6c0cf87468087010c30d40138026010e12385988027010c30d4007828e06441998791000e004a021c0170b320e3c1c4860b008618fa026c3b505721262025c26508f62062014c35b00520ccc0a5836b00261eaa023c6af075a1aaa022c38f002d010e0ce864080830c7c06f825b050a046404580a301c608340f387ee806300c431f403f832e1bb2018c61b102218da007c28d001d007e1c480168037034c18f888b0f920ec415b8391024900660148035028a012a008c24d01ca030408187a28017070c391833e801316c42e185bf007e171a000c0010c060024000800b002200642e7836f008200c440f83bd097a073c00d855f0c5e19542fb8035003d006e018882907160a3413c81610e7220f4147801b01ce04440468133056a0b1c0aa861a80830104307861f0ed6157a020c28f0d8a0a341c586470c3e19442fb8659037a00f4181807a80330024000838f0021002e2cf80018bfe0024000800b002e0e0c2e6852502ee03740358025063e01040de8019006a1d9c213840f009a024c08a811b01c6092c3d94019808206f406e828f0a4a01ac00c828d063e010c05c80db0ffa0f2411783b107160f8a021c5750af2159c26880ef050d010606e828f008214940bb806b00320a34414831f0ade181c0d88043017208bc06d4043848a047c3cc4041863e037426680a1015e037412e81f302b1002e004800b00020e3c2c2828f0a8a0a342cd859702be0f1c3b3403f837a0d6c446402f863e222c0e882410231007e1ad81c3031208540b8807680031084000827907160c7c146828f003e0dbc2c5858d02d6164200fc279063e0e0c1c7828f051a0e2c210803f02c200bc388883d0e72006c0478045008604cc02080df00ae07f407a8119003e058a020c0af01a604340a082c8807f0c7c147803f01be222c1b781fb0b8e14442df403f8366171c2df823d060614d2000c001049d002631d85ff002e166406e8829084200fc30980090bd21dac2bd400980121ac201fc03f01ba20a4210852502ee01041ff85cc808302442b5403f8c3600263b9800880470c0c2864021805a10d40f28274802f000431c40158b8609542c440118002192a006c0010c01002e000859c8013037418f84cd072202ba000c00100be190c00b800d05420004008801500a6003c004803f005a10d439a829d107201042ff8809064a002c2828381095100260118011002a014c000803f005a0a643a2880f0c360024010403f802a00240e34023802a0044029806c801b008c006801785b6005a006c047001a005c0e98097007e0a84008800f000201440168015053a10d439a832510720104282824d0d320244363400d801a011e0238598801b005c0e98097001200440008051005a1d14006880f053200860dd8020801b005c00685e90bb603342ef4051802e16ac04885c0808f0ef400040178c36004402980158b9a00360008199008e091c0088017002a00341078270808f000400b83bd0022005c00a820f0411008636088490cd50056006805d0042005402c8055008e014202ec0730002017c12f4059800201cc00680210542005402f825f04b20f6c0288485008e1c3405e80790f62))) (q (q (ReplayFast.packedGroup 4 0x32003c0170ab616642998021071e19040e180628003003c004800700b6003c000807306de073c00a82cf0c3606f426c84b90c15005602e863c801f007c003400180e6001c0808001002e0e24004c2470c35001e3208009002e003c003838f0036207c00a855a803701cc0808061000201742ad80350c7a0b3c17c8015105202f4011876d0c31005630584570c35001e039810100120184000800f00ba0dbc00a801b103e05a40e7825f000e016430d40078af215ec2b6856b059e001a00dc07302020184000805d0ab6007416782f900360b344148177017a008c36383ff0c31008e16783d905c2125424188630c35006e421801b08fe1a6200ec6e50c621abc0ca83fe802b00240078015002d006e1ec860b005218fa00ac0730202018400081f50ab60e4402640098c82002400e800f0029002600e801b001e005c02e854b006a0e2c004401d808a006e1ad800f00ba006c00e802d002b0054011402d8b7e152c2d885c1059e1d9c11b81f68047091c2b6401d8036004c007801700ba007401181a1072204bc016801505f20b3c1ad857b0b020f441f483b50806135c26e8478805b1b94375830d00d1008e00e80170036003c02e8023072200542c08573006e130c1d9402386b614a4318401d80360d6c009801700ba0dbc2df85c1059e) (ReplayFast.packedGroup 3 0x182a002c00b0ece10ac22a81bd0012001400686410c7620b43a0862a801b005c04c804900020c3c007400580161d9c213840f0432001421284490132006428986a28017001c30d40098b32000400685fe800f002c2ad80070012003604c80528017002c00b8715001a0e24009838f0dd9004e10b86d2801b1bdc003400b802e0e3c00b800b001a0e24376400d800e184c01587968017007c0038641033a182a004c0090712001c0058001001a00241c7868a801b001c0308013000200342b48715042e1a0a005c001004e070c3cb83d50845001e00f8641000e16640fa80350016182a007c09f09ce0abc27440098002)) (q (ReplayFast.packedGroup 2 0x14003800b0ab60a3421a8637035a0f143054007801606f400280170006156c320828d086a018c31b81770fca094c1c58644800b001c0214003800217fc04c800900161d9c2138429081e10f410c8025000a00343c680030c7620b406b862b002217d2001c09900061c6431580710be9003600580990032) (ReplayFast.packedGroup 0 0x5c14985cd0002190c1488016800300042ff8003002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14107 : (runProg 6 (evenMask 217) (s14107,get4 s14107 0) p14107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h72 h74 h85 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6193 u10 10) u34 34) u74 74) u98 98)
  have u89 := (R (R (R (R Z6194 u10 10) u34 34) u74 74) u98 98)
  have u59 := (R (R (R (R Z6195 u10 10) u34 34) u74 74) u98 98)
  have u123 := (R (R (R (R Z6196 u10 10) u34 34) u74 74) u98 98)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s14107 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u27 Z1399 27),Z3277,(R (R Z7194 u10 10) u74 74)⟩,⟨(R u65 Z450 65),(R (R Z1868 u98 98) u108 108),Z3668,Z7429⟩,⟨Z777,(R u44 Z2440 44),(R (R (R Z4839 u8 8) u36 36) u72 72),Z777⟩,⟨(R u21 Z1100 21),(R u120 Z2896 120),(R (R Z6847 u34 34) u98 98),(R u21 Z1100 21)⟩⟩,⟨⟨(R u65 Z31 65),(R (R Z1495 u85 85) u89 89),Z3380,(R (R Z7233 u10 10) u74 74)⟩,⟨(R (R Z614 u74 74) u108 108),Z2011,Z3757,(R (R Z7526 u34 34) u98 98)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2477,(R Z5092 u36 36),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1132,(R u121 Z2932 121),(R (R Z6912 u10 10) u74 74),Z1132⟩⟩,⟨⟨(R u65 Z115 65),(R u91 Z1586 91),Z3489,(R (R (R (R Z7254 u10 10) u34 34) u74 74) u98 98)⟩,⟨Z674,(R (R Z2220 u108 108) u123 123),Z3825,(R (R Z7688 u34 34) u98 98)⟩,⟨Z989,Z2600,Z5822,Z989⟩,⟨(R u21 Z1162 21),(R u57 Z3111 57),(R (R Z6997 u34 34) u98 98),(R u21 Z1162 21)⟩⟩,⟨⟨Z247,Z1656,Z3577,(R (R Z7310 u34 34) u98 98)⟩,⟨Z717,(R Z2353 u38 38),Z4667,(R (R Z7757 u34 34) u98 98)⟩,⟨Z1031,Z2753,(R (R Z6759 u10 10) u74 74),Z1031⟩,⟨(R u120 Z1231 120),Z3204,(R (R Z7128 u34 34) u98 98),(R u120 Z1231 120)⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u91 Z1425 91),Z3313,(R (R Z7204 u10 10) u74 74)⟩,⟨(R u91 Z541 91),(R u37 Z1885 37),Z3691,(R (R Z7448 u34 34) u98 98)⟩,⟨(R Z802 u8 8),Z2444,(R (R Z4857 u8 8) u72 72),(R Z802 u8 8)⟩,⟨(R u21 Z1104 21),(R u120 Z2901 120),(R (R Z6891 u34 34) u98 98),(R u21 Z1104 21)⟩⟩,⟨⟨(R u1 Z38 1),Z1514,Z3386,(R (R Z7237 u10 10) u74 74)⟩,⟨Z634,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),Z3792,Z7555⟩,⟨Z906,(R u57 Z2490 57),Z5382,Z906⟩,⟨Z1137,(R u57 Z2950 57),Z6947,Z1137⟩⟩,⟨⟨Z141,(R u91 Z1598 91),Z3519,(R (R Z7262 u10 10) u74 74)⟩,⟨Z685,(R u44 Z2229 44),Z3854,(R (R Z7694 u34 34) u98 98)⟩,⟨Z1003,Z2630,Z6719,Z1003⟩,⟨Z1181,(R u121 Z3138 121),(R (R Z7039 u10 10) u74 74),Z1181⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R u37 (R u1 Z1678 1) 37),Z3613,(R (R Z7343 u34 34) u98 98)⟩,⟨Z733,(R (R Z2380 u102 102) u109 109),(R (R Z4744 u8 8) u72 72),(R (R Z7761 u34 34) u98 98)⟩,⟨Z1038,(R (R Z2777 u38 38) u56 56),(R (R Z6783 u34 34) u98 98),Z1038⟩,⟨Z1307,Z3219,(R (R Z7133 u34 34) u98 98),Z1307⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u91 Z1430 91),Z3351,(R (R Z7210 u10 10) u74 74)⟩,⟨(R u91 Z558 91),(R u103 (R u101 Z1987 101) 103),Z3743,Z7474⟩,⟨Z815,Z2449,(R (R (R Z4867 u8 8) u36 36) u72 72),Z815⟩,⟨Z1108,(R u120 Z2905 120),Z6900,Z1108⟩⟩,⟨⟨(R u65 Z67 65),Z1550,Z3443,(R (R Z7243 u10 10) u74 74)⟩,⟨(R Z643 u5 5),(R u57 Z2083 57),Z3811,(R (R Z7648 u34 34) u98 98)⟩,⟨Z932,Z2552,Z5394,Z932⟩,⟨(R Z1143 u85 85),(R u121 Z2978 121),(R (R Z6972 u34 34) u98 98),(R Z1143 u85 85)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z1622,Z3545,(R (R Z7278 u10 10) u74 74)⟩,⟨Z699,(R u37 Z2281 37),Z3875,(R (R Z7737 u34 34) u98 98)⟩,⟨Z1011,(R (R Z2670 u36 36) u56 56),(R (R Z6731 u10 10) u74 74),Z1011⟩,⟨(R Z1198 u85 85),Z3172,(R (R Z7048 u10 10) u74 74),(R Z1198 u85 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z1788 u36 36) u39 39),Z3645,(R (R Z7358 u34 34) u98 98)⟩,⟨Z747,Z2398,(R (R Z4778 u8 8) u72 72),(R (R Z7766 u34 34) u98 98)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z2829 u39 39) u56 56),Z6826,(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z3260 u123 123),(R (R Z7173 u10 10) u74 74),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1467 21),Z3372,(R (R Z7227 u10 10) u74 74)⟩,⟨(R u44 Z583 44),(R u103 (R u101 Z1997 101) 103),Z3752,(R (R Z7512 u34 34) u98 98)⟩,⟨(R Z827 u72 72),Z2455,(R (R Z4901 u8 8) u72 72),(R Z827 u72 72)⟩,⟨Z1112,(R u120 Z2910 120),(R (R (R (R Z6907 u10 10) u34 34) u74 74) u98 98),Z1112⟩⟩,⟨⟨(R u1 Z99 1),(R u27 Z1570 27),Z3463,(R (R (R (R Z7249 u10 10) u34 34) u74 74) u98 98)⟩,⟨(R (R Z669 u69 69) u109 109),(R (R (R Z2169 u74 74) u98 98) u108 108),Z3818,Z7655⟩,⟨(R u27 Z945 27),Z2574,Z5625,(R u27 Z945 27)⟩,⟨(R u21 Z1151 21),(R Z3100 u123 123),(R (R Z6992 u34 34) u98 98),(R u21 Z1151 21)⟩⟩,⟨⟨(R Z190 u72 72),Z1644,Z3563,(R (R Z7282 u10 10) u74 74)⟩,⟨Z707,(R u37 Z2291 37),(R (R Z3995 u8 8) u72 72),(R (R Z7746 u34 34) u98 98)⟩,⟨Z1026,(R u120 Z2692 120),(R (R Z6752 u10 10) u74 74),Z1026⟩,⟨(R (R Z1224 u8 8) u56 56),Z3178,(R (R Z7072 u34 34) u98 98),(R (R Z1224 u8 8) u56 56)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z1863,Z3661,(R (R Z7401 u34 34) u98 98)⟩,⟨Z758,(R u44 Z2436 44),(R (R (R Z4803 u8 8) u36 36) u72 72),Z7807⟩,⟨(R u21 Z1096 21),(R u120 Z2889 120),(R (R Z6843 u34 34) u98 98),(R u21 Z1096 21)⟩,⟨(R u91 Z1387 91),Z3265,(R (R Z7183 u10 10) u74 74),(R u91 Z1387 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u27 Z1402 27),(R Z3285 u56 56),(R (R Z7196 u10 10) u74 74)⟩,⟨(R (R Z455 u74 74) u89 89),(R (R Z1870 u98 98) u108 108),Z3670,(R (R Z7444 u34 34) u98 98)⟩,⟨(R Z798 u8 8),(R u44 Z2441 44),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z798 u8 8)⟩,⟨(R u21 Z1101 21),(R u120 Z2897 120),Z6881,(R u21 Z1101 21)⟩⟩,⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z1498 u85 85) u89 89),Z3382,(R (R Z7234 u10 10) u74 74)⟩,⟨(R (R Z615 u74 74) u108 108),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),Z3776,(R (R Z7528 u34 34) u98 98)⟩,⟨Z883,(R Z2482 u108 108),(R Z5269 u36 36),Z883⟩,⟨Z1133,(R u121 Z2933 121),(R (R Z6915 u10 10) u74 74),Z1133⟩⟩,⟨⟨(R u65 Z116 65),(R u91 Z1592 91),Z3496,(R (R (R (R Z7255 u10 10) u34 34) u74 74) u98 98)⟩,⟨Z675,(R (R Z2221 u108 108) u123 123),Z3830,(R (R Z7691 u34 34) u98 98)⟩,⟨Z992,Z2604,Z6713,Z992⟩,⟨(R u21 Z1164 21),(R u57 Z3112 57),(R (R Z6998 u34 34) u98 98),(R u21 Z1164 21)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z1658,Z3579,Z7318⟩,⟨Z724,(R Z2354 u38 38),Z4723,(R (R Z7758 u34 34) u98 98)⟩,⟨Z1032,Z2762,(R (R Z6760 u10 10) u74 74),Z1032⟩,⟨Z1238,Z3206,(R (R Z7129 u34 34) u98 98),Z1238⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u91 Z1426 91),Z3319,(R (R (R (R Z7205 u10 10) u34 34) u74 74) u98 98)⟩,⟨(R u91 Z544 91),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z3694,(R (R Z7449 u34 34) u98 98)⟩,⟨(R Z803 u8 8),(R u44 Z2446 44),(R (R Z4858 u8 8) u72 72),(R Z803 u8 8)⟩,⟨(R u21 Z1105 21),(R u120 Z2902 120),Z6892,(R u21 Z1105 21)⟩⟩,⟨⟨(R u1 Z41 1),Z1516,Z3388,(R (R (R (R Z7238 u10 10) u34 34) u74 74) u98 98)⟩,⟨(R Z639 u5 5),(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56),Z3794,(R (R Z7643 u34 34) u98 98)⟩,⟨Z909,(R u57 Z2499 57),Z5383,Z909⟩,⟨Z1138,(R u57 Z2951 57),(R (R Z6949 u34 34) u98 98),Z1138⟩⟩,⟨⟨(R Z162 u8 8),Z1606,Z3524,(R (R Z7266 u10 10) u74 74)⟩,⟨Z686,(R u44 Z2230 44),Z3861,(R (R Z7695 u34 34) u98 98)⟩,⟨Z1005,Z2647,(R (R Z6721 u34 34) u98 98),Z1005⟩,⟨Z1182,(R u121 Z3144 121),(R (R Z7041 u10 10) u74 74),Z1182⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z1765,Z3620,(R (R Z7353 u34 34) u98 98)⟩,⟨Z735,Z2383,(R (R Z4768 u8 8) u72 72),(R (R Z7762 u34 34) u98 98)⟩,⟨Z1041,(R Z2778 u38 38),(R (R Z6796 u34 34) u98 98),Z1041⟩,⟨(R (R Z1330 u10 10) u25 25),(R Z3234 u59 59),(R (R Z7134 u34 34) u98 98),(R (R Z1330 u10 10) u25 25)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z1447,Z3352,(R (R Z7211 u10 10) u74 74)⟩,⟨Z565,(R u103 (R u101 Z1988 101) 103),Z3746,(R (R Z7502 u34 34) u98 98)⟩,⟨Z816,Z2450,(R (R Z4876 u8 8) u72 72),Z816⟩,⟨Z1109,(R u120 Z2906 120),(R (R Z6901 u10 10) u74 74),Z1109⟩⟩,⟨⟨Z88,(R u27 Z1558 27),Z3446,(R (R Z7245 u10 10) u74 74)⟩,⟨(R Z644 u5 5),(R u121 Z2093 121),Z3814,(R (R Z7649 u34 34) u98 98)⟩,⟨Z933,Z2554,Z5400,Z933⟩,⟨Z1147,(R u121 Z2981 121),Z6978,Z1147⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z1626,Z3546,(R (R Z7279 u10 10) u74 74)⟩,⟨Z701,(R u37 Z2284 37),Z3881,(R (R Z7738 u34 34) u98 98)⟩,⟨Z1016,(R (R Z2673 u36 36) u56 56),(R (R Z6738 u34 34) u98 98),Z1016⟩,⟨Z1201,Z3173,(R (R Z7050 u10 10) u74 74),Z1201⟩⟩,⟨⟨Z300,(R Z1815 u97 97),Z3647,(R (R Z7359 u34 34) u98 98)⟩,⟨Z752,(R Z2404 u39 39),(R (R Z4781 u8 8) u72 72),(R (R Z7768 u34 34) u98 98)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z2830 u39 39) u56 56),(R (R Z6829 u34 34) u98 98),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u91 Z1379 91),(R Z3262 u123 123),(R (R Z7177 u10 10) u74 74),(R u91 Z1379 91)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1470 u25 25),Z3373,(R (R (R (R Z7228 u10 10) u34 34) u74 74) u98 98)⟩,⟨Z596,(R u103 (R u101 Z1998 101) 103),Z3753,Z7513⟩,⟨(R Z829 u72 72),Z2464,(R (R Z4902 u8 8) u72 72),(R Z829 u72 72)⟩,⟨Z1113,(R u120 Z2911 120),(R (R Z6908 u10 10) u74 74),Z1113⟩⟩,⟨⟨(R u1 Z100 1),(R u27 Z1572 27),Z3469,(R (R (R (R Z7251 u10 10) u34 34) u74 74) u98 98)⟩,⟨(R (R Z670 u69 69) u109 109),(R u44 Z2175 44),Z3820,Z7658⟩,⟨(R u27 Z954 27),Z2585,(R Z5761 u36 36),(R u27 Z954 27)⟩,⟨(R u21 Z1152 21),(R (R Z3101 u108 108) u123 123),(R (R Z6993 u34 34) u98 98),(R u21 Z1152 21)⟩⟩,⟨⟨Z191,Z1646,Z3572,(R (R Z7284 u10 10) u74 74)⟩,⟨Z711,(R u37 Z2296 37),(R (R Z4023 u8 8) u72 72),(R (R Z7754 u34 34) u98 98)⟩,⟨Z1027,(R u37 Z2703 37),(R (R (R (R Z6754 u10 10) u34 34) u74 74) u98 98),Z1027⟩,⟨(R (R Z1225 u8 8) u56 56),Z3198,(R (R Z7085 u34 34) u98 98),(R (R Z1225 u8 8) u56 56)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z1865 u98 98) u108 108),Z3663,(R (R Z7424 u34 34) u98 98)⟩,⟨Z772,Z2437,(R (R Z4806 u8 8) u72 72),Z7811⟩,⟨(R u21 Z1097 21),(R u120 Z2890 120),(R (R Z6844 u34 34) u98 98),(R u21 Z1097 21)⟩,⟨(R u91 Z1388 91),Z3268,(R (R Z7185 u10 10) u74 74),(R u91 Z1388 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u91 Z1423 91),Z3294,(R (R Z7199 u10 10) u74 74)⟩,⟨(R u27 Z518 27),(R u37 Z1882 37),Z3689,(R (R Z7445 u34 34) u98 98)⟩,⟨(R Z799 u8 8),(R u44 Z2442 44),(R (R Z4852 u8 8) u72 72),(R Z799 u8 8)⟩,⟨(R u21 Z1102 21),(R u120 Z2898 120),(R (R Z6884 u10 10) u74 74),(R u21 Z1102 21)⟩⟩,⟨⟨Z35,Z1500,Z3384,(R (R Z7235 u10 10) u74 74)⟩,⟨(R (R Z617 u74 74) u108 108),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z3786,(R (R Z7529 u34 34) u98 98)⟩,⟨Z898,(R Z2483 u108 108),(R Z5270 u36 36),Z898⟩,⟨Z1134,(R u121 Z2940 121),(R (R Z6922 u34 34) u98 98),Z1134⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1596 91),Z3508,(R (R (R (R Z7256 u10 10) u34 34) u74 74) u98 98)⟩,⟨Z679,(R u44 Z2224 44),Z3835,(R (R Z7692 u34 34) u98 98)⟩,⟨Z1001,(R Z2616 u59 59),(R (R Z6714 u10 10) u74 74),Z1001⟩,⟨Z1173,(R u57 Z3117 57),(R (R Z6999 u34 34) u98 98),Z1173⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R u37 (R u1 Z1672 1) 37),Z3596,(R (R Z7333 u34 34) u98 98)⟩,⟨Z726,(R (R Z2377 u102 102) u109 109),Z4727,(R (R Z7759 u34 34) u98 98)⟩,⟨Z1034,(R (R Z2774 u38 38) u56 56),(R (R Z6761 u10 10) u74 74),Z1034⟩,⟨(R u120 Z1240 120),Z3208,(R (R Z7131 u34 34) u98 98),(R u120 Z1240 120)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u91 Z1428 91),Z3326,(R (R Z7206 u10 10) u74 74)⟩,⟨(R u91 Z548 91),(R u103 (R u101 Z1985 101) 103),Z3696,(R (R Z7450 u34 34) u98 98)⟩,⟨Z804,(R u44 Z2447 44),(R (R (R Z4861 u8 8) u36 36) u72 72),Z804⟩,⟨Z1106,(R u120 Z2903 120),Z6896,Z1106⟩⟩,⟨⟨(R u65 Z62 65),Z1521,Z3390,(R (R Z7239 u10 10) u74 74)⟩,⟨(R Z640 u5 5),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z3799,(R (R Z7646 u34 34) u98 98)⟩,⟨Z930,Z2541,Z5387,Z930⟩,⟨Z1140,(R u121 Z2974 121),Z6956,Z1140⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z1620,Z3525,(R (R Z7268 u10 10) u74 74)⟩,⟨Z687,(R u44 Z2235 44),Z3866,(R (R Z7735 u34 34) u98 98)⟩,⟨Z1008,Z2651,Z6727,Z1008⟩,⟨Z1183,Z3158,(R (R (R (R Z7043 u10 10) u34 34) u74 74) u98 98),Z1183⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z1786 u36 36) u39 39),Z3642,(R (R Z7356 u34 34) u98 98)⟩,⟨Z738,Z2385,(R (R Z4770 u8 8) u72 72),(R (R Z7763 u34 34) u98 98)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z2779 u38 38) u56 56),(R (R Z6819 u34 34) u98 98),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z3258 u123 123),(R (R Z7135 u34 34) u98 98),(R (R Z1354 u74 74) u89 89)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1455 21),Z3353,(R (R Z7212 u10 10) u74 74)⟩,⟨Z570,(R u103 (R u101 Z1995 101) 103),Z3747,Z7503⟩,⟨(R Z825 u72 72),(R u44 Z2452 44),(R (R Z4883 u8 8) u72 72),(R Z825 u72 72)⟩,⟨Z1110,(R u120 Z2908 120),(R (R Z6903 u10 10) u74 74),Z1110⟩⟩,⟨⟨(R u1 Z89 1),(R u27 Z1560 27),Z3447,(R (R Z7247 u10 10) u74 74)⟩,⟨(R (R Z666 u69 69) u109 109),(R (R (R Z2165 u74 74) u98 98) u108 108),Z3816,(R (R Z7650 u34 34) u98 98)⟩,⟨Z935,Z2559,(R Z5466 u36 36),Z935⟩,⟨Z1148,(R u44 Z3069 44),Z6979,Z1148⟩⟩,⟨⟨(R Z188 u72 72),Z1635,Z3550,(R (R Z7280 u10 10) u74 74)⟩,⟨Z705,(R u37 Z2285 37),Z3883,(R (R Z7739 u34 34) u98 98)⟩,⟨Z1021,(R u120 Z2685 120),(R (R Z6749 u10 10) u74 74),Z1021⟩,⟨Z1202,Z3174,(R (R Z7051 u10 10) u74 74),Z1202⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z1851,Z3649,(R (R Z7360 u34 34) u98 98)⟩,⟨Z753,(R Z2406 u39 39),(R (R Z4785 u8 8) u72 72),Z7782⟩,⟨(R u21 (R Z1068 u5 5) 21),(R u120 Z2886 120),(R (R Z6839 u34 34) u98 98),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u91 Z1380 91),(R Z3263 u123 123),(R (R (R (R Z7178 u10 10) u34 34) u74 74) u98 98),(R u91 Z1380 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1476,Z3375,(R (R Z7229 u10 10) u74 74)⟩,⟨Z608,(R u103 (R u101 Z1999 101) 103),Z3754,(R (R Z7522 u34 34) u98 98)⟩,⟨Z830,Z2465,(R (R Z4903 u8 8) u72 72),Z830⟩,⟨Z1114,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z6909 u10 10) u74 74),Z1114⟩⟩,⟨⟨(R u1 Z101 1),(R u91 Z1584 91),Z3472,(R (R (R (R Z7252 u10 10) u34 34) u74 74) u98 98)⟩,⟨Z671,(R u44 Z2179 44),Z3823,Z7673⟩,⟨(R u91 Z973 91),(R Z2590 u98 98),(R Z5773 u36 36),(R u91 Z973 91)⟩,⟨Z1158,(R (R Z3103 u108 108) u123 123),(R (R Z6995 u34 34) u98 98),Z1158⟩⟩,⟨⟨(R Z192 u72 72),Z1652,Z3574,(R (R Z7290 u10 10) u74 74)⟩,⟨Z712,Z2329,(R (R Z4039 u8 8) u72 72),(R (R Z7755 u34 34) u98 98)⟩,⟨Z1028,(R u37 (R u21 Z2710 21) 37),(R (R Z6756 u10 10) u74 74),Z1028⟩,⟨(R (R Z1227 u8 8) u56 56),Z3199,(R (R Z7108 u34 34) u98 98),(R (R Z1227 u8 8) u56 56)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z1866 u98 98) u108 108),Z3665,Z7426⟩,⟨Z774,Z2438,(R (R (R Z4816 u8 8) u36 36) u72 72),Z7835⟩,⟨(R u21 Z1098 21),(R u120 Z2892 120),(R (R Z6845 u34 34) u98 98),(R u21 Z1098 21)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z3271,(R (R Z7190 u10 10) u74 74),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u91 Z1424 91),(R u120 Z3307 120),(R (R Z7203 u10 10) u74 74)⟩,⟨(R u27 Z531 27),(R u37 Z1883 37),Z3690,(R (R Z7447 u34 34) u98 98)⟩,⟨(R Z801 u8 8),Z2443,(R (R Z4856 u8 8) u72 72),(R Z801 u8 8)⟩,⟨(R u21 Z1103 21),(R u120 Z2900 120),Z6887,(R u21 Z1103 21)⟩⟩,⟨⟨(R u1 Z36 1),Z1503,Z3385,(R (R Z7236 u10 10) u74 74)⟩,⟨Z628,(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),Z3789,Z7552⟩,⟨Z905,(R Z2486 u108 108),(R Z5274 u36 36),Z905⟩,⟨Z1135,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z6936 u34 34) u98 98),Z1135⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1597 91),Z3517,(R (R Z7259 u10 10) u74 74)⟩,⟨Z681,(R u44 Z2226 44),Z3841,(R (R Z7693 u34 34) u98 98)⟩,⟨Z1002,(R Z2618 u59 59),Z6717,Z1002⟩,⟨Z1180,(R u121 Z3132 121),(R (R Z7000 u34 34) u98 98),Z1180⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R u37 (R u1 Z1677 1) 37),Z3599,Z7338⟩,⟨Z728,(R (R Z2379 u102 102) u109 109),(R (R (R Z4741 u8 8) u36 36) u72 72),(R (R Z7760 u34 34) u98 98)⟩,⟨Z1035,(R (R Z2776 u38 38) u56 56),(R (R Z6769 u34 34) u98 98),Z1035⟩,⟨(R Z1248 u72 72),Z3210,(R (R Z7132 u34 34) u98 98),(R Z1248 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u91 Z1429 91),Z3341,(R (R Z7209 u10 10) u74 74)⟩,⟨(R u91 Z554 91),(R u103 (R u101 Z1986 101) 103),Z3742,(R (R Z7451 u34 34) u98 98)⟩,⟨Z810,(R u44 Z2448 44),(R (R (R Z4865 u8 8) u36 36) u72 72),Z810⟩,⟨Z1107,(R u120 Z2904 120),Z6897,Z1107⟩⟩,⟨⟨(R u65 Z64 65),Z1535,Z3441,(R (R Z7242 u10 10) u74 74)⟩,⟨(R Z642 u5 5),(R u120 Z2054 120),Z3810,(R (R Z7647 u34 34) u98 98)⟩,⟨Z931,Z2548,Z5390,Z931⟩,⟨Z1141,(R u121 Z2976 121),Z6957,Z1141⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z1621,Z3539,(R (R Z7269 u10 10) u74 74)⟩,⟨Z691,(R u37 Z2278 37),Z3868,(R (R Z7736 u34 34) u98 98)⟩,⟨Z1009,Z2662,Z6729,Z1009⟩,⟨(R Z1197 u85 85),Z3166,(R (R Z7047 u10 10) u74 74),(R Z1197 u85 85)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z1787 u36 36) u39 39),Z3644,(R (R Z7357 u34 34) u98 98)⟩,⟨Z739,Z2394,(R (R Z4777 u8 8) u72 72),(R (R Z7764 u34 34) u98 98)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z2806,Z6820,(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z3259 u123 123),(R (R Z7136 u34 34) u98 98),(R (R Z1356 u74 74) u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1461 21),Z3359,(R (R Z7213 u10 10) u74 74)⟩,⟨Z582,(R u103 (R u101 Z1996 101) 103),Z3750,Z7509⟩,⟨Z826,(R u44 Z2453 44),(R (R Z4886 u8 8) u72 72),Z826⟩,⟨Z1111,(R u120 Z2909 120),(R (R Z6905 u10 10) u74 74),Z1111⟩⟩,⟨⟨(R u1 Z92 1),(R u27 Z1564 27),Z3449,(R (R (R (R Z7248 u10 10) u34 34) u74 74) u98 98)⟩,⟨(R (R Z668 u69 69) u109 109),(R (R (R Z2167 u74 74) u98 98) u108 108),Z3817,Z7654⟩,⟨(R u27 Z941 27),(R Z2565 u34 34),Z5535,(R u27 Z941 27)⟩,⟨(R u21 Z1150 21),(R (R Z3099 u108 108) u123 123),(R (R Z6982 u34 34) u98 98),(R u21 Z1150 21)⟩⟩,⟨⟨(R Z189 u72 72),Z1640,Z3551,(R (R Z7281 u10 10) u74 74)⟩,⟨Z706,(R u37 Z2287 37),Z3888,(R (R Z7740 u34 34) u98 98)⟩,⟨Z1025,(R u120 Z2690 120),(R (R Z6750 u10 10) u74 74),Z1025⟩,⟨Z1206,Z3175,(R (R Z7058 u34 34) u98 98),Z1206⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z1854,Z3651,(R (R Z7361 u34 34) u98 98)⟩,⟨Z755,Z2435,(R (R (R Z4789 u8 8) u36 36) u72 72),Z7803⟩,⟨Z1095,(R u120 Z2888 120),(R (R Z6842 u34 34) u98 98),Z1095⟩,⟨(R u91 Z1381 91),Z3264,(R (R Z7182 u10 10) u74 74),(R u91 Z1381 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1483,Z3378,(R (R Z7232 u10 10) u74 74)⟩,⟨(R (R Z613 u74 74) u108 108),(R u103 (R u101 Z2000 101) 103),Z3756,(R (R Z7525 u34 34) u98 98)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2476,(R Z5014 u36 36),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1115,(R u121 Z2931 121),(R (R Z6911 u10 10) u74 74),Z1115⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1585 91),Z3475,(R (R (R (R Z7253 u10 10) u34 34) u74 74) u98 98)⟩,⟨Z673,(R (R Z2219 u108 108) u123 123),Z3824,Z7680⟩,⟨(R u91 Z979 91),(R Z2593 u98 98),Z5817,(R u91 Z979 91)⟩,⟨(R u21 Z1160 21),(R u57 Z3106 57),(R (R Z6996 u34 34) u98 98),(R u21 Z1160 21)⟩⟩,⟨⟨(R Z193 u72 72),Z1653,Z3575,Z7309⟩,⟨Z713,Z2339,(R Z4583 u36 36),(R (R Z7756 u34 34) u98 98)⟩,⟨Z1029,(R u37 (R u21 Z2716 21) 37),(R (R Z6758 u10 10) u74 74),Z1029⟩,⟨Z1228,Z3200,(R (R Z7118 u34 34) u98 98),Z1228⟩⟩,⟨⟨(R u65 Z443 65),(R Z1867 u98 98),Z3666,Z7428⟩,⟨Z776,Z2439,(R (R Z4819 u8 8) u72 72),Z7836⟩,⟨(R u21 Z1099 21),(R u120 Z2894 120),(R (R Z6846 u34 34) u98 98),(R u21 Z1099 21)⟩,⟨(R u27 Z1398 27),Z3274,(R (R (R (R Z7192 u10 10) u34 34) u74 74) u98 98),(R u27 Z1398 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14107 ok14107)
