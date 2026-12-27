import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s25650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 57349) (lf 57349)) (node (lf 11745419399) (lf 125354795368476) (lf 11745419399) (lf 11745419399)) (node (lf 7822338331541218279556) (lf 1146892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 139104127590573)) (node (node (lf 7379454317793297612932) (lf 3195245) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403384938639) (lf 123159664394326) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513262256791076936) (lf 122055723565076) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2056419)) (node (node (lf 10671546515) (lf 1008889885857701912) (lf 10671546515) (lf 10671546515)) (node (lf 4362543145) (lf 9298167914032467279916) (lf 4362543145) (lf 4362543145)) (node (lf 16711950537) (lf 8707755023276515573828) (lf 16711950537) (lf 16711950537)) (lf 139104664527037)) (node (node (lf 52228882882575) (lf 1008913531800387648) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592287) (lf 81372987424776) (lf 4362592287) (lf 4362592287)) (lf 15772459235) (lf 9482770506747171700928))) (node (node (node (lf 872488965) (lf 3522881) (lf 872488965) (lf 872488965)) (node (lf 163831125229612) (lf 102265856147496) (lf 163831125229612) (lf 163831125229612)) (node (lf 44535120453701) (lf 7674638246268285353998) (lf 44535120453701) (lf 44535120453701)) (lf 110621361578709332299202606)) (node (node (lf 1216014783430647814) (lf 3539315) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 62126769446953) (lf 7084324427007554584600) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704933395) (lf 122056528871456) (lf 5704933395) (lf 5704933395)) (lf 16712114405)) (node (node (lf 10268893333) (lf 878296495940796446) (lf 10268893333) (lf 10268893333)) (node (lf 9150449853405299277976) (lf 7379535397975390371892) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1794259) (lf 130855037943876) (lf 1794259) (lf 1794259)) (lf 140204578824415)) (node (node (lf 8191210140627843072142) (lf 1026937276360065108) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 108860778528776) (lf 17114325151) (lf 17114325151)) (lf 134156258156770) (lf 3227913))) (node (node (node (lf 882786900221427845) (lf 3178833) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 3288702989) (lf 123156845821996) (lf 3288702989) (lf 3288702989)) (node (lf 936859236700815496) (lf 9445624756539425865742) (lf 936859236700815496) (lf 936859236700815496)) (lf 62129856946257)) (node (node (lf 29138736029715) (lf 3383707) (lf 29138736029715) (lf 29138736029715)) (node (lf 8855301943827497320616) (lf 9150593952646429409308) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14295916693) (lf 108863462883376) (lf 14295916693) (lf 14295916693)) (lf 16712114361)) (node (node (lf 14698143901) (lf 878304193461829676) (lf 14698143901) (lf 14698143901)) (node (lf 68723839311917) (lf 8412724209487914467392) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202833862875) (lf 9445804931310846591046) (lf 140202833862875) (lf 140202833862875)) (lf 70927023743041)) (node (node (lf 106113677910173) (lf 1035953271707844708) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691323553) (lf 78074720927756) (lf 106115691323553) (lf 106115691323553)) (lf 130857387475110) (lf 3522835))) (node (node (node (lf 13355901063) (lf 3162463) (lf 13355901063) (lf 13355901063)) (node (lf 129754989961356) (lf 139650057355316) (lf 129754989961356) (lf 129754989961356)) (node (lf 15906480269) (lf 103364025614356) (lf 15906480269) (lf 15906480269)) (lf 141303419347153)) (node (node (lf 117110136348821) (lf 14228676692) (lf 117110136348821) (lf 117110136348821)) (node (lf 466967) (lf 7084333445201925619756) (lf 466967) (lf 466967)) (node (lf 15101255893) (lf 8781713125362212110384) (lf 15101255893) (lf 15101255893)) (lf 16846250171)) (node (node (lf 10805813389) (lf 878307492533633076) (lf 10805813389) (lf 10805813389)) (node (lf 139101174472885) (lf 9298240000213807661152) (lf 139101174472885) (lf 139101174472885)) (node (lf 1585337444088922144) (lf 1949806) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 141304359002305)) (node (node (lf 6778429481) (lf 98966247473176) (lf 6778429481) (lf 6778429481)) (node (lf 9445602264933327044768) (lf 103363488743436) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 68727060930661) (lf 3195173)))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 3288670247) (lf 139648446742556) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 122055186694156) (lf 1630279) (lf 1630279)) (lf 9298240007368015970476)) (node (node (lf 147336437276676) (lf 3342701) (lf 147336437276676) (lf 147336437276676)) (node (lf 1071953480082833550) (lf 136354475212896) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 123709085556937) (lf 96767761055776) (lf 123709085556937) (lf 123709085556937)) (lf 2007157)) (node (node (lf 14429642887) (lf 1116999920173121560) (lf 14429642887) (lf 14429642887)) (node (lf 8120639529) (lf 9298239971626505338924) (lf 8120639529) (lf 8120639529)) (node (lf 1117015867253227720) (lf 8191291225207982391364) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 1153060609606910140)) (node (node (lf 10805829775) (lf 1144021520621748288) (lf 10805829775) (lf 10805829775)) (node (lf 4228243487) (lf 7231916385199915925512) (lf 4228243487) (lf 4228243487)) (lf 1876069) (lf 9482761497348356702400))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 123156577386536) (lf 1417261) (lf 1417261)) (node (lf 12101424440460528091144) (lf 7231970431693979353102) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 132507192058031)) (node (node (lf 10604372102) (lf 3424633) (lf 10604372102) (lf 10604372102)) (node (lf 11216124835161333678120) (lf 9297996766251510611992) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14430150867) (lf 140748226822176) (lf 14430150867) (lf 14430150867)) (lf 16980549845)) (node (node (lf 88520954912905) (lf 1080971123556745246) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819341499) (lf 9371783757939645825076) (lf 12819341499) (lf 12819341499)) (node (lf 69825498701915) (lf 114362497499206) (lf 69825498701915) (lf 69825498701915)) (lf 1153061709118423230)) (node (node (lf 53328528793629) (lf 1144030866671910996) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738221944865) (lf 8707800026287440527368) (lf 35738221944865) (lf 35738221944865)) (lf 134156258156740) (lf 3244301))) (node (node (node (lf 2617319431) (lf 3342673) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416781) (lf 138550008840236) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679555) (lf 122055320911886) (lf 1679555) (lf 1679555)) (lf 62129856716849)) (node (node (lf 46731190542357) (lf 3277185) (lf 46731190542357) (lf 46731190542357)) (node (lf 1080969475564863656) (lf 8855211861385427648542) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1098995421161226388) (lf 114361021104176) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8523849851)) (node (node (lf 14698373279) (lf 1008913530458210348) (lf 14698373279) (lf 14698373279)) (node (lf 68723570745373) (lf 9298194946625347829824) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699579551) (lf 130855843250256) (lf 140202699579551) (lf 140202699579551)) (lf 70926889590849)) (node (node (lf 123708011454621) (lf 1144039662764933220) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557171361) (lf 6493974566855176880140) (lf 106115557171361) (lf 106115557171361)) (lf 893035) (lf 3326229))) (node (node (node (lf 9740061028098481635332) (lf 3375457) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7449485359) (lf 123158187999296) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 107762072190996) (lf 7449747535) (lf 7449747535)) (lf 1153054011731837136)) (node (node (lf 7822230220957885309074) (lf 15436636262) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564857) (lf 7084360466799689891884) (lf 1564857) (lf 1564857)) (node (lf 15101255881) (lf 8707746011679214305340) (lf 15101255881) (lf 15101255881)) (lf 70926889492541)) (node (node (lf 12684861581) (lf 1026927929504596020) (lf 12684861581) (lf 12684861581)) (node (lf 103915996946589) (lf 9372026978707803340900) (lf 103915996946589) (lf 103915996946589)) (node (lf 141302345490641) (lf 129757271130206) (lf 141302345490641) (lf 141302345490641)) (lf 141304358904001)) (node (node (lf 1315106070263562244) (lf 125354526933016) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 680003) (lf 107761535320076) (lf 680003) (lf 680003)) (lf 13429734148749317144620) (lf 3424553)))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 1204359) (lf 1204359)) (node (lf 3825541129) (lf 105563719991326) (lf 3825541129) (lf 3825541129)) (node (lf 98531217821735768159698950) (lf 8781713105571002810380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129856929895)) (node (node (lf 94568470126724) (lf 3342703) (lf 94568470126724) (lf 94568470126724)) (node (lf 1450033) (lf 136355548954736) (lf 1450033) (lf 1450033)) (node (lf 1080987069898653896) (lf 107762877497376) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 8121131061)) (node (node (lf 18143619751945) (lf 878294296783290396) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416622745) (lf 9372080991117006307372) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867118911640) (lf 129755526299716) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70927023726687)) (node (node (lf 122606352326807) (lf 1026930679290298440) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575599) (lf 103363220307976) (lf 12953575599) (lf 12953575599)) (lf 64328745918533) (lf 3252619))) (node (node (node (lf 4630683653) (lf 3211591) (lf 4630683653) (lf 4630683653)) (node (lf 7315267629) (lf 138549740404776) (lf 7315267629) (lf 7315267629)) (node (lf 110514274869385) (lf 8191237152325639897102) (lf 110514274869385) (lf 110514274869385)) (lf 140203773452463)) (node (node (lf 1543675923) (lf 3539321) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 6420223628153316507676) (lf 132503030849709) (lf 132503030849709)) (node (lf 8043744303020015894674) (lf 8707709976285125509168) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16443416757)) (node (node (lf 12416393365) (lf 900827139132686376) (lf 12416393365) (lf 12416393365)) (node (lf 35738222026805) (lf 9372026952319524274228) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701855) (lf 129755660517446) (lf 69825498701855) (lf 69825498701855)) (lf 70927023841401)) (node (node (lf 35736342732825) (lf 1135024766928781398) (lf 35736342732825) (lf 35736342732825)) (node (lf 96716463925156082222497824) (lf 130851011411976) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1612349146651181094) (lf 3162383))) (node (node (node (lf 4764852231) (lf 3539285) (lf 4764852231) (lf 4764852231)) (node (lf 59927477723149) (lf 131953073193006) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925315) (lf 122055320911886) (lf 1925315) (lf 1925315)) (lf 70926083956785)) (node (node (lf 83418980840616371656237060) (lf 11274838056) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11363716799950966136852) (lf 8264925063722461151272) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1540278906820018198) (lf 122057602613296) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 8255135803)) (node (node (lf 119859250954386) (lf 1144021519279570988) (lf 119859250954386) (lf 119859250954386)) (node (lf 106115557187741) (lf 9298276011418640646208) (lf 106115557187741) (lf 106115557187741)) (node (lf 1144037465621446814) (lf 129756331606096) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70926621089889)) (node (node (lf 8265006124671624773784) (lf 1135039060579942512) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115288670369) (lf 6936768482219049484300) (lf 106115288670369) (lf 106115288670369)) (lf 1007723) (lf 3490073))) (node (node (node (lf 9740205152083657170948) (lf 3457381) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 7449468967) (lf 139650862661696) (lf 7449468967) (lf 7449468967)) (node (lf 5302181903) (lf 8781541973183208931348) (lf 5302181903) (lf 5302181903)) (lf 1153054011597390000)) (node (node (lf 1677910035) (lf 17047249022) (lf 1677910035) (lf 1677910035)) (node (lf 1564823) (lf 9297996777246626889772) (lf 1564823) (lf 1564823)) (node (lf 14430052505) (lf 129754989428796) (lf 14430052505) (lf 14430052505)) (lf 14020102025499227553852)) (node (node (lf 103914386137229) (lf 1144021519816441908) (lf 103914386137229) (lf 103914386137229)) (node (lf 7084401006900703232156) (lf 9372081032898448162936) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101206689) (lf 140753327095916) (lf 15101206689) (lf 15101206689)) (lf 141304224751809)) (node (node (lf 6912548903) (lf 139648178307096) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 108861046964236) (lf 1728707) (lf 1728707)) (lf 132507057873069) (lf 3244331)))) (node (node (node (node (lf 1597587) (lf 3326269) (lf 1597587) (lf 1597587)) (node (lf 101166882300070) (lf 139648580960286) (lf 101166882300070) (lf 101166882300070)) (node (lf 1035937878814244998) (lf 7231844330904412749838) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 69826438291503)) (node (node (lf 918828892453707908) (lf 3359091) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 62125695688745) (lf 139654620758136) (lf 62125695688745) (lf 62125695688745)) (node (lf 131956429430984) (lf 108862389141536) (lf 131956429430984) (lf 131956429430984)) (lf 7852564565)) (node (node (lf 10330428896601853558792) (lf 963877533110681628) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711688377) (lf 9298023799943902789678) (lf 16711688377) (lf 16711688377)) (node (lf 1558312547588464722) (lf 8707863109667572662340) (lf 1558312547588464722) (lf 1558312547588464722)) (lf 141304358985967)) (node (node (lf 10671546511) (lf 1135017070347386952) (lf 10671546511) (lf 10671546511)) (node (lf 12819325087) (lf 107761266884616) (lf 12819325087) (lf 12819325087)) (lf 13134604257418382426180) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3457353) (lf 13221568645) (lf 13221568645)) (node (lf 4094009357) (lf 105564659515436) (lf 4094009357) (lf 4094009357)) (node (lf 14027399365) (lf 7674737325460087685134) (lf 14027399365) (lf 14027399365)) (lf 1144046262788341934)) (node (node (lf 14161191059) (lf 3391869) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766697) (lf 7084333436405832597532) (lf 106114751766697) (lf 106114751766697)) (node (lf 1531287650685304900) (lf 8191237171017337569328) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 1693423836756607032)) (node (node (lf 12416393353) (lf 1080971124227833896) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860085) (lf 9371810782835944980538) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664186958) (lf 8781650087062056714310) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023808625)) (node (node (lf 10625612834976808796184) (lf 1080987068958376032) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 96718788228421268019740704) (lf 130851011411976) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 131407143297191) (lf 3293455))) (node (node (node (lf 13355786375) (lf 3473751) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884109) (lf 123157382692916) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906513101) (lf 8781713106670514438158) (lf 15906513101) (lf 15906513101)) (lf 132507192107185)) (node (node (lf 99516339658901) (lf 13087703092) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098981675520925844) (lf 8855301938875533361192) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14967038151) (lf 122057602613296) (lf 14967038151) (lf 14967038151)) (lf 16980598971)) (node (node (lf 33537319477269) (lf 1026927929101942830) (lf 33537319477269) (lf 33537319477269)) (node (lf 139100906021037) (lf 9372026969911710318676) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332689952801) (lf 129757271130206) (lf 53332689952801) (lf 53332689952801)) (lf 116061638510497148122693696)) (node (node (lf 15235080355) (lf 1144052856904466556) (lf 15235080355) (lf 15235080355)) (node (lf 7121298999747529801888) (lf 8191147079233580695564) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16040943843) (lf 3211553))) (node (node (node (lf 110512261243017) (lf 3457383) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221927) (lf 138551887888456) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 1212436) (lf 1712209) (lf 1712209)) (lf 1666398940121808978)) (node (node (lf 5838725143) (lf 878300893584719896) (lf 5838725143) (lf 5838725143)) (node (lf 4362543157) (lf 9150449846254446313516) (lf 4362543157) (lf 4362543157)) (node (lf 15101239449) (lf 140750105870396) (lf 15101239449) (lf 15101239449)) (lf 139105067180221)) (node (node (lf 52229017165847) (lf 1144021520219095098) (lf 52229017165847) (lf 52229017165847)) (node (lf 9298010295745849426076) (lf 76974940848136) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 6913040483) (lf 141303956250849)) (node (node (lf 11342766215) (lf 102265050841116) (lf 11342766215) (lf 11342766215)) (node (lf 11953868501719538221060) (lf 8191291194421656813580) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 139104396091621) (lf 3211569))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 131951865233436) (lf 15503581351) (lf 15503581351)) (node (lf 8412634141899923931268) (lf 129751768203276) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9298240007368016167116)) (node (node (lf 900812294652502150) (lf 3244397) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131404458745999) (lf 139652339056726) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513271052884099144) (lf 129752305074196) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 2056403)) (node (node (lf 14429642899) (lf 1008913529116033048) (lf 14429642899) (lf 14429642899)) (node (lf 4362543129) (lf 9371954890327439704108) (lf 4362543129) (lf 4362543129)) (node (lf 15101141145) (lf 8781541999571487998020) (lf 15101141145) (lf 15101141145)) (lf 1153060609606975724)) (node (node (lf 52231030431759) (lf 1026927930309902400) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523358271) (lf 81372987424776) (lf 8523358271) (lf 8523358271)) (lf 15772475619) (lf 9482770506747171569856))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 163834346455084) (lf 105564391079976) (lf 163834346455084) (lf 163834346455084)) (node (lf 40136939708425) (lf 96766553096206) (lf 40136939708425) (lf 40136939708425)) (lf 132507192090855)) (node (node (lf 1216014783430770703) (lf 3252619) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11215908654132681343016) (lf 8855211858086892765208) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6107619411) (lf 1310752) (lf 6107619411) (lf 6107619411)) (lf 16712114389)) (node (node (lf 88520954929289) (lf 954870333990141982) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 7896044232040197341236) (lf 1531963) (lf 1531963)) (node (lf 2056411) (lf 140750642741316) (lf 2056411) (lf 2056411)) (lf 140203773386943)) (node (node (lf 1318945) (lf 1035944475614822484) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 108860778528776) (lf 1581121) (lf 1581121)) (lf 129757741859012) (lf 3326217))) (node (node (node (lf 1105927) (lf 3211601) (lf 1105927) (lf 1105927)) (node (lf 7315267629) (lf 125355869110316) (lf 7315267629) (lf 7315267629)) (node (lf 876623) (lf 114358739402766) (lf 876623) (lf 876623)) (lf 62129856946225)) (node (node (lf 46730922074131) (lf 3408255) (lf 46730922074131) (lf 46730922074131)) (node (lf 1080961229026328744) (lf 9371954881531346681884) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16443416773) (lf 8191246178216592326704) (lf 16443416773) (lf 16443416773)) (lf 17249018041)) (node (node (lf 12550643859) (lf 900827139401121836) (lf 12550643859) (lf 12550643859)) (node (lf 68723839311901) (lf 8855446067257749012544) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862871) (lf 122059750096976) (lf 140202833862871) (lf 140202833862871)) (lf 70927023611969)) (node (node (lf 106113677910169) (lf 1080989267981631588) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744817) (lf 9445372553860781031436) (lf 141300197744817) (lf 141300197744817)) (lf 1071983720075411622) (lf 3195157))) (node (node (node (lf 13356032135) (lf 3277151) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877965025420) (lf 105565599039546) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1062963875027648652) (lf 7305793440084505690132) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 141303419347121)) (node (node (lf 117110136283269) (lf 14362894422) (lf 117110136283269) (lf 117110136283269)) (node (lf 516135) (lf 7379481350381815316524) (lf 516135) (lf 516135)) (node (lf 14430150857) (lf 7305793462074738245692) (lf 14430150857) (lf 14430150857)) (lf 16846119099)) (node (node (lf 12684894365) (lf 900827139937992756) (lf 12684894365) (lf 12684894365)) (node (lf 106115557073053) (lf 9372026976508780085344) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101321425) (lf 2097280) (lf 15101321425) (lf 15101321425)) (lf 141304358969585)) (node (node (lf 6778429485) (lf 105563317338136) (lf 6778429485) (lf 6778429485)) (node (lf 9445602263833815416992) (lf 103363488743436) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 62129722662957) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 1204357) (lf 1204357)) (node (lf 2751782921) (lf 92369580261406) (lf 2751782921) (lf 2751782921)) (node (lf 56630687899719) (lf 129751768203276) (lf 56630687899719) (lf 56630687899719)) (lf 9298226494919463764140)) (node (node (lf 147337511018500) (lf 3211631) (lf 147337511018500) (lf 147337511018500)) (node (lf 1071961176731410574) (lf 138553498501216) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 132505178579145) (lf 8707655924293503942688) (lf 132505178579145) (lf 132505178579145)) (lf 8389599349)) (node (node (lf 7895918115861830975622) (lf 1135014318682636312) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639513) (lf 9372026947921477763116) (lf 8120639513) (lf 8120639513)) (node (lf 1008923978503880856) (lf 114362363281476) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 1139548161054703804)) (node (node (lf 12819112095) (lf 954873085252239432) (lf 12819112095) (lf 12819112095)) (node (lf 8523341871) (lf 96766150443016) (lf 8523341871) (lf 8523341871)) (lf 59930162520133) (lf 3162371))) (node (node (node (lf 106501) (lf 3293509) (lf 106501) (lf 106501)) (node (lf 401453) (lf 125355600674856) (lf 401453) (lf 401453)) (node (lf 1477224663142154248) (lf 103363622961166) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 140203907735727)) (node (node (lf 11678113926) (lf 3449251) (lf 11678113926) (lf 11678113926)) (node (lf 11216124835161333661736) (lf 9150593950447406153752) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14698586323) (lf 122056528871456) (lf 14698586323) (lf 14698586323)) (lf 16980549813)) (node (node (lf 101715631349909) (lf 1144021518340046878) (lf 101715631349909) (lf 101715631349909)) (node (lf 16845873339) (lf 7379562419573154644020) (lf 16845873339) (lf 16845873339)) (node (lf 53332690034719) (lf 8781587036667273412678) (lf 53332690034719) (lf 53332690034719)) (lf 1153061708313116862)) (node (node (lf 35736342749209) (lf 1008923977362178134) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862567473) (lf 122054918258696) (lf 70922862567473) (lf 70922862567473)) (lf 1892455) (lf 3260685))) (node (node (node (lf 4764803079) (lf 3375445) (lf 4764803079) (lf 4764803079)) (node (lf 4094009357) (lf 139649520484396) (lf 4094009357) (lf 4094009357)) (node (lf 1794253) (lf 1163278) (lf 1794253) (lf 1794253)) (lf 70926084186193)) (node (node (lf 46732801155093) (lf 13087473688) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 6420241649148895789096) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 8191291214212866113584) (lf 1761367) (lf 1761367)) (lf 8389615707)) (node (node (lf 102265185861778) (lf 1026927928967725100) (lf 102265185861778) (lf 102265185861778)) (node (lf 95509714830349899516968988) (lf 9150666030031676768320) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1144037465621479638) (lf 122059750096976) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 70926889525345)) (node (node (lf 123708011454617) (lf 1080990367493259366) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557105825) (lf 6936696424625011425292) (lf 106115557105825) (lf 106115557105825)) (lf 8255299691) (lf 3375385))) (node (node (node (lf 9740205143286557491204) (lf 3490145) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 34637904994319) (lf 131954281152576) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465167) (lf 8707745989688981749780) (lf 5436465167) (lf 5436465167)) (lf 1153054011731837104)) (node (node (lf 7822230218758660702340) (lf 16107724912) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515687) (lf 9297969755648862617644) (lf 1515687) (lf 1515687)) (node (lf 16711950551) (lf 108864268189756) (lf 16711950551) (lf 16711950551)) (lf 14020102025499227619436)) (node (node (lf 88521223348365) (lf 1080971125033140276) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100905971885) (lf 9298276037806919712880) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025113761) (lf 130856782774366) (lf 123710025113761) (lf 123710025113761)) (lf 141304358772929)) (node (node (lf 1315106070263595012) (lf 131951596797976) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 811075) (lf 8191237151226128269324) (lf 811075) (lf 811075)) (lf 13429788193594314407980) (lf 3457321)))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 1335431) (lf 1335431)) (node (lf 10920724719606218145800) (lf 117658348077086) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 127008023060679) (lf 7305577264003856629774) (lf 127008023060679) (lf 127008023060679)) (lf 69826572574823)) (node (node (lf 112160656171140) (lf 3441009) (lf 112160656171140) (lf 112160656171140)) (node (lf 26941189365801) (lf 138554572243056) (lf 26941189365801) (lf 26941189365801)) (node (lf 123159329734856) (lf 107762877497376) (lf 123159329734856) (lf 123159329734856)) (lf 8389566565)) (node (node (lf 31338296188937) (lf 878296495806578716) (lf 31338296188937) (lf 31338296188937)) (node (lf 16711622837) (lf 7084360467899201519662) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 130855037943876) (lf 1794139) (lf 1794139)) (lf 14093889002893577404478)) (node (node (lf 105014166282383) (lf 1035937878545055816) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575583) (lf 103363220307976) (lf 12953575583) (lf 12953575583)) (lf 7852630117) (lf 3318163))) (node (node (node (lf 565253) (lf 3227975) (lf 565253) (lf 565253)) (node (lf 499757) (lf 139649252048936) (lf 499757) (lf 499757)) (node (lf 14027399367) (lf 107761669537806) (lf 14027399367) (lf 14027399367)) (lf 1144046262788374758)) (node (node (lf 5570207763) (lf 3187075) (lf 5570207763) (lf 5570207763)) (node (lf 106114751783081) (lf 7084306414808068325404) (lf 106114751783081) (lf 106114751783081)) (node (lf 1744981) (lf 7305793455477668479024) (lf 1744981) (lf 1744981)) (lf 9298276040562678857908)) (node (node (lf 101715631349897) (lf 954870334661230632) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738222026797) (lf 7896071256936496496698) (lf 35738222026797) (lf 35738222026797)) (node (lf 52232909938719) (lf 130855172161606) (lf 52232909938719) (lf 52232909938719)) (lf 70927023841393)) (node (node (lf 53328528777241) (lf 1144031966183538774) (lf 53328528777241) (lf 53328528777241)) (node (lf 96718788228421268288241712) (lf 140746616209416) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1612345298024710182) (lf 3211535))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511117) (lf 102266661453876) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925339) (lf 129751902421006) (lf 1925339) (lf 1925339)) (lf 13577380161132323242032)) (node (node (lf 86321931657363) (lf 13087604776) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447573) (lf 8855220874082240544808) (lf 103916265447573) (lf 103916265447573)) (node (lf 1540282755446259734) (lf 1441840) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 17114833147)) (node (node (lf 119859250970770) (lf 878300895061114926) (lf 119859250970770) (lf 119859250970770)) (node (lf 139101174472891) (lf 9372062987713613070400) (lf 139101174472891) (lf 139101174472891)) (node (lf 1144036915530088606) (lf 130855843250256) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70926621089857)) (node (node (lf 1008911880453079196) (lf 1144046259834699888) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197695665) (lf 7305703363693911605260) (lf 141300197695665) (lf 141300197695665)) (lf 16040960235) (lf 3522841))) (node (node (node (lf 92919001325701) (lf 3359079) (lf 92919001325701) (lf 92919001325701)) (node (lf 7449600047) (lf 125357748158536) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 114359142055956) (lf 7449862223) (lf 7449862223)) (lf 1007733)) (node (node (lf 2080579607) (lf 878287699444989976) (lf 2080579607) (lf 2080579607)) (node (lf 1368215) (lf 7379562415175108132908) (lf 1368215) (lf 1368215)) (node (lf 16711868569) (lf 130854501072956) (lf 16711868569) (lf 16711868569)) (lf 14020102025498824900668)) (node (node (lf 846764701413179532) (lf 878307492936286266) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9298023808194401697964) (lf 5460866824533992112136) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 17248821409) (lf 140753461313646) (lf 17248821409) (lf 17248821409)) (lf 141304224686305)) (node (node (lf 6912598055) (lf 92369446043676) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 108861046964236) (lf 1859779) (lf 1859779)) (lf 139104127639781) (lf 3309867)))) (node (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 96768366002312) (lf 94569274638376) (lf 96768366002312) (lf 96768366002312)) (node (lf 8486466154191170060422) (lf 87970459942926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 110621361578709332567834702)) (node (node (lf 1171471) (lf 3391859) (lf 1171471) (lf 1171471)) (node (lf 62126769446959) (lf 139654889193596) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 108862389141536) (lf 1728595) (lf 1728595)) (lf 7852564533)) (node (node (lf 10330428900450345598984) (lf 1026927927893983260) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416524441) (lf 8855446057362144362542) (lf 12416524441) (lf 12416524441)) (node (lf 14967070931) (lf 8781650085962545086532) (lf 14967070931) (lf 14967070931)) (lf 141304358985951)) (node (node (lf 12819095695) (lf 1144024269602144328) (lf 12819095695) (lf 12819095695)) (node (lf 17114325179) (lf 8191237149027105013768) (lf 17114325179) (lf 17114325179)) (lf 130307497681093) (lf 3383707))) (node (node (node (lf 10000375941) (lf 3162443) (lf 10000375941) (lf 10000375941)) (node (lf 7315365933) (lf 109962706092076) (lf 7315365933) (lf 7315365933)) (node (lf 114912455598217) (lf 108861181181966) (lf 114912455598217) (lf 114912455598217)) (lf 1144045712696983726)) (node (node (lf 1728659) (lf 3416479) (lf 1728659) (lf 1728659)) (node (lf 132503030833321) (lf 8855220867485170778140) (lf 132503030833321) (lf 132503030833321)) (node (lf 1531287650685304852) (lf 107763951239216) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 206716307144760)) (node (node (lf 6789122479188201341064) (lf 1135014319756378152) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738221977645) (lf 9298059835337991585850) (lf 35738221977645) (lf 35738221977645)) (node (lf 105784551419033653416149022) (lf 129755660517446) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023808609)) (node (node (lf 10625756950164884652056) (lf 1117015865977405536) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 96718788228420168508112928) (lf 140746616209416) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 130857387704518) (lf 3326223))) (node (node (node (lf 10134610055) (lf 3490135) (lf 10134610055) (lf 10134610055)) (node (lf 129754989985965) (lf 125356405981236) (lf 129754989985965) (lf 129754989985965)) (node (lf 14027432077) (lf 87970862596116) (lf 14027432077) (lf 14027432077)) (lf 141303419363537)) (node (node (lf 117108525703317) (lf 13087752250) (lf 117108525703317) (lf 117108525703317)) (node (lf 134152768102548) (lf 9298023796645367906344) (lf 134152768102548) (lf 134152768102548)) (node (lf 14967038103) (lf 129754184122416) (lf 14967038103) (lf 14967038103)) (lf 17114816747)) (node (node (lf 33537319477261) (lf 1035935128356700206) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100906021021) (lf 9372026971011221946454) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329633) (lf 130856782774366) (lf 70925010329633) (lf 70925010329633)) (lf 141304359002361)) (node (node (lf 15167963299) (lf 85772107743256) (lf 15167963299) (lf 15167963299)) (node (lf 9445602264933595545776) (lf 96766418878476) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16846282987) (lf 3277089))) (node (node (node (lf 756688309476966532) (lf 3506535) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 105015240155279) (lf 139651399532616) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412361) (lf 129752305074196) (lf 53331750412361) (lf 53331750412361)) (lf 2056437)) (node (node (lf 10671562903) (lf 878307490654584856) (lf 10671562903) (lf 10671562903)) (node (lf 3825639465) (lf 9298023798844391161900) (lf 3825639465) (lf 3825639465)) (node (lf 16711852233) (lf 108864805060676) (lf 16711852233) (lf 16711852233)) (lf 141304224719085)) (node (node (lf 34636831121423) (lf 900827140743299136) (lf 34636831121423) (lf 34636831121423)) (node (lf 9298023808193998979228) (lf 76974940848136) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 7181492323) (lf 141303956250817)) (node (node (lf 15503532199) (lf 105563585773596) (lf 15503532199) (lf 15503532199)) (node (lf 11953940559313576148996) (lf 114358605185036) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 132507057823917) (lf 3244337))))) (node (node (node (node (node (lf 548871) (lf 3506485) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 136349911810076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670170696942895236) (lf 130851279847436) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9298240007368016167084)) (node (node (lf 900812294652502148) (lf 3260781) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 855780697969049742) (lf 125359358771296) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1513271053890756686) (lf 140747421515796) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1859795)) (node (node (lf 10671546503) (lf 1026927927625547800) (lf 10671546503) (lf 10671546503)) (node (lf 8120705081) (lf 9371972904725949218860) (lf 8120705081) (lf 8120705081)) (node (lf 16711950489) (lf 9445624786226239815748) (lf 16711950489) (lf 16711950489)) (lf 9445872513900345131196)) (node (node (lf 10551960982613844549654) (lf 1116999922857476160) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 4228341791) (lf 87970057289736) (lf 4228341791) (lf 4228341791)) (lf 15504007331) (lf 9482770506746634698944))) (node (node (node (lf 73733) (lf 3178821) (lf 73733) (lf 73733)) (node (lf 163834346553388) (lf 109962437656616) (lf 163834346553388) (lf 163834346553388)) (node (lf 44535120453641) (lf 8191147080333092323342) (lf 44535120453641) (lf 44535120453641)) (lf 140203907735787)) (node (node (lf 96217938911367) (lf 3375481) (lf 96217938911367) (lf 96217938911367)) (node (lf 11216124826914795126824) (lf 6862999526919656341528) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5839151123) (lf 129753110380576) (lf 5839151123) (lf 5839151123)) (lf 16712114357)) (node (node (lf 10805780631) (lf 1008913529518686238) (lf 10805780631) (lf 10805780631)) (node (lf 8254890043) (lf 8264979113515059462196) (lf 8254890043) (lf 8254890043)) (node (lf 1826911) (lf 114362497499206) (lf 1826911) (lf 1826911)) (lf 1153061709118554334)) (node (node (lf 18144022470681) (lf 1080980471888609364) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738356260913) (lf 114358336749576) (lf 35738356260913) (lf 35738356260913)) (lf 134155788370116) (lf 3178765))) (node (node (node (lf 1006706695) (lf 3244369) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350157) (lf 131952938975276) (lf 33538393350157) (lf 33538393350157)) (node (lf 876635) (lf 8191291195521168441358) (lf 876635) (lf 876635)) (lf 70926084202577)) (node (node (lf 46732801122323) (lf 3441023) (lf 46732801122323) (lf 46732801122323)) (node (lf 1080969475564880044) (lf 8855464061865049227292) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295802005) (lf 108863462883376) (lf 14295802005) (lf 14295802005)) (lf 140754200461496)) (node (node (lf 14698373277) (lf 954870334929666092) (lf 14698373277) (lf 14698373277)) (node (lf 68723570810925) (lf 9150593972437638709312) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862815) (lf 1704016) (lf 140202833862815) (lf 140202833862815)) (lf 70926889590897)) (node (node (lf 123708011454623) (lf 1117018065000661092) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744801) (lf 81373255860236) (lf 141300197744801) (lf 141300197744801)) (lf 1925227) (lf 3227925))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 138550948364346) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 107762072190996) (lf 5436465223) (lf 5436465223)) (lf 132507057660081)) (node (node (lf 6641530511650192507012) (lf 15033983072) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516119) (lf 8855220876281263800364) (lf 516119) (lf 516119)) (node (lf 16711868629) (lf 107764756545596) (lf 16711868629) (lf 16711868629)) (lf 9372081034554964132026)) (node (node (lf 10537312397) (lf 954870335466537012) (lf 10537312397) (lf 10537312397)) (node (lf 139101174472877) (lf 9298276029010826690656) (lf 139101174472877) (lf 139101174472877)) (node (lf 17248821471) (lf 130857722298476) (lf 17248821471) (lf 17248821471)) (lf 141304358969537)) (node (node (lf 1315079681447624708) (lf 109961363914776) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 565315) (lf 8707709956493916209164) (lf 565315) (lf 565315)) (lf 68727060930605) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 1335429) (lf 1335429)) (node (lf 3825606697) (lf 94568603549726) (lf 3825606697) (lf 3825606697)) (node (lf 98530627489893313900199942) (lf 130851279847436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9298240007367613317292)) (node (node (lf 147337511141389) (lf 3285391) (lf 147337511141389) (lf 147337511141389)) (node (lf 8781505959783715618958) (lf 139653010145376) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132506252353741) (lf 103364830920736) (lf 132506252353741) (lf 132506252353741)) (lf 8121131109)) (node (node (lf 1253401) (lf 1144021517937393688) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 9298276000423524368428) (lf 12953526453) (lf 12953526453)) (node (lf 1117010369560772760) (lf 122058944790596) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 1153060609204256956)) (node (node (lf 14966595743) (lf 963880284506996808) (lf 14966595743) (lf 14966595743)) (node (lf 8523341855) (lf 8191147077034557440008) (lf 8523341855) (lf 8523341855)) (lf 7315693667) (lf 3195139))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 4094042157) (lf 131952670539816) (lf 4094042157) (lf 4094042157)) (node (lf 114912455614661) (lf 103363622961166) (lf 114912455614661) (lf 114912455614661)) (lf 131407411994799)) (node (node (lf 11678236815) (lf 3473785) (lf 11678236815) (lf 11678236815)) (node (lf 97318524526761) (lf 9372026936926361485336) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698602707) (lf 129753110380576) (lf 14698602707) (lf 14698602707)) (lf 16443547861)) (node (node (lf 10805780629) (lf 878296496611885096) (lf 10805780629) (lf 10805780629)) (node (lf 137451705696443) (lf 8486367063997741006900) (lf 137451705696443) (lf 137451705696443)) (node (lf 69825498701911) (lf 122059079008326) (lf 69825498701911) (lf 69825498701911)) (lf 1148555359906676926)) (node (node (lf 53328528793625) (lf 1026938375871692886) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862567457) (lf 1114120) (lf 70922862567457) (lf 70922862567457)) (lf 61029808365639) (lf 3293453))) (node (node (node (lf 1543626759) (lf 3391829) (lf 1543626759) (lf 1543626759)) (node (lf 7315365933) (lf 105564793733166) (lf 7315365933) (lf 7315365933)) (node (lf 1925325) (lf 129751902421006) (lf 1925325) (lf 1925325)) (lf 70926084186161)) (node (node (lf 46732801187861) (lf 13087506460) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639445) (lf 7084324435803647606824) (lf 3825639445) (lf 3825639445)) (node (lf 52232641372183) (lf 114361021104176) (lf 52232641372183) (lf 52232641372183)) (lf 8389615675)) (node (node (lf 119857371906194) (lf 1035935128222482476) (lf 119857371906194) (lf 119857371906194)) (node (lf 106115557187765) (lf 9298239982621621616704) (lf 106115557187765) (lf 106115557187765)) (node (lf 1008928926708973726) (lf 8707863116264642429008) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70926889525313)) (node (node (lf 864779649745649816) (lf 1135033563021803622) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197728433) (lf 87970325725196) (lf 141300197728433) (lf 141300197728433)) (lf 909419) (lf 3408153))) (node (node (node (lf 9740205152082650513412) (lf 3514795) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026184060943) (lf 136352327729216) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989319) (lf 108861583835156) (lf 6375989319) (lf 6375989319)) (lf 1085498367919390896)) (node (node (lf 7822230220957683957892) (lf 16644595832) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515671) (lf 9371756731943835041836) (lf 1515671) (lf 1515671)) (node (lf 15101255833) (lf 114361826410556) (lf 15101255833) (lf 15101255833)) (lf 114852675792889672658419772)) (node (node (lf 103914654638229) (lf 1116999922052169780) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100905971869) (lf 9372063014101892137072) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345490593) (lf 8781713150650979549278) (lf 141302345490593) (lf 141302345490593)) (lf 141304224751857)) (node (node (lf 10773348927599370633220) (lf 136349643374616) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 1614019) (lf 107761535320076) (lf 1614019) (lf 1614019)) (lf 13429788191944845590572) (lf 3162411)))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 97318121824393) (lf 123155906297886) (lf 97318121824393) (lf 97318121824393)) (node (lf 1035945575462789314) (lf 81373390077966) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 62129856897071)) (node (node (lf 112161729912964) (lf 3457393) (lf 112161729912964) (lf 112161729912964)) (node (lf 35737416622125) (lf 139654083887216) (lf 35737416622125) (lf 35737416622125)) (node (lf 131955422757064) (lf 8707745996286051516448) (lf 131955422757064) (lf 131955422757064)) (lf 8389566549)) (node (node (lf 10330320810210796666888) (lf 878297595318222876) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12953526441) (lf 7084387489496965791790) (lf 12953526441) (lf 12953526441)) (node (lf 6376087635) (lf 140750642741316) (lf 6376087635) (lf 6376087635)) (lf 14093889002893577273406)) (node (node (lf 122606352326799) (lf 1080973874818842696) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114341567) (lf 7305793433487435923464) (lf 17114341567) (lf 17114341567)) (lf 7315693637) (lf 3326211))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (node (lf 368653) (lf 98967589650476) (lf 368653) (lf 368653)) (node (lf 114912455614601) (lf 8781532962685419290638) (lf 114912455614601) (lf 114912455614601)) (lf 1080995317913796782)) (node (node (lf 1234031379352813587) (lf 3219847) (lf 1234031379352813587) (lf 1234031379352813587)) (node (lf 132503030849705) (lf 8264898035527627112476) (lf 132503030849705) (lf 132503030849705)) (node (lf 46734814781461) (lf 7674728336952530599984) (lf 46734814781461) (lf 46734814781461)) (lf 2039929)) (node (node (lf 10805780617) (lf 1008913530189774888) (lf 10805780617) (lf 10805780617)) (node (lf 68723839311931) (lf 8265006138411358617658) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364451359) (lf 140750776959046) (lf 69825364451359) (lf 69825364451359)) (lf 70927023841377)) (node (node (lf 53330676293661) (lf 1026943873429831776) (lf 53330676293661) (lf 53330676293661)) (node (lf 96718788228421268288241696) (lf 122054918258696) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 131407143526599) (lf 3244303))) (node (node (node (lf 10134560903) (lf 3408215) (lf 10134560903) (lf 10134560903)) (node (lf 130304812916909) (lf 105565196386356) (lf 130304812916909) (lf 130304812916909)) (node (lf 128657491853506) (lf 130851414065166) (lf 128657491853506) (lf 128657491853506)) (lf 141303419363565)) (node (node (lf 99516071190675) (lf 13087637548) (lf 99516071190675) (lf 99516071190675)) (node (lf 103366442524820) (lf 7084360464600666636328) (lf 103366442524820) (lf 103366442524820)) (node (lf 14967038163) (lf 129754184122416) (lf 14967038163) (lf 14967038163)) (lf 16980599019)) (node (node (lf 1286173) (lf 954870335063883822) (lf 1286173) (lf 1286173)) (node (lf 103916399665325) (lf 9372081002112122585152) (lf 103916399665325) (lf 103916399665325)) (node (lf 1843297) (lf 140751448047696) (lf 1843297) (lf 1843297)) (lf 70926620958785)) (node (node (lf 1008911880453079192) (lf 1135043458626453624) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197695649) (lf 7674638245168773726220) (lf 141300197695649) (lf 141300197695649)) (lf 15906726115) (lf 3440927))) (node (node (node (lf 110511187370117) (lf 3408231) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449468943) (lf 131954818023496) (lf 7449468943) (lf 7449468943)) (node (lf 6375989263) (lf 114359142055956) (lf 6375989263) (lf 6375989263)) (lf 1007715)) (node (node (lf 5838675991) (lf 878296495538143256) (lf 5838675991) (lf 5838675991)) (node (lf 104465954029718) (lf 8265006130714777223212) (lf 104465954029718) (lf 104465954029718)) (node (lf 15101239497) (lf 122058407919676) (lf 15101239497) (lf 15101239497)) (lf 141304224768237)) (node (node (lf 1302559) (lf 900827140340645946) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401697948) (lf 7231754255613330292744) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 141302345375905) (lf 141304224686273)) (node (node (lf 11342766243) (lf 94568469331996) (lf 11342766243) (lf 11342766243)) (node (lf 1613893) (lf 9445624755439914237964) (lf 1613893) (lf 1613893)) (lf 130307900350637) (lf 3326251)))) (node (node (node (node (lf 873787397950718084) (lf 3375425) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101166412513416) (lf 95668786282536) (lf 101166412513416) (lf 101166412513416)) (node (lf 1035945575395639430) (lf 87970459942926) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 110620845065368920025317422)) (node (node (lf 1215997190170861574) (lf 3473779) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 35737416605737) (lf 6198808653873847435288) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 114359947362336) (lf 5839167571) (lf 5839167571)) (lf 7852433461)) (node (node (lf 10330428900450345582600) (lf 1116999920441557020) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16711622825) (lf 9372026949020989390894) (lf 16711622825) (lf 16711622825)) (node (lf 16846151899) (lf 9445732872617296904260) (lf 16846151899) (lf 16846151899)) (lf 141304358887647)) (node (node (lf 14966579343) (lf 963886881576763476) (lf 14966579343) (lf 14966579343)) (node (lf 12819226783) (lf 107761266884616) (lf 12819226783) (lf 12819226783)) (lf 134706081079493) (lf 3178761))) (node (node (node (lf 13221601413) (lf 3195211) (lf 13221601413) (lf 13221601413)) (node (lf 7315234829) (lf 116559775957036) (lf 7315234829) (lf 7315234829)) (node (lf 13490495625) (lf 108861181181966) (lf 13490495625) (lf 13490495625)) (lf 1974385)) (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 8855247889082935050268) (lf 132504104607917) (lf 132504104607917)) (node (lf 1531287650685190164) (lf 8707746005082144538672) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 206716776947768)) (node (node (lf 10671595667) (lf 878297596391964716) (lf 10671595667) (lf 10671595667)) (node (lf 35738221977629) (lf 9298122885732774887482) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664121374) (lf 130855172161606) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023808577)) (node (node (lf 10625756967207516225564) (lf 1135030264486920288) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691421873) (lf 7305550241306580729868) (lf 106115691421873) (lf 106115691421873)) (lf 130857387704486) (lf 3358995))) (node (node (node (lf 11208351879) (lf 3539287) (lf 11208351879) (lf 11208351879)) (node (lf 129754184654988) (lf 131953475846196) (lf 129754184654988) (lf 129754184654988)) (node (lf 15906480325) (lf 96766955749396) (lf 15906480325) (lf 15906480325)) (lf 141303419363505)) (node (node (lf 99516071190661) (lf 13087801408) (lf 99516071190661) (lf 99516071190661)) (node (lf 134153036538004) (lf 8855446054063609479208) (lf 134153036538004) (lf 134153036538004)) (node (lf 14430036119) (lf 130853695766576) (lf 14430036119) (lf 14430036119)) (lf 17114816731)) (node (node (lf 33537050976269) (lf 1080971124630487086) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557138605) (lf 9298185957018279116896) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010214945) (lf 140752387571806) (lf 70925010214945) (lf 70925010214945)) (lf 141304359002353)) (node (node (lf 3557138473) (lf 92369177608216) (lf 3557138473) (lf 3557138473)) (node (lf 9445602264933595545760) (lf 8707655913298387664908) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1126030764565946594) (lf 3326241))) (node (node (node (lf 900803497552822404) (lf 3539303) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131404458762415) (lf 138552693194836) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192783) (lf 130851816718356) (lf 62128917192783) (lf 62128917192783)) (lf 2007267)) (node (node (lf 10268893319) (lf 900827138058944536) (lf 10268893319) (lf 10268893319)) (node (lf 3825639449) (lf 9371810775139363586092) (lf 3825639449) (lf 3825639449)) (node (lf 14295834777) (lf 8191246189211708604484) (lf 14295834777) (lf 14295834777)) (lf 141304224719037)) (node (node (lf 52229017165839) (lf 954870336271843392) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592315) (lf 7231790284410349322248) (lf 4362592315) (lf 4362592315)) (lf 13060772241828668530754) (lf 141303419248833)) (node (node (lf 11745419427) (lf 109961632350236) (lf 11745419427) (lf 11745419427)) (node (lf 11953940565910645915652) (lf 8707800028486463782924) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 139104396091565) (lf 3309873))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3522869) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 1384489) (lf 138548935098396) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 140746884644876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8855504637150434525356)) (node (node (lf 1155085) (lf 3309933) (lf 1155085) (lf 1155085)) (node (lf 1071961176731410598) (lf 131956428636256) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1513271053890756680) (lf 96767761055776) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 137455329886418)) (node (node (lf 14429708439) (lf 1080971123154092056) (lf 14429708439) (lf 14429708439)) (node (lf 3825541145) (lf 9150666019036560490540) (lf 3825541145) (lf 3825541145)) (node (lf 16711753881) (lf 114362363281476) (lf 16711753881) (lf 16711753881)) (lf 1153060609606975676)) (node (node (lf 10805829783) (lf 1135014321366990912) (lf 10805829783) (lf 10805829783)) (node (lf 8523341883) (lf 87970057289736) (lf 8523341883) (lf 8523341883)) (lf 8634112179769926238370) (lf 9482770504547611443392))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 163834346553390) (lf 116559507521576) (lf 163834346553390) (lf 163834346553390)) (node (lf 44535120437257) (lf 96766553096206) (lf 44535120437257) (lf 44535120437257)) (lf 140203907735783)) (node (node (lf 95668115988614) (lf 3408249) (lf 95668115988614) (lf 95668115988614)) (node (lf 11216124835161333678124) (lf 8264952076524132401176) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6107586579) (lf 130852622024736) (lf 6107586579) (lf 6107586579)) (lf 16980549861)) (node (node (lf 10268893321) (lf 1026927928028200990) (lf 10268893321) (lf 10268893321)) (node (lf 1414197357364871227) (lf 8486340042399976734772) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 53332690034775) (lf 8191291226307494019142) (lf 53332690034775) (lf 53332690034775)) (lf 1153061709118554302)) (node (node (lf 35736342749213) (lf 1135023667417153620) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356260897) (lf 114358336749576) (lf 35738356260897) (lf 35738356260897)) (lf 1099008066820260036) (lf 3195149))) (node (node (node (lf 1543577607) (lf 3293521) (lf 1543577607) (lf 1543577607)) (node (lf 59927477755949) (lf 136350985551916) (lf 59927477755949) (lf 59927477755949)) (node (lf 1486246157188972610) (lf 114358739402766) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 70926084202545)) (node (node (lf 29139004497941) (lf 3506559) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080969475564880040) (lf 9372062967922403770396) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16443416725) (lf 8707755012281399296048) (lf 16443416725) (lf 16443416725)) (lf 2056315)) (node (node (lf 12550660243) (lf 963877534184423468) (lf 12550660243) (lf 12550660243)) (node (lf 68723570810909) (lf 9298167925027583557696) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699612319) (lf 129756331606096) (lf 140202699612319) (lf 140202699612319)) (lf 70926889590881)) (node (node (lf 106113677893785) (lf 1135032463510175844) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557171377) (lf 81373255860236) (lf 106115557171377) (lf 106115557171377)) (lf 7449976939) (lf 3293461))) (node (node (node (lf 40134926082057) (lf 3342687) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719375) (lf 109964048269376) (lf 3288719375) (lf 3288719375)) (node (lf 6376005711) (lf 8191237155624174780436) (lf 6376005711) (lf 6376005711)) (lf 141303419117745)) (node (node (lf 7822122132367603810436) (lf 15302418532) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1396149973103722518) (lf 6862999537914772619308) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 14430150809) (lf 107764756545596) (lf 14430150809) (lf 14430150809)) (lf 2072701)) (node (node (lf 12684861589) (lf 1008913530995081268) (lf 12684861589) (lf 12684861589)) (node (lf 139101174472861) (lf 9298240002412830916708) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101321377) (lf 140753327095916) (lf 15101321377) (lf 15101321377)) (lf 141304358904033)) (node (node (lf 1315106069726691332) (lf 123155503644696) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 581699) (lf 7305793435686459179020) (lf 581699) (lf 581699)) (lf 68726792429613) (lf 3375401)))) (node (node (node (node (lf 1597573) (lf 3473719) (lf 1597573) (lf 1597573)) (node (lf 3288670217) (lf 95668115193886) (lf 3288670217) (lf 3288670217)) (node (lf 98531217785703672605851654) (lf 140746884644876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1957999)) (node (node (lf 1206988891270258692) (lf 3309935) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1071961176664227982) (lf 131956697071716) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132506252353737) (lf 7674728328156437577760) (lf 132506252353737) (lf 132506252353737)) (lf 8121131093)) (node (node (lf 18143619768329) (lf 756690503801831452) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622761) (lf 9372062976718496792620) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867253129368) (lf 1605700) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 2089087)) (node (node (lf 88521357582479) (lf 1008916280780783688) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575611) (lf 96766150443016) (lf 12953575611) (lf 12953575611)) (lf 6778806341) (lf 3227907))) (node (node (node (lf 172037) (lf 3162439) (lf 172037) (lf 172037)) (node (lf 3288702989) (lf 136350717116456) (lf 3288702989) (lf 3288702989)) (node (lf 13490512069) (lf 107761669537806) (lf 13490512069) (lf 13490512069)) (lf 140203773485231)) (node (node (lf 95668115988614) (lf 3506553) (lf 95668115988614) (lf 95668115988614)) (node (lf 106114751783085) (lf 6346436651858344083484) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134419) (lf 103365904662576) (lf 14430134419) (lf 14430134419)) (lf 16443547829)) (node (node (lf 10268876937) (lf 878300894658461736) (lf 10268876937) (lf 10268876937)) (node (lf 1548349) (lf 9371810779537410097204) (lf 1548349) (lf 1548349)) (node (lf 53332690001951) (lf 1622086) (lf 53332690001951) (lf 53332690001951)) (lf 2105473)) (node (node (lf 53330676293663) (lf 1080981571400237142) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862469153) (lf 129751499767816) (lf 70922862469153) (lf 70922862469153)) (lf 61029808136231) (lf 3326221))) (node (node (node (lf 2617368583) (lf 3490133) (lf 2617368583) (lf 2617368583)) (node (lf 7315234829) (lf 123156980039726) (lf 7315234829) (lf 7315234829)) (node (lf 1794243) (lf 130851414065166) (lf 1794243) (lf 1794243)) (lf 62129722499121)) (node (node (lf 83418980840616371656237074) (lf 13087522846) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4094074901) (lf 8855211866882985787432) (lf 4094074901) (lf 4094074901)) (node (lf 1540282755446358038) (lf 8707800048277673082928) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 8523833403)) (node (node (lf 119859250970780) (lf 1116999921515298860) (lf 119859250970780) (lf 119859250970780)) (node (lf 106115557187757) (lf 9372026958916594040896) (lf 106115557187757) (lf 106115557187757)) (node (lf 1144037465621479582) (lf 8781650092559614853200) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 70926889394241)) (node (node (lf 1008894837821505688) (lf 1117024662070427760) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197728417) (lf 87970325725196) (lf 141300197728417) (lf 141300197728417)) (lf 876643) (lf 3473689))) (node (node (node (lf 9740205152083657170950) (lf 3309923) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 3154436111) (lf 138551351017536) (lf 3154436111) (lf 3154436111)) (node (lf 7449731143) (lf 108861583835156) (lf 7449731143) (lf 7449731143)) (lf 1153054011731607728)) (node (node (lf 7822230220957885309060) (lf 16913031292) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564839) (lf 7084387488397454164012) (lf 1564839) (lf 1564839)) (node (lf 16711868617) (lf 1540156) (lf 16711868617) (lf 16711868617)) (lf 14020102025499227619388)) (node (node (lf 103914654638221) (lf 1135014320561684532) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905906333) (lf 9372081028500401651824) (lf 139100905906333) (lf 139100905906333)) (node (lf 17248821457) (lf 130857722298476) (lf 17248821457) (lf 17248821457)) (lf 141304224751841)) (node (node (lf 3154452519) (lf 138548666662936) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 8707745985290935238668) (lf 1630403) (lf 1630403)) (lf 13429788193594314358828) (lf 3195179)))) (node (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 101716705222793) (lf 131951999451166) (lf 101716705222793) (lf 101716705222793)) (node (lf 963880284776317062) (lf 81373390077966) (lf 963880284776317062) (lf 963880284776317062)) (lf 69826572574767)) (node (node (lf 112161730035853) (lf 3482023) (lf 112161730035853) (lf 112161730035853)) (node (lf 35737416622121) (lf 138555109113976) (lf 35737416622121) (lf 35737416622121)) (node (lf 131956429430988) (lf 9445615759235775758368) (lf 131956429430988) (lf 131956429430988)) (lf 8389566517)) (node (node (lf 10330428900450345598996) (lf 878300893853155356) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953526425) (lf 8855301942174068244526) (lf 12953526425) (lf 12953526425)) (node (lf 8255168603) (lf 122058944790596) (lf 8255168603) (lf 8255168603)) (lf 14093889002892771967038)) (node (node (lf 122608365609119) (lf 1117002671837872200) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325103) (lf 7674728314962298044424) (lf 12819325103) (lf 12819325103)) (lf 7852564549) (lf 3514795))) (node (node (node (lf 10000343173) (lf 3375433) (lf 10000343173) (lf 10000343173)) (node (lf 892973) (lf 102266124582956) (lf 892973) (lf 892973)) (node (lf 13490512009) (lf 9445615749340171108366) (lf 13490512009) (lf 13490512009)) (lf 1144046262788374702)) (node (node (lf 1220755) (lf 3375485) (lf 1220755) (lf 1220755)) (node (lf 132504104607919) (lf 8855193845887406506012) (lf 132504104607919) (lf 132504104607919)) (node (lf 64327135043605) (lf 107763951239216) (lf 64327135043605) (lf 64327135043605)) (lf 206716776947828)) (node (node (lf 12416458905) (lf 1026927928699289640) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504365) (lf 8486367067296275890234) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418591) (lf 122059079008326) (lf 69825364418591) (lf 69825364418591)) (lf 70927023841345)) (node (node (lf 53330676293657) (lf 1035951072684589152) (lf 53330676293657) (lf 53330676293657)) (node (lf 96718788228421268288176160) (lf 129751499767816) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 127008828350631) (lf 3260687))) (node (node (node (lf 11208302727) (lf 3424599) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577741) (lf 109963242962996) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432133) (lf 140747018862606) (lf 14027432133) (lf 14027432133)) (lf 132507192107217)) (node (node (lf 86321931657349) (lf 13087653934) (lf 86321931657349) (lf 86321931657349)) (node (lf 134153036562613) (lf 7084387486198430908456) (lf 134153036562613) (lf 134153036562613)) (node (lf 14430134471) (lf 130853695766576) (lf 14430134471) (lf 14430134471)) (lf 16980599003)) (node (node (lf 18143888187405) (lf 1008913530592428078) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399599773) (lf 9372026963314640552008) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010329681) (lf 1818718) (lf 70925010329681) (lf 70925010329681)) (lf 70926084087873)) (node (node (lf 1008911880453062808) (lf 1144050657881211000) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197630113) (lf 96766418878476) (lf 141300197630113) (lf 141300197630113)) (lf 16846266603) (lf 3178785))) (node (node (node (lf 110512261111941) (lf 3424615) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318524477583) (lf 136352864600136) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449731087) (lf 122055723565076) (lf 7449731087) (lf 7449731087)) (lf 811091)) (node (node (lf 5838659603) (lf 878297595049787416) (lf 5838659603) (lf 5838659603)) (node (lf 1515577) (lf 8855301941074556616748) (lf 1515577) (lf 1515577)) (node (lf 16711950549) (lf 129754989428796) (lf 16711950549) (lf 16711950549)) (lf 141304224768189)) (node (node (lf 18144022421519) (lf 1080971125435793466) (lf 18144022421519) (lf 18144022421519)) (node (lf 9298023808194401632412) (lf 7674476113383164837896) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1153045214564843680) (lf 141304224555201)) (node (node (lf 11745435815) (lf 98966515908636) (lf 11745435815) (lf 11745435815)) (node (lf 55531042054213) (lf 114358605185036) (lf 55531042054213) (lf 55531042054213)) (lf 139104127639725) (lf 3178801)))) (node (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 101166882300040) (lf 98967321215016) (lf 101166882300040) (lf 101166882300040)) (node (lf 1646665) (lf 7231916388498450808846) (lf 1646665) (lf 1646665)) (lf 110621361578709332567638062)) (node (node (lf 1216014782356905990) (lf 3506547) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 62126769446957) (lf 6346436649659320827928) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107603027) (lf 114359947362336) (lf 6107603027) (lf 6107603027)) (lf 16980582645)) (node (node (lf 88520954929301) (lf 1144021518205829148) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622809) (lf 7084387492795500675124) (lf 16711622809) (lf 16711622809)) (node (lf 1827035) (lf 129755526299716) (lf 1827035) (lf 1827035)) (lf 141304358887615)) (node (node (lf 122608365592719) (lf 1008922877850550356) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325167) (lf 8707745983091911983112) (lf 17114325167) (lf 17114325167)) (lf 1099008066820260036) (lf 3211529))) (node (node (node (lf 13221666949) (lf 3342667) (lf 13221666949) (lf 13221666949)) (node (lf 4094042157) (lf 117659287601196) (lf 4094042157) (lf 4094042157)) (node (lf 14027399305) (lf 8781541969884674048014) (lf 14027399305) (lf 14027399305)) (lf 70926084202605)) (node (node (lf 15944596496403) (lf 3359103) (lf 15944596496403) (lf 15944596496403)) (node (lf 132504104607913) (lf 8855301932278463594524) (lf 132504104607913) (lf 132504104607913)) (node (lf 14295916741) (lf 8781532981377116962864) (lf 14295916741) (lf 14295916741)) (lf 17249018101)) (node (node (lf 12550660253) (lf 878300894926897196) (lf 12550660253) (lf 12550660253)) (node (lf 68723839311925) (lf 9298194943326812946490) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424395685918) (lf 140750776959046) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70927023743073)) (node (node (lf 10625756967207516225560) (lf 1144037463741677664) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115691421857) (lf 78074720927756) (lf 106115691421857) (lf 106115691421857)) (lf 127008761233574) (lf 3391763))) (node (node (node (lf 13355835527) (lf 3490139) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877965025420) (lf 138550545711156) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 13758931085) (lf 103364025614356) (lf 13758931085) (lf 13758931085)) (lf 132507191877809)) (node (node (lf 117110136316053) (lf 13423370312) (lf 117110136316053) (lf 117110136316053)) (node (lf 516153) (lf 9372026945722454507560) (lf 516153) (lf 516153)) (node (lf 999917328870719638) (lf 140749300564016) (lf 999917328870719638) (lf 999917328870719638)) (lf 17114816699)) (node (node (lf 10805813397) (lf 878304193998700596) (lf 10805813397) (lf 10805813397)) (node (lf 106115557138589) (lf 9150666047623862812768) (lf 106115557138589) (lf 106115557138589)) (node (lf 1585337444088922192) (lf 1933420) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 141304359002337)) (node (node (lf 6778363945) (lf 94568200896536) (lf 6778363945) (lf 6778363945)) (node (lf 9445602264933595480224) (lf 7231970430594467725324) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1941613) (lf 3178789))) (node (node (node (lf 900812293645844612) (lf 3178861) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403519221903) (lf 139652204838996) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192777) (lf 140747421515796) (lf 62128917192777) (lf 62128917192777)) (lf 2007251)) (node (node (lf 14429659287) (lf 954870333587488792) (lf 14429659287) (lf 14429659287)) (node (lf 8120639541) (lf 8855446056262632734764) (lf 8120639541) (lf 8120639541)) (node (lf 16711852185) (lf 108864805060676) (lf 16711852185) (lf 16711852185)) (lf 141304224653501)) (node (node (lf 52231030448159) (lf 963877535526600768) (lf 52231030448159) (lf 52231030448159)) (node (lf 4362592303) (lf 7305577260705321746440) (lf 4362592303) (lf 4362592303)) (lf 15504023779) (lf 9482770506747171700960)) (node (node (lf 15503515811) (lf 123155772080156) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172896167502018) (lf 122055186694156) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 139104127590605) (lf 3375413))))))
set_option maxRecDepth 524288 in
private def p25650 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a1a753c3a9037934ae0ba81bc9a4f34e469584731a4d34e623484671a713a9628f814e9d4719f4340870a9d431c7431b4e9f8d3e1c2a74ec0b702a13a6e36c832c9d330fcc3434e97806a024a748c1611d213a5618b83d89d2739ec0ea4e918126112c0a64e8f82c2024a746c12900f93a2e0c48c989d0f09941d182a69d03014c0554e79833a02a23d7c81b0f5d1f6e44687da9cef1fb445987f69a3b15942a74c9980a602a261bc0b70a3e053260cc0210115221e3fe884688fb110c73c447b9cee3064443847d08f611a423585550896112461b8c99189d30de73b8c19110e017c2248e729833221c233846b186e157468b85551832112c26c854d032a30ca60cc44b1d0e306261bc8871d02119c2358555089630dc68e8e8789b206742a64e73885e378264cc4d9085e152c20a862714e9221e2328cfb1d0e3a04739846508ce11f423484430aaa112c22f8d2d1a6234cc5f8823d1a6a157464c81950a9e153439184db110e33ac054805d05ea04dc1e481d49d130084036488788961ba42f5888710ca1eb4046815502ba37ac6364e8788ca11ac61d4e8188ca11ac73b8e81187611942348555089634cc38e8e85833a153a741c65d0c6d3a0673b846908d6155474046f78dee1bf43434e818896112426c854b0e3a313c02f8de1085e348273fc6c30a1d39e673c808a9cfb131405b803f01cd39ee1e283d505e939e66c885ea9cef119c6ab4e758f1218ac3c14e7388ce117468b8e731cf2117423e847b1cea39dc32a8a749ce71174232846708d615542258d0d1a2a30bc67d855d1ce6324273cc45d08ce39e468b47fd90ca1ff273cc45d08ca113473a8e770caa1c74319841319f539de232846909b2340a73ac45d08d21554225854b0e3a344a739c4d9032a153271fc02d1c7d026623080989ce300a40ab80889cdf063c0c982f49cdb07c46ba4e6b8052023c734cd910bd1399e43288869ccb117c04c46258c4a11526fec39b1bf90d561aa82d69cc700e421e84049cc31b2439986170e25397e06c831105b1397632d84968f631ec4459879c907f20fc2234e5b904e210a72cc02d1caf022c2408e558f5e206c4244e17872a0f6a3d0c8a30f4122fe70b88be9ca71ecc728c8b51101393e13a8cdc9c9b143c28587631c971a8c70e4e49872a1da41f04e47918222fa722c1c907bd390e71e808a9c831ecc413c8b5104d38fe04483f91c7b1ebc40d882c9c7720cc45187b49c7304bc03e4c858196321271bc0cb05a1205646088149c6b0ba410c4e33999a33142108cba9c6307ec2df4e2b872238aa717c0f9093a1342705ce0b05a138b62a1872905e2137a715c1f705660a12714c13500f9389e21f84929c4b13642a6428f873e18ac0fb828e9bef0c746fb4e23873e18d2710c315072a0afc1ed4e1f85de086270ec31d0d89214e3478d870d76201e70b88528f331e644034e1b8da61c92426c8bb1099386670881189c2f230445247eb86121faa70ac5fd0e11207e40f88a9915622a2709c6a70e0d38463cb88ae8fd7084c35d87eb112e22b2707c30d05b138362fe825e9c1720044534e098d561c1a410c7991041381e03d84409c0b216443cc89710f1380e3508dff05d61b1244cc6a506261b123cdc79b113219e2700c70d0f9537fe2bf85be900322ec4004dfd8dbe1ca2404c79b10120b9a6fdc81f0fd322ac3f44873918221ca6fcc067170536ae08b82e71b561f2a2e0c2030c5217026fbc69f0d89225644b88949beb1b4c3434df38d5e0b6a1d8c81d07611f4609a80808f2f1e5c3e84df18dbe1a1a6f7c235046e2f72386c8c110a50a2e369872685130a24177828a830f062c0c382f48e131c3433d870896db1a9c38586810b412dae354870a8b530dfc1dc82e71b5620722d1c1ff0b0a16f21f1c5a30cfa16a21efc3e305d20f7a5a5cb4b16d61cdc5b64ded831a37ae05b814c9bd300f40494de78ed60e543944de582d6378e01d809287870f4c1e182f49bc3136420b4883910620a645188289bbf0bbc1ed4d83807a360a20cc3ef0831377601e845f0129376e18a831b03a9087e0fd85c08437086c175821e9bb315fc2de4dd78056090404582a51bab1e9c45a87f89ba702a4055807f00fa041c1ce831b1b09374622d83ef00be0074049813d0151373e45987ec8f23022c3d4879110520fea6e6c3e50b2a0fea3f9c3e50b2a00cc1fd47938f261fca6e5c5d308a9372633284969b8f00cc1f283fb03d6371641587e590ca1f926e1c6570ba6181a3f7c8b50fdd370613680a08fbf36643ef4dbf814236566ca87ee9b7b147c22a4d8d805636340454dbb8066083c2118db9809601b26dbc5cd04d2088a6dac07f00fa36ce18d82189b6322ec44d482f916620ba6d7c6430bd136b62e485e88fff0b9c3ff8dab918220226d4c2650c7a0b0a6d3c1110375364e00d800d1b2536963f688b30f49368e02880a09b43116432b849481af0e8436980d69b3f02846cec4430445366e3d28d9991661ec26cbc12305e9365645a87b29b27115c2014d91910e21943d64d8f88b602526c6c1e70f521f8e45187e29b1711342494d898d2a1bba435c86d10d5361e24e84ce81af15143af872881a7034c06b801c9b0b07ec17a4d8388be100a6c0c381035e0ee26bfc6311afb080c2e14d7b83f616f26bcc4df01fe14426bbc2f906620eca6bac5790b61) (q (ReplayFast.packedGroup 6 0x3eee12b80949f73148c2908fb69f43117c1f6819d0a3e02a40568455002209ec7d081529f6f166c2ce86869f6b187444787b89f6710bc2004fb183fe16140ed4faf8b2a36be2e38dae9f4700e41f6845d1df610042cd8f231f46365a7d6c139024e0bd2255cf2309553eae35385a09f5309ec0534ef181523bc40554fa79c7a023a7d2c28105060bd2778c39d1de13e8e29184549f431b841964f9f8f3e1e9c45a4f4782ae3d1c6cf4f9d89ba0bd27cdc5cd04453b760cd8edc9f33213c4084855893a133c25d884d10a93e5e44e81529f2b00fc7c9c45d098a10023f3c8090fce084a7c8cea91b790486098812105e93e3e6ca80a29f1b0fbc6e54f8b9f063e260dd8f878fb61eda7c2c06305e93e0e23a817d013d135626a84b09f03027c6cd80889eff174c6de4f7d87323a6a7bdc04500d53de671e80889b3f0444035478f84ce367a060c22b03ca03043c74f7788c2095c04b4f758482022a7b9cf6b1b453dc618a82189edf039435880e69edb065464c4e3d9c7a0fea7b5c7b30f4e022a7b4c5d71ecf17543434f6581ca039c35882d69ec71abc16e4f61881e09942d586349ebf08d469cc5cd1a713d763d7883e9eb708bc60c4f598b9a111a7abc3ed08ba11527aacdff0c693d4e77687b100d13d16120820f1e8a3b8a077c40f1c76368a074c0ef001603a27a8c241041e3d3e60c8ed71d113d3609b81d69e9714843434f49872e3a6a7a3ced7011136ee1208dbb1e8b3b5c60c4f1f9e3e30627a1c7a51b323cc2255c3ed0806100422a859b0b3a12ac28e86869e3300e478c4f41887a01f279fc6fb0d0d3cf601c81351e313cee79887b30f4e023279cc2571bb93cde6cb83fe9e6b1e243c386d30e593cce1cd86df0e593cc61338da29b3b36744514f2f8eb61c1a796c47704ea228a795cda504453ca6054805b05e9101e26284069e4f174c32c86069ddb11dc776479587ca012c2118795105a0fe2792c13500f53c8e2eb85d51b2f12fc2618686826704cc6cb4f21905a1ebc0444f1f805a108c7718f1d83be0fea783c039098a3c1a78dc6a90e0d3c66218805900f93c5e3c982229e2b10bc6c14f138e3a152a788cd99013d3c3e06580689e1b004403e4f0b88023c2635685a09e0f10f42004f0589ce105a781c4d908293c061338f010f660282780c7ef1dff172413382229de73bcc1fd4efd826a020a0e9c57303a51f263e488889bd3117c6f44eed808a3702775c72d0f01374e1eb81d490eb218443a4d7782be37aa69cc2750445104626584109a4f09ec19648c987ae1974163489f82be227a460c123112d22ee01c8059086201fa45cc3c11dd922d60108088916709fc05548ab808a027a095c2491831047e08f812b05e9225644a880a9147011405048a180be02ba44fc0b701cd227636f839b0659226e1368da2912f085410b82f4911b017c0544871808a1e946cc80a090df014c6e94791805a1e42042c465010921b61f28eea87f30f941fc43fd87ca0ff21fdc3e507f510461f38410881f0f9c207440d87ce1032411c37d1aed206e69384651a711efe41187be8fa7208c3e947c191561f023cac81b0f29206640d88188feb206c3fa47c990361f223ddc81b0f75111e45a8446800f22d400347e1916a1f8228cc86d0a31216e436885a909f21b44274865912e21c241cc8971071218645d889a8f1b22ec3c6485f917622e240bc8bb102d02d646080b48afb21942be483d911a23223c7c8a30f1d20ce4518832901b22cc406478b91661e2a41dc8b310c119e645086789023227c33c480f913a19e22bec86f0af9146642f8518888f20f4223480d9076111a173c81105cd202e40782e68f83203417347bd90160b9a05ac7bd01691efe3e080b48f1b1efc05a40078f1a001a3cac795000d1e3e3c780068f171e2c0034da388e2368a77dc0390805398e1f68e629cc30e2c7304e218ed2388220ec3ef083910561f7841489630fc4258440187da100220dc3ef0835105e1f784168b0f0fcc2c343ff87da0ffa203c3ed080d10161f6840488070fb42014ef98eda37da6c1c3ed1b05218e44688629def016409480371deb10dc03e4ef3904e1e7a0c3c217042a061a778c27705e9223e432888e9cd7172411e8e6a9ddf1c4430f4eed87a23b9a775c02d049e16543c84ee98f3e1ecc035809f021a05d40e74ee780aa015c17a4ee5910617a23d1c81b0f45021621284828107020c00480849dc7012c7444db185ce19e46d8880a9dc3017414080aa9dbf0c3c0724edd83320bd2693cd2708da11bc6a7481385ce208c4094e9f8f0a3a7c3c34edb91521ada76cc3ed08ae1002765c51f033a3b2a76bc79f0f4f22d43d34ed58ac61242769c3af19f13b464c089890e762612767c52306593b360c480a89d973ad40a64eb38dba1ca26eac4570872124a155cdd505551fb675987ec9d931c7c14186369d8f1ba45374ec588b6125a761ca7114d21cec5364ec18fb606e275fc3a9054d3af609a81d490ef22ac43b489b913619e275cceb91a5d3aee01d8165016e03b275cc4651a893ade0a98eb5802202a2743c6d902a1220644088b510851f0e3c28e870c6d01c645a87c280df01c4000806e8f8b228c3e24be7805200c45f34eb39166209242bc8ab10ad3ac60fb82869a3b1c7468e4eaf80a600d403f4ead90921f7640d87dc9d571154754c5db0bb2) (ReplayFast.packedGroup 6 0x449e228863aa21b012c212910ca24b15c4249456b8ad6124a886d10d0109448e18882d4a22f445c05051218016054288fc27f206d44760268177013d446e0978082a01340240354ce997de08e467451198992144288bc7b9111e187a88ac0130b461062448c7430c3d1fd63fa8890a22710d4888c0590831443e2358045090644367fe806ca21700d46c7510983160732883c793044944160b782530121440e18782d4a20305bc04850ff82ce30da87ec267014143ee233848488f7120c23d8486a1f30f3c1e5866e9a3711a42338d1a9c7f119471f50138896404a87bc039080943d60be8af082f705ec45550f380be43c62da8418a1df11a43208484a0eb11c483a4ebd8ae23af2876c46909053d860288d99105e3d8405050eb8066373441587931cce165411b85c91b8e41342f682cb06461b9c1bc50e988c2096404b50e78ac6124a867c43f006a40cc86750e582b6023a871c2310c9e172424290e1910217a2830c027084e0fe27e9ce811fa6418286fc02d07f141d64178d9900a2416c04f84cb20e93a2602281df1d1143762198492a1b7012c20750d98492022a23ec24908f9435e2b78498a1ab19f426450d38ffe38da868c457085a1002867c45b086a124a866c4590ad2198424850cb832a2232739c3ef1ce540b602f8de187de378225ec2fd20590b8607c8d86823b1a5425e4115823a0b8408a4f8588b63a5a030c0611f09432607490c78d4a431618982d6a187117c20050c19aa2108469d50bf884e011423587a50f5236643d080a1013e01b484f80f3071207bc1838daaa17b0114235900da01a01aa284cd790a1142ee025842300d5012602488088977127425d50b987de115285bc04508d622ac3d8909ea16b15e46d850b39ffa01ba858c05f082d42be2138bb6a15b0c5c1ee50ab884e1202854c4690c92120a0dcc1110371429e1998a54a14b11c482d50a388d61202850c15d0111426634786b897cb15145e8c3a10e552bc6022900900d92bbe577909917c92bbe575823d04762f42575ccb117b92ba61198ae795ce2bec575833115e12b9e5738aef06722ba2573c335067e2b9a848c52f10a93bce0138ef3213d037e06f9090a13f109c013806aa13b00b4045509b88d6028284cc2491961425e4208482a12b19548124f79805a3de2081c1030039424e2da841ca1231ac416d4cb18482092c6584be5848608fc5f2410182020072847c59518150276022809c84270dfc14b81ef042542362968d86a11711ac051508988d6120a843c4530896195430150858d223f12841c02d1c860fe2840c465090541fe022806c8f230f943c84e419c82368a085c00b0012042a83ec7a50115104e26f84130a2141ee32d8490a0f3171c234880ca0ef193c2424f11808a3c443d24e838e3a3a0a83ac1750a9941ce01a807ca0db41b4421507189ca105a258c0bb096141be028840ea0db1e9c80e506b873a0a1a834c45b0125419e1188267054e1fe43f78fcea0cb116c24a4105820a03ec03e506380fa01fc0fb8db2a0c301f403f81f71f59417e01a8fbaa0bb0f2c162505b80a2103282cc03908623f2282bc4730b9a3bba82ac573079e075a829ce550909414616980e4a09f1eb43dc808b0002027a826c5c90449412e025840ca09300b4044504780fa01fc07d889684270c041094fbb88c23eea306c68d0d6d1816302844d0c19411631482030b79379e03387ea8a871b4c2a18de6a08707dc10c4dfb803a07f417a4213842637ec1dc46d78daa1b5c22a4f93807e10bc7c9504187161c4a81fc283032602b281ec421090140ee34886baa07307241af83dca06f017c05550358d921c4a71bc69506060cfc71b503380b2105c276807ca0631d741cf862b0515384634781171c221ae21dac381076918963128726a05f115c77d4e5f86da397a816c0cb022d40ae3a483050d72207c1da502988862114241502788d6120c80080a0a04b174c30450238da61ca2810c4590921407e015901d849e022a80dc6590c691fa63f488bca0330e84396501789623d9a805c1612015215e43b88570b6219dc267487590ea39b27dfcfbf1bd538fe0258f47004e0f943cf8831108601ac2068481021e15640d980891c7e1ea442a88290d320fea80ac19503a9404e2298606a023016c1e14d9f8046367a807c51f02ca37aa806cffd0901049609b812505e9402e0c681cea0133c443ce4ded82be37b27b3c60d0c0e1b547b35007832a02a2802cd9b1e59400e0b28de8a0031eec4244fff82c237a27fec7a310911e363c687bc9ff708d46c64ff980963d1e0108f469fef20cc4224f558ba6196413f8ee11eaa181a7face5501153fce0ca854e9fe33dbc3434fef854a028c3fbcd990fed3fb623a817d01453aae1f78eaa8fdb00cc3f68dcc9fd736647eb4fe98a3e06827f3c82707f13f962e986369fc7009c2388423115639041fd4c37833a30da7f0c6af05ad37166e283fa9fbf16246c14dc59b8a079a7eec20705853d662378f589fb7147428d8fb69fb300cc2ca83fc9faf0144238809e9fab17242234fb3898a3eca7e9cc99073a3a027e8c26d01453f3e2e4823104453f362e482229efb05447be814c9f9710dc7e4c059083221bc20b4fc780b20fbc21b8de09b8311dc6e04fc585fe1ae27e1c2751b451fa63f482129f830bcc1434fbf873205427dec19d1931))) (q (q (ReplayFast.packedGroup 6 0x493466944d58b72107205cc0b909a949368148d5ea4970b3c0f24f999f3212ea924c5c70bd5491e1349245845a0a9a921c0c30f153a760b28e9c915b21e445650298c9e40a28add15b116d21ee427887aa477171c321923a8fdb1fb49154fc185e23f027e7cdcf1f9d49062ca90f4a47f1654772523d8b2a489a91dc0330b2a090c7725239861e0da416a52378ab2355a91ac4831086209c3f9523382e20242918c651238d48be0b38150a45b03ec17a4ebf848e3afa915c5c9046e088a914c2371dc940a63f980330b2a090c41490291dc9489e2e38ee49fa710dc7e952258c823372870c5cd21c1488e2a48782a44316541218e670b9248846d64eb7833a3ada6d6c2311b5948863c987e503ce0a64111521f88422fca2a9c55309da153a40cc819111148761d7855b0379486e0b4825aa43302dc0b280e6a3cb147c8f252178b2a090c2f4506b911a41ac81b50e184d21872437c86f083e43845fd8fd321c734a42118ba6a1c3107c213842117462fcc7e9c053006a3f4a437c41f00be105c20c90e117f621bc10d83f507c635446668ba70b2a083c51550e180be107c21390e1176e2e1c5c791f90b2a438a870c05f0832105c4378bcf17b6302c8478fc7046e4382871c4670ab2438a870c64f0b92302487090faa42b056c0de5213875a06f2908c27b015a0e4c162520f9f363522906c3ef0882237a905c44b08a61822904c2f31de30174778520780be22340c78ef0991b32340ae8c5aa40b45e469e9203886e04d48ff520184f6064c05351ff80ee020a8fec46908ce356a7fac6451ac53f262108d2e8b4700b4080cff5090501de81b827b111a014c10b810100ee106420b81071b09040610b903704f609dc44683ef22f2014c7e491df083a168c08051fb8842326a8fccde1176947de5d5902d174147d6237904a9d43198c13f85d31d41396e72d9186a3e715642ae8d5ca3e3108424151ef884242027a5c5231e9543ee2ac90faa3db112c229860aa3d7107c6f051e9a0a602220cac1950159479e0c4888ca3cb02dc0a951e3871e3a6a8f0c67b0d021692794ce6f1e51477e08382f4a3bb0dcc09f837a85870b0c162831504393bbe2398eee8203014c44b80770201476e1e382c8a3b31c4454a51d79cb642028eac43f235943d60198dc48f2b009c3ca486f806a21ba3c7c22b0f1d3e3e13a8f8ea1cb11d487a4ef3884e3bca708c30b1c2140ce21b9032a0b711c482d50a18062428281cc02121c915f6186903887d70fac2be51af88c246ba8aac38322a941be238906ea2930e1c8a4503b88b6025a28dc2ff2075135628d84d49f6700fc7d94ee59dca0fea707c35f1c1d430e01e90c281bf0c4406f4e5f8d56397a8e9c6a11c3947462e68224a39f2a6453887491535473672d8482a3971e2c3ce806c9cb7396c1fd51c98e2214fa8e3c3af054d47161c8828ca3870c341f051c18c8618722eec6e10bb946fe259889ea37b1ca431b5051826241428ddc15f031645cc1c781d0a21300dc746812902be04cc45c9108913f00dc094889e9c47388c31951b987de02dc88a801ca36f15fc6bd411f823e4142732c03d1cc946d62188efaa05f10ec817509f8096427a8d9c465084a436a7d7c2431f5d23060b183290316052a099c13300fa230403f413380ae01540998897010546c60c6851f02c605328d7c259012946b622c866509293a3601b8e8ca35732648358e80882316ac208854ca3533eb40404e2980a638a28d3c0591de9469612d8ddca34710843f951a190861fbc1338fce8fe31f8c3f84dc988b23722037ced700dd3ba60228ee8a30f119c8c3519f808a3e0a8cec79b116e1bba74cc3f11d31374622d80950866017c81b8dd1111a125420c81fd073a0ac43148286986f059461b519ba1c202128ccc025221b083c88651978872360a3fdc26903ce0a943f187faa32b017c739519388d219042414fdd84ca3f7220ac4e10829464632f8494a31f18d431c83a10bb646362a28728880f00fc2034ded8a3e37b2255c4ab0801462e01c843108014626107822b008a00943c7806ca30f1564240505b8846416a8c2c153016e05ca8c1c43323031364285517f88ea027a3c7c79d1b321e7c3f7878ea2fb15c424c517b8cbe10ec22b8494a2f3014c4594f0f9e1e07b27c5c17d1f1545de0298fd2a2eb0d647a45173816e052a8b8c5a508ba1682317c62f08a945be36686ee8d371a6c168516d8a5e0b828b5c1f30c2a35d28b4c68d22cf0c2435c51658616426276dcedb1179458e032821ca2c31c3445b4fc58ae2125a1d9c3b30d223f128afc69705a1457635582d6a2b7205419351598d9a0c9a8abc39f0e55455639b91538d921c527e2c81f1f893c4678888b4a2a3391c389514f90be229a7c7c4771f1e34e288bc477222d40ae345902aa29b1bdc3c1514b873e408a8a4c6cf0e293e7e01080451f3e01b28a3c30f1be54516026804f0f81450e1c983dc9b3b1e946cc87ad0f2636728a0c31305b13d862388f609c1f1ac40708e0ea27f198c37f8608a27b22042f54f3b845e3cea75ac8e500393a460c48eb51d2144ee21984989c7300dc71c513986360bd289bc36307bd44d605187f7054d440601a9100a2670a9418082a6a26300ac7ba4049808e0122897c4dd0b720bd2896c1651bc544a6776826d2251425e6cc9096a25743f4894c7f70549) (ReplayFast.packedGroup 6 0x7bc6d54f6798a23f1c61e4d5184aa18143808f6695c705b41e581d681e3159c8c040b5846a21b401680b5006e03c409791831aa210fc88d807d0086016469d847115c632b404589e514761e9415c8d9914ce06ac04f4ae38ae2126432f82bb056a35bc13a8ae2a30721b410991a71a75084e016808b0f5220a41fd87a710861e944178d992106084c94990a28943173493440f190da314a05ac235017a21b401683e518a62edc0c38c19008a04343d287a9210636643d084b320fe0c1c105878b094203c485f8d51016a045c7c1929b1ad211c42b191831a7502d625080b50f9542fe60c802d190a42fa94dc17b0f1936ae07983891b554a661328222a52f11d48045017816e057c0725013a026405a94ac86d1abd4a4e93f928c9fbb06a40d990089b53422431e907f1fba228a050c04520fe11ac84480a1040e36a2876c64521d94a460be8fd6a51f3f1c6ab528da0de42947eb8da303e635d4702916ca5170e5431b528184ee09ec7d6427984f24a02944c43f092942be8578e809bd7059c6f55269805a49a2943c3cd05914a1633390d6a23710fc88d5283887e439a940c27d05e949fe6d1861520dd42be3f9882b0f2642ba93ec3f30b06115293dc563093149de04e8ca2a4b303d442a522788661242902c5550931321604587a710861e946cc846b030e1f0e45581ad21450d2e1e682c0834b11ac4218841108a1e9c6cc87a1116a22ac0d28f7a83db1ba41d6834a832b192c92c418f8e1e3b0c39e87431511027604e886d083e1f0c0ca80532402029c0c788971df9065604e87c3206e21b420f81952442438c5a081ec8f87099411e87c293d3165491587f103cd1f0e0168fcc8cd3058c0e64195813a19a439787c304fe3b8481f865f206e06544f4844d0c6a18dc2df8b698d021ca24f4c65f1f891f0e93b823d005a27a404546699a8a1cbc04e85df07ea192c3e18421190a014c7b691792406481490086691a6e0f8c2ca8b68990b109c21091e717451f0e11e864b013a1f0c13f9037032a32142d184651a6d1f0e3e1864b013a32147348d6a8f87192c3e150158dd2489a734d0070ace065402e827b024a3ca41e89014910716544414c8588ce168a0f6cbbb084634fa04ec86d083e08f404e85710932197c31e802d03da04d477e82bf03ae055404789e98f5a399c6b085c70b2a17a20f6c86d083e08f404e85710932197c31e8bad1ac230642e38e68813b351411e886d083e02742ef83f50842109c1f181ed0b2a2e8c69f81350c96290c04182bb151d07b611e802d01161ea441487ad0fca177c1fa83e310da109c20f809d0b2a3f645d681351dee290c04189e90576081c54781ed0c963212864d0c90a2139a62ca8e688027004c93d4b698e221cac5b4527b801a01f220dc059083549e63418702a4ef18fc6b0527582ba33ba939c15d18e940260229008a4e31554851526f88961252913c63f24913b5e31f9226830f306476b8f7a813b21b404e8135083e020c2b981871ba540166a2821388d6040204ecc4b042602743338ba70cce197411e8d53200a306204ecc4b04260272932c7890f0a1b0c38f912f80c2105c8978418813b08f404e4de180c2378204ec09d083e2d046a2409d87ae35142ba8bad005a306402287a50f5236643d0806b00da0434103809c9683199c9324213849e00b42ef83f507c60f5c39781a310da109c2ca857301161eb43f28e670b923f340f385e9042611fc5a0526d8b8e19042f5526b8b8e19042f4526984ea499e795808aa4cb15d424c4fcd81161eb43c98fcc9fcf12cc7f3526384fa1c7c31c409d83aa0b1c0ba8265013949862248496898f04c42638510a487190491351c78c8211a4080406f841e01bc89850af84ca48aa840c3cf02c6074274dc3531d3521be921806a8b97097452141bf8ab60ebc0df45178c9a471a23ec47d1a89136e2e585171019042e26d810a88fb334c23e864f1abd18c645f87128c5b12a426f447d90de11f42108427083e00b41f2908124c6499402f84191bc216ac85790d90f5a1e943d3888f108618b45dc8bb508d2171c83c926121dd18b620f805f082e13746f08419176a16e423384850aaa155c5dd8e7b206e18c4314862d0f0d42be20f842124c642ba932c86f08fa109c20f842121022e8c931c1350106081c931903704ca375a931c20700a600b469d824921b21eb43fe82a504ca02aa91ec469247948862108427174542064379081005a436491087aca4c314a430d525f81661462840c47d0842109c437802d176e08bc04587a7108634ec7e38d6921f632b23e1c4690b4518b626b84dd00be13bc36186bf08323aa42dc8ec905e911f6669886f1abe00b486c87a7108642a46b0864f005a43643d38843090e0924241847d0dce155423390810f5a1ff4697805f206e0994153874f1aae136420e86290c6218b43e18d62a29b0f3c8a6525d861a0bd292dc4f1083949662ae8486a0d7017c20c9037040641aa91ec5c70c3921be4378e9118013b36320923c9d233a440048ecc9d2715cc749525787c62a3a43dc4bb10f639b2145c761051521be4378d44a4ab0b3c6e3488387f6220c2f652479b6e39dc92352538b8e11bc40652518b8e11bc223524f8b2a090c10790f4a49b216c1705229872a1caa05cc4c1017121be437924c902319042e385952451146628c8810a49b)) (q (ReplayFast.packedGroup 6 0x1c40359003016101ae0258071017a11bc6a284250162300401082cd08ba101c2ce811319de095405c8843108a1e9c3d088b500d605540868e7c817348cc24191871ac618f46ab86ff01723da43044113884a044a166c4250042357c12791c684e708cc11140b18162343a089c23920721ea43d087a5105e1eb43c98021009611bc1f391f5081e3b8c0358f9b0b5e0844087878b04e612943c640b180e202c408982278076374a089cd4510aa3002058c071017a044c01d8fbb1a8a089c0588cf0844f02f411382cd186e3562089c071022621545f080bd08de08cc1668bff033a147c8f28323113a47442a787930aaa211c85542cd8b9a009c211804b08de0f9c72d91870b2e163c4218841104e111c003882f09b6418424f91f50cf213343df411382262fda058c2370161089e11d80b1804e108c1f39243232616442c58843108239444139251105e49b483091f50d96127c7cc4071994635147fc904701622064113807119063ce46344227884a10241fa8441044e320c2308257012e28ec119883c844f0094212804b08de04446cf8ef30f3e1e743d085970b1e20bc42291b323e2461c30a8611044d07a61298ddc8163411c6a28bad0c82171c1f3804b084a02146308843108221143f78f59105e1e840128237209a46cc8fa806b000e466c36885ad0946043c3df85930cf101c6212804b07ce04440118d9f0f3e1e743d080710fc220bc42291b323ea16bc2d685cd24aa001c30a8273016602c423d84870ab2133c42c885d10ca204c166821103ca07a411485990d3248dc04b52558fde088c11482331bba3394688901582d243a2113c7ef07ce3d64113878b0da2497a630c04b010a3ff46cf488587a61e2241ec16918c11d661d686e9202a1d6441e88849ff33fe46a25183a3061ea27fccc01208e328c92a8bac90ab108401983e700963fe471f87a7104e3c7c83083fb0f3a1e842cb882f108a1e2c8fa918701ef03dc42a5255884a3fe463c523782aa03420f6c159059e093437481eca46715743228486a41f10947fc4db1884a342a138c4231ff1044e0258423006611bc1f3860f046a1734841808b0f5a1e943d48793105e20343c587a11052483c8e890db23ea127c07b806b07f609cc13886d10b5a044c2cb8db0a43f02dc917520388b644b240cd047175917be1298169207507b60f688190bdd47fe2ca824d24a938a601c843d1c513ab675681baa08f411c03b8d0ea3f715742425047a3f6014c82351fb80a609dc13d91d5807210f48ea5047814e00e482351db807210ec8bb5047833610f482351d59f5a01f2562c24f17d92af65628ab703c22af28c0c93f03c2252a857c2cf03d5428612a91da910322049354dd384a648ca4f4c23703cd206e2108d3c80ef206c01a8053215e107c03f807722160ab47404077903600d402990af083e01fc03b82071ba64304850826513d14286857881b006a014c20f90a100fd42be8578dd31abd206e740826523aa206c8c0841f0106081c4f4c033046e27a240dcdd31036302a8eacdd310363a0413287ed18153b360198ecc902300cc40850a1a142029a8c1c82907f945e690f8bfa9ba7206c63ad05f180128d68918082903731d44368d5f23aa08d440d8d448cd30624334481ba2f2358463a8a3522f23db4901881b005a06246e98ff50201374e09a85731ba542263888a8c946b08d40298e7919463a041328a3518ea00b48bc84371036422404587ad0f26483a8c0d2811d0139be12a8e6ea143085c10a8edca11348dc72c500582a605340b1832c946b08d451a4e6f8cc64a1a51ace8104f609dc63a8a35055a28ea640c559190136961ac815098eb107c7378c751d0209ec13b8265235a014c8bc8e39083e00b465182351b4a320c4f48fad040e020a6d2c157005a023c3d687931f3648ac6b74c759cde107c02991791c723a04132827704f640140168c75084208d48fd8c6f1a7a36947384c7598ea327c6a9823502ae023c6d2cda51f3540167d691fe9fd3054c0a6835106ae0b22744d053011539be20f80531dfa085c10a8e6f0151295e50189fb0e8228224f2c0451b3d061e7f48150816b02d494a8e89189608d404389e5194631e40c38157175a46046a2843f147627f412a817293cb420c63c8187175a401409a82131a5e10dc77e89e51476085c065825505aa295a802d1831a893a2694a802d0c7a19946259005016a4a543328c4b0c7a3a246a2802d2112210c42087a71b3202248508ca324d3055c63c50a1805a1e9c0448155104e0fe463c90a1019233bc1e58135039a27940ba84371fae34ba744cc4b1a8a00b48448843108a209c3d083fb1d122eb2926c557195546fe02c8435082d40f67e38d3a946b3eb4041451983c228d2192c46520790c1e1928518840337ec10082f4830f00b41f2908301161ea43d087a5008a21ba05ac235016a312c0c391d5060d469e02c84351d19460e2b8843f09310c1e1838d45230300b404587a71086084c6518d2f230e4a3a6d5ce1d0a210c1e8df9082830f312c05a8235017a36ac5d6866508b200b40c38c19008a1e943d490831b3220bc3d08307217e46049138d2ea303158c6518f831aad42fe2b88dc89b572eb405e8235189642fc6a24307805a41fc183804508e2416c86d8fd71b4603d40f883891b560b9c7c1924c9b570c1c02288a3013e) (ReplayFast.packedGroup 6 0x3e0a7b5c02d1ed63e0a308c61121b538f60138e3d1831160e2e98ee104fe160c6ff80ad0c6e035c30151a188d6468483b52c582fa3f4289cc0531dc201f403f8ff901fa44e2961c46b104a20a46cc882f108a3f5c852852f090107d60fa801ca5831a3435c46178c2e1ce41c586b9117e1c5a95fc6db0e49441e2e49106a5334a6431b50218cae4082146c1f7051922e6210886c832310e424a410b9dfa042c0cb8191112d042e77e813503aa22e41e0807d0216225a95ec3670e114aee0128068a573334c1078baca56f165468752b5887e435a2b4c6670ad14ace30c8d6e910700cc44152b1917e42122b4c5691d891f7e01287dea507116c94152af8ba63d5a956c6370c66080c2df52ab88ba462a6e8c03b1ba14aa628f8e24a1df115c21c90e691032204877500d80964032953c4531ec147e611b8d388ad7116c2b550ab88b242aa7d6c08300fe015c7d6515b850602ba6b8c6cd22b61bb2379c30f22b91bc66b885951a4519ce0fb91f887771bc433986f2876f0c3c17a42df87760b7c1db4e0b8d222dbe705908496971b045a58b6f169d46de11b8cf68837016421880391e3201fc27391b708354a968c390011f05472e1f3804b084a472a951c45f1d2d36e6012820f1b712e4e1078b929e9b16546734c5f82ae317a5a6c5731e991b063878b4c894b0ce4252406b834601aa263c6c1098d48963279224a1c7488487152a1845636da84ac45b23213efe05b8fbe8b9f118484a43eb8b9e0faa94fc02f0f151fee11587fa9e0308c4780529d8db6115283dd13b0c4e152a747c56f20f51f7e79887df1d1d4a6e1078d8ca52b147c0ce8d1ca51b3664417928ca51f10dc71c52538a5e33d2077c0510e3a18dc31982650b5603ba91ecf0d1ec93ca6770903f1e513d361ea8f4ca383190491e50f78b8e11cc8e0502d87ce494a7fec4332059084e21082129e0b3c1487b4e8f9d1e083c115841f1fbe079a7bdc4831ffa3dea7aac8b300be3d5278ec0270f4220a478e907ea02322cc7709010a01b1194212900ca50f388c14252818c66388c759526989c242c292dc6610ade40828fac4231ec100fe01f91f4a4ab115c8924fd188ee3f42760cec10f6d3d0601c8f409e1b002c786525187ee28f2921cd1f1976193469152378c5648ce1cf87269963093c658522f9ff20a1a5b8cb6f16962d465b78b70969b2d445a58b6f16992d4639c87410e662d425b8c74d16e12dbe3a9873d16dd2d3639c873116992dbe3a48b6ea4571d045a551f9873a477a8fbc135087e15c4041849923f20bb418e85110a1e12a4249845723ee3db40298e8d09be1064264867d208947de2b8843f026a020c24c82b503ee47dc1425183805a460c0474f21805a3c841fe51f9826a10fc0418571208612628fbc391073a3af2821c2b520851fde13387f721f947d621c91f482e305c48745125887244928fac4c51db10cae291832a90df008c43751f1804240722d0c27f1191160601c8efb08021ab42c085a0a3d715fc6cb4fcd8492099c7e64ea5a30a3a928f2c5fb092947460b48ecaa38f05c46f151b9a29222fc28d519b84ce028a8bfd1a10905425612c86ff212943868da8f09231542be2198494a157195c24b50718c9211a424248758042023a2c2c053015d07fe0ff85850b7d15e62bc887481fb03ec07e80a8a0db1cc45375039831e2a322eac5d50b0d406e27d90709ff302ac1ce80a89fd7328c9348c00990b05ac74b46798042109433c822919093f76022917e9f5328b4511829b14393e6e02f84189bcb117c6f24f998b5643827accd951f353a3e1078e8e9dc742a442187ef1b6d228e23588a280ef01dc05a4519943614645214eb782c23dda747c0450f1e41fa73ec4611bc939de0b790e89ba708bc2504da9806a11847474d27a08e11f2678c45f1907058474b4c819cee0a92401c8791005318602f91ea986f10847bc47f78fee0a8a5cac42120512df601a809496eb00d48d74a559b2a48aa432c11113b9216652a8a63067229ba42ac339209920f626290c2901f108405a467988d6008421281a50cf212047ee88b48f7f032c52f478d805e42ba368cfeb0f4919e6010846b0f4a1ea43d38d990f42210c6d445dd884e02d22d6c7a7104e1e8c78f459980be39e22c1c27f0ba6406a266c51f1d6d129634b916e88c7096404c40ed81ce0c44076411380e234bc252805f022639cc2ef860f08c6160a252cd450226300430784a5208e13342d688430f4e16622d7d25b083116b632090fb176913362c78021099a156468b4583a1fe06748f2858311421a046934599a03a00b45cc458f884e21b2195c0b7065648ba2c1c3ef0a3e06748f285dd08a91296217805f007e46e2089c11300e234ba089c4a51a8a044c03890471702411c5bc842f0c82411c73887a7108643ec8fb44a580be044c73984a51a8a2f140108c81099b41b487744a582263514600805f0c8239c43d3884321f639cc6ab449f8b0616f223dc839101d0b363578686822701c48238d450c82044c1668b7516fa2e54738805f0f4e210c87d919323d62e6a166d0471706411c5d18641208e017c5bd886d1ce2107c3d391f9108643ea089c11318d2044c0388cff02263514320846917da39c43d38843090643ec20f902d1a2d044e6a2842710da300205ccedd1f520bd2058c3c31e6901c6651806b9032)))) (q (q (q (ReplayFast.packedGroup 6 0x3243a4902b05ca3842463c3190d8920e62969155118e134a3e7c39d2459134628e854a89370db470444298f961f3c386883909a210a424d83f50991046e07a811a918f216c4634e018d4a4502084c6a506260b6a081c1090205046607a849d0196134470081189ebf4afc70d86089e5b108c86d4ef381b604ea441c5c708ee20fa415c23b0b2a17243f988831b8e20ac19c9106894308d42504ef184ea00ac11a92669dcb3d843d24edb887e49ea729c43f2129390e6cd8fdc9c3f116c9444b718d822dc45aa4df3838a02a26f7cf5f1b2a3cb2438c871183136be2198f9a9b2330646c88dae95b74a843c987b911352b5e136847722552b5656a8ad706722b6a563cdad1ca643f2541c8f114cb1cf44764a439b2a426a51bc7ef0445104e2648412943305bc6f44a1594be0cc45324a1384ce29547984a0d8b9216542108ee493f315241d081070e521a0c26f48b7871203cc404484b808a3bca35ec7470d79203e1f683f30b490ff60168e4307f91e6e1f883ed099118363728e988a9b0afc70f83e089731cc451940dd914a03721dec391056e0f8206ec3090d7503568b885a4813308d450c4073942a0d341af807301aa037404c407380e60c446f9435d872a1d941f0407381be01ca04cc31122e6487c96c8edd089e026208ed2b71a2101d61188dee80e701cc11b8a15023a01d41ae835f069a12e42a68be9080a0ef41ff454d947649445214073823a01cc50a835d06be0d3460184b98122025c1dec00b13f10d8601a80908397442c60041c3847a357a08ec07503860c4450a832f06c20d341ae811d046a072c5238a3b1486292451e868d07ee15343988745149629142768e49147e0afc24e8a1b09720c2442688a70d75070e08e8a1506ba0d341b0832f046a291c5218a4914821d1c563914f0c19047650a83110386047409d83cf1131047650a836100ea070c279807306ba0d3405e80dd080a0ef451d8a3f1486292451b8a3d093a1a4c36683f7023a3444425858d0f350ef60438073077a0e1a0e1c3110d4a04bc16d40758a0e28540e183cb00ea0d741af8091077a398c21f8437208e203a1deca1507960c4409d80d506be0ef41a68ef0838728540e188b7077e497245bca15065e0d841a6835d0a0613c41af81c325a622dc669807300ea024471348b7947e292451b8a4121d22b1c52588b70a5a4b8a0e1ca1506c20d7c669807306ba0d34197831105de070c03a83e101221cbc7138a430a9b29245238ac70d263b6a0e1c2ef142a0d841af850319a613c420f807306ba0d34197831103860f3c096854d1c4e28fc5248a37148e28f45208a0d0d9a1d1c6c4916122d915366f4809705b6112c22d867b0a9a1ca45098a831a1901d618880dd00ea04ea7bdc46b1ef543a63a38735161d389e1208dfb8486300a563ca49146e291c345916e944f113c00e49f9889605424facc9302ae31a21c3c22f1bdd01ce50a836106ba0d341af91ed00e60e4c0a7407380e649720c3c4591c4d01ce50a835d070e0d7c87483cb00e6061c06e89f4830f28541ae831106c20e1c1e591ed069a061c90f813a830f01cc17783111dce01fc09782ef06223b9c1c39047142a0d741af83610c0a0adc32c83cb00e60d3416d84370cfa16ec1028017030d0e1e0398a1506c20d74155860506be0d34197831125b60e1c06f89f901ba035451392d90133017404c4a278c0a0bbc96885df257228c45138a2f14522884505868f0e8e0e161c28d7093f347b496e4387942a0d741af82ef06220d8430290e90bbe0d34197813507c23924397812f05b61a247f58a0713f228241c38d7093eb3fac4f98a0103be27d250cc22b17ad0266177809885571124228860a813337ec0554073942a0d841ae8605057e0264039821a8133037c50a836106ba181415f82ef06be026418882070c7a0e8c5638079080a28641f0865525ce334c600802d0555286603c8a1506c20d7430282bf05de0d7c18892d1069a070c50c90f90c092b1e50a836106ba2b1c30250f98c16124c2e990f88b47109c2d142ab9eea08bc15552e79a2632dc5f482691bad4b460e5877d07c140a611a9178958f0afc10d4a15a5a20c4481482ef142a0f62561c8eb11ae0a64469438d8a620e348a94ac1958e2b0c56048bf8e7622fa972ca0714121cc450252e39c8e4522563c7470e6a2b1a814d2df20514b8664885591a0d48f6049825e917f1adc45f9148a24711843015029a4ba0e4c91e917322452a0e6a190291ab12866225814e942b04b48914a13942a2a0c50c852d14252a0e297853115050a160548284a5b3070c96c4ac38e622b0a26ac06309a94b7e06c9122a5bb053c0e1813aa5b71dec44c52d1a246036406a923d06224b44778d25d22e6070c77892d8a11f08d45f642e18a6e0b82540d08f17d928565468a810a6e2852967cce50dd234426d8d0e3259e36c467f52d98726061a96bc3ed25ab17e42cf52d3872a4972968c39322e52f7e11d8bde830f061c0a5523d86220e3c91e82d6a59f438c5ce46799a8a30045d68ca3189619e4697480f9a8a3004697880f1a1d4b363208d60814f017413b80a6a47b19ec19648538612214a0fcc4f10832137a0fac1f903e93bd602c81351de945c68b884009dbf020c7868edf24794b2e09a8059086e41ca0d2c02103494b263158286a52f05f494b52c79b36) (ReplayFast.packedGroup 6 0x44da6bdc449001e025267cc6b105b925ce4b0833912e5338e1998331127d32fe224800f012a0d8c0494c8d91ba23bc19f88d898bf1144224825522fd30d61f683ef185b36c49064c298492366c60c4be381ea0c2c70c86b897c321046cc8b6f84ea422a2c0c44d0b012d56327910c962b00647be446d88da01440be809f1f0e3a9a587cb15161e056c0ac8bc4969315246ff8632968315c46514b3f8012135c20b4b3d997e099c61a4b3b85de16fc7114b399fb611742014b3785de1c7c2de4b339abe343c7d78d60842b2ccc10b82151dce475259ad2c71ce12cce01c843d1f592cbe2fe876d0e111f3e18d87ce8e0b1b4c34f875b0e090b962968e470e1a454c172908c965b1a2c594c6c90ddd2c9e1c981c107b12c96065891096470c5415f8e4896431cc43648d88963f0c2c0638e0a96330e8c31e82a11f512c566468bcc96271b643854b0f961e317c5f04b0f991a2f2a57ec51f1d092be61c9839101592b9e079838110112aa63b888c6954b03d425e4a5f8ee6385248dc36b0de5245e01b8ede903f071c74a43b9860a0ee440f92c090b71a4439d8b6e89a71a8c46342e785ce216c2694625a53a1892488c2fd22bd22de488891703c2246a44fd0e90cf6231a41cc1f3116d1f9e10182f48a9318cc101863689cb094c88544c18056092c045442988ba10020ffc1ff0b7e0fcc00e439986fe07bc18087e685af3bb413684771f69087e1d5822d248d07d612482671f9a172400082231b2a43f20c3c0751925042e74081f7235501d609a8571087e020c03a8ddb030e36ac7738f410215061e2b8843f093204d4041807503aa0afc6ed911303f60862085c43f026a020c03a8dab087e04d42b88f0d09323a2403a81d5039e020c6ed82bf1dce3a340b1900507b61a0c33d877b223101d62b8843f093204d40418e8b021646fc28585ff0a1e392c25986a30eda1dec3308b4103ae05540fa821f04320bbc02b907302c604fc1318075030e2f8c6148f4d230507d621f81350ae2020c7258b410bfe3c341f6803903ea086210fc43f026a020c2b8810b0932392c8df865b043e19846c5801307320b5c1f18586873315c421f8499026a020c0858e4b254e143a16bc571087e126409a8083021646fc725865b043e2d04330850f0ef61db428586a31c9a17fc6c58e8923ee068c23c806519ee061c1cc81970dca1a1c26082d905ae297c272833105f22cf459f8b3b1552046c20580f50851139658c8b5525662d2216bc2d709ca0cd45968b2f25662c4a272cb2316422c7c5928aa516522c9c20580f510710b5e19c833f16722cd459b8b15166618642968d6c830f075c77382d720e6098c09f8ae88217041c272867f15fa04d421f8083020e15c424c84e50cfe19f40858b0f030e124c22d825d0a9219ec8898ef7185a35ec6c2910315de227c67b865b062a1c24573410b8ae210fc24c81350106042c32f84df1af6444a2a4c571087e04d4041849909ca19fc08381870cfa362c8fb8b0f15f230b426f8e310a9218ec33586bf229930b60838571087e04d404191131b0a0c5494d4b0f85de38d257cc4e50cf604d42b8843f020e061c249845b0106126444f825d00ea19f458791131dee35ec3138d852206196c18e83150e122ba457c4b0f820e139433f8afc913f0e6419644e58ae210fc24c81351d163af432d8661168233e436184e50eda1dec0eb8155255e4b4404392d3027e097c6588d2f113e2b9c5878f3b185930a60aa815f05b22b9c5878c291e76338a76cc0391db14b4e09a843f0106444c6bd85b70431227e44f8e00a5a34abc2b8843f09323af43308b4119f21b0c272876d0ef6227c09a857103ae0b6409f816104be2ba45f152af826a15c475e843f093233e4953c77b2537058c0eb4387870e01d46054cf9887e15c408381350a2212a492a8cf89d7b041c2b8843f026a020c92a8e1d0a2212a467ccebd15fb063426f4af999f22be457e4ebd9dee13226d5c5711d120bbc17881d51d260e547258ebd0cfe12a46d54ebd8a9e137a725c50b1c96143a1ccc38f07323af2744c44b09251f3e0fb87ce96c300b486c4b5f88d63a225a1cb5f16c21d245a15077886e16d48885053a0a644c272ac4670aae436472a9076a4f7090494d52518cb24092922c2ed05d20682916c0cd05a117fe18d831d0a1d17ce2f985ff08a92c3e1b98ae7195d2be65878afb0e622be2587c73d0e6e2c3257ecb1115fa1d245874fdb9fb64aba90fc2a121e947b6228844904b245fe8a78608a2e3172411b85e8a2df0bfc70551618dea1bec74c514f8df21c0474c51418c9e11ac8bf4dc5884e009c6e247b1841e00943d8512b88c244b20fcc1f30c3235d207fc0ff03f144a61bf902a905b0eac92247a388ae0ffa050c829108a20b43d188251b320282883c5631b91042e2b3810aa1c3209495390e0a1f3099438786369b6f090c1078db69e8b10947a24f5984ea426c83e8f58a1d31d9439350e1884220944149075108a15541924105820a068283ec427008a3c743da909a9c2300b47084dc388b2370a2dcc0630b721062708cf6120f9320664092a08f63011483f87b11b8136de321912895db115c817857f21c1280e1198aec8b07199422c8dc904fe40dc2c14807845e36da1dac9f314060a844fd41a7860a069c1da41b1836240aa170c68f05c2201c35c4e098362)) (q (ReplayFast.packedGroup 6 0x108c69847ffa44233b23ccc45108921b9430483cb0bce039c2278019218e1e6444e87ff0382054a3ffc3cb01ce114422486e50c12179c8638799113a275a372c3cb0bce039c22780190b4a0af415590c70dca07047cb879992a225c41a291b68dcb275c44e8951123e0d248db40f581ea23722f3c0f511ba358c47687470036003c00a80191d6a358c3a383b102aa07162278019038912760f988d6876336540e488cc85f30e3c186834d07b5039e07388ef1ac61cc447642e7861a0e3c1a683dc83571144227838f0c19039e3878d6305ce06ac17c84f70762039c2f3896f1d0a0fbc27585010a0a26c44cc890b07ee0bf44e391d31c0624ec24e89cc81cf13dc07345e79ac61ccc0d582f909ee0ec474283ef12d613ac2808505135e2654483898905fa474c701893913961276033840b02310ec64d3873313490be617c87330e6a26e217cc9d10e7e26f20d5c70f089e003c00c82f90356141c28084fb121613bc4de8899134e26c42a5896f01d614b40658c768357169417c81ab13310be62d282e70e1e358c39a82f9136a13dc07385050b4a25a428084f7001e006407584f713422414065899107de13ac4d683b11efa102c63743b1801e005410380811bf10be66b18735001e006417c85070a0213ec4818899133e259c0758399819631e217ccd630e6a0b9c17c839909a6267a1ccc2e70e1e13dc073850509ee2594007801503c607844a28933057a01f410d42f99ac61cd41738e8507ee0be44c740e788a2113c00780190a0a1a9474c86e5071e0d342be80e71c010be674283f70d26141444c84eb11fa258c4c680cb05f2214425d42f99d0a0fdc3cc87d303c62c945528943065e068c88c42e78e1e03d47428d63130213dc4be85a50a02260c1fb897a81eb3a146b183a301ea1c3c39b898113aa140427b85a51332269c1fb89c681eb03d447741ab9132271c74283f7134e1a8c70e908c81eb358c3a78987035603d460f91d5246e19ec70e83b081eb06ac4c38e8509ee169417c85011afa0d04275839f0c5648dc5f2872b0cf61b1c36f85250a0a38741cc892307020b9c49989a311fe03d44ce42e787ee24dc4e08905135a03d618081f101ea102c17343999262262c4c888fd131a25d44c9830103e21a5407a849d06fa42d217cc5a51ac61d34742898924fd06ae4c38e8503560be427b85e7073214042d283408733358c3a68e8509d62f948c686c70a0a14042d2860f07322654498898b132226343138695093a15e44c943998ffe0fdc4ac8937120a0e644d647ff92aa24cc47f899d07330a5c03380f50731179e74291d30a020d048c6867b1c390d064cd89c907ee26a217ccd630e9e3a141f983ef183e255c4fc837f13560ec48e988991c3a38c44da89670d4626dc17c899f03e60fdc4c78507120603d486941ab930e358c3a781ab12ae24941a083b1876216944da43b1926a22640f0896686830dfc6b1874f1d0a0fcc1f791d31132387471889b512ce1a8c4db82f9133e07cc1fb898f0a0e1ffc48141ab930e0e8c74283f307de06ac280924704520d042d282ab09ee0ec444c8e310a0a249c2f38cf706e624a41fb90c11352158c6fe492983c6258a493c9a112b2249c4e08969120a0dfc0f982f90fff38dc07987fe876306ac9238229130e169415583410a020e8c7428449001e00541f78505113213dc04083b10bce33dc1b9892907ee438c4d490e71bf924a649881dd12c50ec649b81dd12d106ae4c38d630e9a0fcc1f88e0b12ba24a427b837f134a4a2c4e191d30d4224e42828df1060207bc14b890712ee06ac19a8ae707614a2e6b1874d1d0a0fdc93fc5011329491e4c3850111be13dc74288d511c20fdc47385fb2305248e49383f7124520e618183f307de2b9c41c81ef11d238c4469520d86ae22728c6c3a123193ebe1fb89b49313270c1fb89a4930f3ebc6b14981983e26244c38735130147de34f8f3aa3ab47544e88757137947563a6874f13713b463558f3a937726ec768510d80562d7a4ecc44f00320544886814c93ab27543a4873d13b146ae8d88dfc93af113c00c81509377275c4df873d1375275e3aa874313ad169e35785a6a3070fcc1f686a10b4d460634f86d30e0545fe351879aa2bf11441c8928aa28705940b383dd22860e3c8c2514d8892003c0495119857a0f7a886c5451bf943a61b1844f00320d3c0a84ac5958a347a7d6c44924c2140424a4ce987e60fbc7d64bdf99d208f45ef508d9276271c0f0896e9e4b0fb41f14c2d9e4a30b26f9c0151be541ce35484c89afb0fcc1f786291af940168c081dd03be25a27dac1f10fd5307e60f89d90e8626f260fc74f0e6e26fa4eac9d70e6e275259ecb3d04ea09a460f4faf8e9223b20e2c1c502993eb631385ba9bbf0bac6ef4f7d87e60fbc4e08e31126d3cee3698e989dbf11445918315077a18ea75ec4410a0601ea2d2c3f307da1a842d24e958a0e01ea742c3ed1a1d393611a8b5e9c97341c2ae8c909bb7376c4754e359c6a26ec4de8745137138d671a89d10ea2275271ac74b0e8e273a70cc98f13321d2c4ca4e0b9c161d043a689d89c17274c39b89d09bb723b43a288ee9b5708bc01682671ee5366e23881f49b2b006c007801500323ad22a9c44f0aa5362e32481008b873664417927e83f707ec2e1461391d2184c4784d858892003c04a80931f76) (ReplayFast.packedGroup 6 0x30d403e828f0f9e18ec46b8619040a3482147c8e90e1e0fc400a83ef119e154c07f88e3081614dc69b411b822a1b2406e872f07e60fbc718801b001e005400c877b0efa046c61a807d11d223b475a868b0d6e2294723838d051e233c3e788d6836711240078093197e207a08dc0dd0efa1dec18a81150d921cbc1f983ef1c6207741f6801b001e005400c844100f2019447488ed1d6a232c18586bd114a22bc7238797071a0a3c46788d7072619cc471852d023645240d181b311b60f641a888cc851f1864820411581ba23f43cc80dd03ba045447887630ece0a3c16a807911ba037439783ed0036003c00a801907de237c4768eb511ae0c1434581af036a0dfc71986b9119e23341d488a5102a04fc8ac88da80f30fb41f7807885ab006c0078015003223fa03cc079088104563cc88f101ba0fb41f787630ece0a3c481844100f2019400d800f002a006447688dd1d6a235c465830522521af4197833f115e23643cb830f05aa02f408a4903851e03743b1800f002a30d403e88ed11ba235c894832f06860cfc46692df11b11e660ee8015015607dc3cc88f091ff237475a81b7119523f63b488f091ef0e1c46a489fa45e0a22428c0f507e20fbc08384df0aca488a402c44907de107c24a90e28aeb0fb41f78804855b15d493041dd83ba23bc06e87eb055a206e3ff8c34855b077447780dd0fd61ffc82381dd07de0fcc71888ef01ba1fac475845108920fb4007881b055a235404a86090bca347c60590c10169206e47488eb08a20fb400783ef11ae18d430a8d211aa6206c05a8c0d1f760f8c6b785e111cd1fae22483ed001e00541f786630cce0ad415d80ab11aa025456283e32052239c05a8a8083bb23bc06e81dd11da07bc61a86671f5907be007801503dd077647781dd01ba234c14886b50d160f4c3c487810ade07c461a80650fd50f4e469829107e60fbc32e86670b7630d447480651f69077606e83d303ba23b21e9c00f002a1dec7d68c3503df3a5403f41dd81ba0f4c1e6872f11a60a443459167114a391c0ee82bd055e23ac46b81ef1cc21fac47880650ed6498461a41dd91a623540ee81df11b23f8447341f187e60fbc0f781f111ae35fc474484f867e0cd44af480588821ffe2b792608fc7108c71f4799873e4b220d5c39503551d1e01390ba85cb1cd4172410ba08e042a25dc68f09751a7634e922c8dcb095489f46a586863822155c74105551a8e0f48fa08c1b00b41fd438d8e6a0e322f3c36f14bd0d7618c835c8a9b00ec90c44db8eee4af2269c69f15510f6e21d8ed885170e5414540dd8dce0372060c7e3018103be23880ee877b0e8c91542cb887a3e8a155c63d16a1044e0d18112852711cc26d42059036354a0e2c3f307de38c2073c8ef01bb358c16580dd0036003c00a801911da1d1c75a40dd81ba140c07388f101ea08140e280dd1646123c1f6800f002a0fbc70340dd81ba08166b182cb1bb5037607a81c501ba0c542a640dd859603d40e282b911a6237c67483951d0a006c00a8293062e13b41de8e49040a0a4417a80fb11da1a2c27c82ab07b61c3406e43db8fd6108c47188cf1c5e2382149cce911da1a2c18483db03de134c72483df061a232c6f386bb0526229c400832f11b223544888363018e2332269c2911bce232a1edc68b07b60a4415b88f712b607c46f343db86121a2c72483df061a0cbc1ed895311ee1aec0ee88a7127a20041b18911018e24521edce4905d60e5496442cb9d0a0b2c27b83bf8b4a14041734399a00a24dc49781e312590b9e47388df07ee2382165c0f509a6358c17382cb1c32071407a831901ce21441ae839507ba317c8c18e851ac626243a58faf133d0b2e28384fb1ac60b9c165889912ce1d2c4b542cb8596071407a83191ac6039c1738851072a0f74197800f003203ac1df899f0732240a1dfc6970e9626944838b250196201442784ef097626ba173c0f5038a039c6b1844f001e006417383bf05960f6c4df8a7b0a0e13ec48684ef135203ac065854b18b6156c63b43db8632392459188df072a0fb4007801507de141c03d88c7088219ec32f8726877f03d418c81c50b4a039c30683bf07b6039c2f3460d9646179e44c8970877f226449742e781ea0c640e285a5083e0efc1738b2307b6234a173c5a501ea07140738e8508a2113c1a089710d460b9c30643db81ea071472482bd11ce077c46a43bf883e03d418c81c50b4a039c74283bf09660fdc1a08e4916460af449b81dd12950efe07a81c501ce0efc165841f0b4a0c6474286a30682392459182bd200a24ca1dfc8c701e90aae0f781f112b5071607a81c505550ae607388f0838b07240e242ab8bce039c22783f107de0aac178839507260e3c0d583bf137e25e4495854f0d4a137c4b889b30672494a155c2b90bce0c641ed90e90bce0ae46bd85a505563a1400a86e502aa071c0e0835f02da02a41c38949127e252c47a89210d2e03cc8bf894501960fdc1f683ef150200b404787a5105e424460a90a518d91b9607385e70572169415586e511320de2372cd7b00320e1c8d5895085733a146b183ed001e00541f783cb0dca1e646bd914d1f760ae40e3926100f61ffc2208e188f33358c07386e510a20f042f3889f0dca179c228844907de1e6415786351c06180c3cc83cb04c121464e9874b137d1ffe3ff86e9175e))) (q (q (ReplayFast.packedGroup 6 0x4543bc87630ef6460c75a88f111ba239c3498123118a21dc736860f034e0d0c19a82f11199069e09188c310be2ca2091c38d03de455208ac0f501ba01e446988ef055a235c397811b0036003c00a801911da0c2434586b9114e22bc458885f10d6208409188dd022a23341a181a7119e0e740d88eb51cea1e0c0da86ef0ac21b1c292872c83630d0c397868b0d72229c42f876711e20e0c59081b111c213e4465411580f2234c06e811b01ea23bc15688d70246237439788ed0d160c2435c88a51c8e077400a811511ca1d9c47886c907061c4c30782b9066a0bc646d813f01520a2215cc8e50ece23c439782b8822b01e446980dd023603d447782ad11ae048c46e829d11aa1cbc476868b06121ae4453885f03ba155473a878305e248342aa88dd11da236c366837d1b1240ac08a8fc111c2068c16a82eb1de50bc61978335113a236a091c72f11da23bc345807911a60c2435c88a51c8e03d40ee801b001e005400c87690efa23c475a838d119e041c8a488db0246235415c8349065e0d144668b27061a236215cc68b06121ae4453885f1659048e224800f02450ab6397801b001e005400c829711ba1da43be877b11e23ad4476838b06121a2c35c88a51c8e0e348a981ef820e233a091c34f027e48f208dc0f501ce198461a40dd81ea077447780dd186a19841f68cdb197616541f188e6820f1494296810711c503d60918c35023603d403c800f002a01fc03d81ef0a91048e08d87ff01e9046e08d8123069a0064227835f02a1048e08d830d03ba0bc415c82ad02450ae670b82b885e3046c18681dd07be0f64178807306fd048e03c811b186a003c00a807b024601ca18dc07911a50a3e0168fa682370c6c47780dd02360dec03c828f001e005440d807b062e0d1c0ee853707b20e44561453786c614da1bdc079001e005440d807b068e1124049812f1fd623321a3c3ed001e00541f782ad1859046e2c4811b03ba11241f6800f07de14dc11483470126154c65d837b0ffe38cc3c8455383ba2f6a1a3c3470a6e07742c481551e4a47b45ed822900f207741f68cbb001e0054016808f0f5220a4306841f00fe201229bc45108921824792437b9ac638d44ec82b8868f046c0ee83471ac60ae41bd89d91c690d1e0ee8caf06fe14dc47788d9068e23322a4c5030f1114de0ee8caf07de323440f82ef22be33746ff881f072a182a1bfc0790892003c00a807b0aea125461a437b9ac603d47228e34863701e446988d903c2239a166c531119d07fe228800f002a00641f7854903fe18ca147c8d311d60a8446e411b91de01e406e87ff03de30d208ac015113d01e608d81150bbe23bc03c81dd059a098c14742cd823604542ef81dd0892003c12d809482371864166811b06e604542ef86a4859b01e447781150bbe0774339828f91d6179446a428587e60fb42d3411b861e1a5a08ac07908a211241bd8603059a04541878fe0822b112403c845106f623bc06e86190c0616943c082cd113a18ec16681dd195e23bc03c845108920dec30185a5022a186408d80dd0f020e7c30482290b121cbc0fb83f307da003c1f88015050a3ac429b88510e321a1c10d90630d5a019420f837f051e487c67342cd823601e447780dd0c321144224837b0c0616943c0839f0c121cbc0fb81dd002a0cbc1428eb110a21c6418d82cd0a6e23b446c88cb163e2332166c3f307e20b3218dd20d04320da408a832f01ba1cbc1f983f106361a1c10d86ad00ca0a3c46d837d1ae10a3e47d8961130a25fc147897c86f71864224800f0c621a5c18786a5012a154c1bd46a583ba19cc12e816906e9154e0aa80790c321a5c187855303ba23741f683ef11d6235446c829f03c6331c65e8bdd186e333a34bc11b03ee077410c46738892003c1ab809304b918c60ee825b0c6118ee42789728c63112400780950c2a235230cc11b03ee07747b8461599ee08fc575460b8c2623aa29bc1f7002a14da2a9c8ef01ba01e43ff45378f9e0a121bfc9cf135e241c4b5828f13490d463189084823701e4228811b0c6e07ec47788f111ae23ac47487331cc2231443b88a922d6239c2d288ed210a2364357880e82370d441ca80f50e3e046c46b435180f2077447780dd06a21dac3b2837e881709a413a8c2086ff037439780150036003c00c88d711d63ad4476868b081607ec1bf88e90a4a18540f986b7114a229c457887310be21ac2d886750a6e4894375453781ba1cbc2af440b88a20fcc1f781c486ff1a2c06e872f07da1cb40fd88e90d6e2294439916b23c2239a0fdc3f307de07ea0e2ce310c69046e46e807911d60a6c0ee81c502350d4646b88dd00f223ac14d81dd08a2071431a811b91d2185466b407991de037403c856f02350a3e0658be28237112403c8493087e077410d410787e20fbc08384de822b1a5c345896c80f30374397801b001e005400c81150e1e046c1478079034615cc3c184fb09de3ad447088e30a5a0b94434856080f30a3c03c811b022a1c3c06e844f0036003c00a801906a21e0c75a82d509de238c2a5852d19410d4608a811b11ba0e0c147807911960fb41f7844100ca037439781dd08a211243bc84e909ea23b447188e10d1645943528be3114a233405e80cb1c8e236481a9239228e183c305866c851f04541f983ef1c621c3c22883ed001e00541f788e911be) (ReplayFast.packedGroup 6 0x71c4a5811b07020ee20e3c33b0c2a25ac2f189688237250409f892081ff25b419d894e81b7041c6b1811701ce01cc1f983ef0eda1d740d3811b1c62071c03c8073089e0fc400a80dd027e07542a780db01fe23b447888cf11c2077447140dd8036003c00a80191d6a23b447888db01ba46e446c41c780e60db4379411b838e069c083811b00e61aac6b1875d0eda0fcc1f881c922c21a1c1c386c7129e24b44a88949129606c48b4411b838e01cc1f983ed02360e620eec30505c107261f992d6838f01cc073836f1c190716070879a83630e0c4528e4701ba1c52083c0790362237408388e4836301cc34f8122824f0dbc70a41178362045c091c12311c9045e03983f307e2358c37b81b100e60fcc1f881170db21a1a08bcd63022e01cc093876d11d9049e09381a70356070646a829f11d506ae65788d50666236a093cd63035601ca08bc1b100e6045c6b181270362045c6b181c100e6071446a81b1022e358c03c86b500e63cec7068786838b07145e48caf22c2094464541c5845e2f2c8b082471959045e35a8116838301cc073807905aa036c72f88e511ba1cbc0398305035e238446c9099119e1a3c453813f1002236c19882d1017a05cc1b786ff11ed06c6039869f036223b44728d6300f21d5446e41b181ce06c403981b38d5623620d8c0730dfa05cc34f88ed017a01cc37d86fd0e5e1a9c3448079210a0bfc453880104c60b440d8894b0676260a0d8c1e311a9069e03c88dc822f01e40398f3b1375039e073801b0032003c00a8eb5022e048c6b18073024f0fcc1f886f6824701e446e80730e8603d208bc07911ba01cc37e869f1ac6041e3aa88ec81cf01cc2278b1480f3039c03c807307e60fc447086a90d0e113c00c8e8681eb3cec47840e780e6003c00a801906ce03d40938123020e136c0738d85022e15f485683dd01d60c5403d84f5235a30d2083c10711c9048e083812300e5049e08380f500e60d9c1ef81238eee239208bc367089e0e3c1c99184820f049c083811701ea01cc0918e0f0d521e6c0d38771036223b405e88cb11b2236c46a830b066e216a0d8c07306ce478a0d3c6a90f36113c6b191430e760c64476410780e601e4083411780e601e408b810791c2036e06d8106822f01cc07a8367034e049c08b8d630e7e23aa08bc07306ce03d40d3812700f21dc408b82af11c2232c47580dd11da235c707830b0c2e1a4446c411780e60d9c08b81aba2c2098a0d3c7752231049e039836700f223c43b086d31e36238208bc449225a045a091c07911c1045e03c807311c2041e354879a81eb03d40e081c7034601cc1b3815500f223841d888cb119e23ac70786a90f3603cc46c80bd05fa045c3e988b1020e1cbc39f8f1b0da623c2083c0731ac642143b888ec81eb07040e4807306ce055403c844f0eea23841d888cf1e36383c36c86d311b2385446d88f10a9e2354298833719e9039e039877706ce072426d8d8502e5035e1f983ef03fe16ea03cc07900e60fcc00d800f07e2005400c80e71ac603d4369828b01ae3ad408388eb0ea21a1c34f88ec820f183c03986d307e60fc4313868711d21a9c34f86ab11ce23b446c8e6d115a146a06bc07301ea035c467854311c603e41ca80e720461494369807907e60fc4343869f10a623b207ac0e71ac601cc478810711d61ce407a410780e60fcc1f6810702371a9c96a41078966039c08388e51d0a01e410383ed001e00541f782e7091e3af208ac3bf1d09041e6b180730e7603d626988ec81cf01e4039801b001e005400c87750ec21ddc3b888eb11e23ad447683090d1e037430b88bf11ae236c1c88e9a81bb041c1664079896601cc1f983ed0036003c00a801911a601e414581fb11e20374475861301ce1cbc3bb87711d6a23b434786b7114a21cc72380f511ce1a9c8b0859e81eb07ec4748073051623c400a81f91aea235c17182b307220a3438b81070151039e0398d630e7237dc47640dd80e60a2c47882bf0eea3be406e8d631d0a23b4173873b11ca123c337407991a601cc1f983ef01ce38c43ba8ef91dbe358c47680f500f23cea07ac8f1224e1cec7158df311c9039e46981ff22be039c18a807308a20fcc00a83ef0ec2408c1f090071c560712073c45107e60fbc15f82b3038903762fc866a80f301cc35586a7057e0fcc1f78e3105163884818860f065e32fc1b38365229e0e1c4a6893f127a244c4a582ff03e61a744018d7480e703d403c80dd001e005403f80730b1210fc20f863d07da0fbc6a28d0f1a5e00cc8eb407380f2003c00a80dd00f601fc27e88e1063623bc34a8079001e005406e807b024e039c397811500e6069c35b88a5114e21cc42f88e701ea01e406e800f002a01ec03f85030a0e039c3c18ce9026a10fc477872f083e07741f68d451946334c68788dd11d207c40ef83a91aea3b341dd411591de1a5403c800f002a037403d807f025e04e409a850709fa07743598115023606ac0d9812307b1069e03c800f002a037403d807f0a0e23b2091cfeb200a0d8c45b411b930607844b0411580f2003c00a80dd00fe01ec28384fd0d66140c21f88ef01ce1cbc07a81dd07e60fc41d183010f0637c4343863b0d8e1c6433685df0dda22f445486b9138a07844b640dd81ce046c06e80f500f2077400d800f002a006439788d311de0ab446b8d7d11d2)) (q (ReplayFast.packedGroup 6 0x118407fcbad2572334c677802501fe08fc3cf87e103ce07942c482cf080e31e219ec29915c10cce1868333180211846878d6119a610f47838efb0c9231e42c4802f25421fec3c982070f723abc44d8c4a86672eb46b08cd3063719240d8430d99460c3418d8c01084211841288c4b00a24a9417f8d56866300d489c431b87ea11e4220821b08424ae451243118a9a3aec188915c861b3584210830d2152334a186c8430fde4a8466940f781ee1e2a185c891054d0c2632c830883930724741430984aa1be4812400f801e17ca182c00f0c49040e00781028603003c6e542ff801e3dfa178c00f0c5d0b9e00786d685c7003c7c842e1801e36f216fc00f08a9034e00780d2803b003c00e42d79ec2209216ac2331a710b468818a34859b01440e042ad8c920ab20fdc42123460a2c41581fa857f094c0b48360857315e483742af9f8640048c942ad84da409a146c557105a221c242428b884211948d185950066438431e91cc850b425c798426388ca108401990f5239a0fec14c8e4084a3003c64c84611b96050474b4247908608063f792a083ff192c374913d010907ee9618cf483f320c42d6883483e300944218841108a209c3d0886f07f107be11981c083c708cc3c641dd884a3d8442041c988a634720e3c3ab15b107161fd85c3104903ce2e48e510fc21fbc2f6885503d5027e022846b004a443c7bd8483204e082c1088843108239443f78d99013e03cc1c487bd046e172482685eb0bd21b34349858d10c20fa400384a71fa9070613a8a431a7106ce37a8f3e836309a4107822b190106ae0af9172834f0dac8ae41a19e163bea07dc0b700763a740a68fbf0342491407d8f6f06aa0392068c7370e7a2a5a067c5c70c860b5a001c0d10006033a091d0012589046e0ab855923d1045e6ef91c4822b003c1cf8200820f003c759929d0e5103fe2128db881eb1b0c77340e788ae10e474740dd841e336206dc4332161035e1078cba819b11941928ff7081d025666986431ac101ee6698d610c86357a03cc10d213d01ce136801b805a3dca00cc05104923daa007c00f00f2006c47080730d523cec0d380191506358a03cc4f70229006e2598e850036003c03c850500f60b9a03cc01b001e01e4275809500f612cc0d380191d0a358c473834107ee1cf44cb40958032003c03983f107de1b4c716407b834e00646b18a6500e61a9c07a4079803612cc00781150a19006e0d3800f0a0213a4281801b06060c14484401b80e601e400d86a711cd006e0d3801b0032358c03983f307da01ec39e92d5138901ee0398f3b101e272203cc01b001e01cc03c807b019a032c47985e703c623d203dc079017a01cc03d896d12121aac064891d06da0b7203dc1a70032358c39e80950032358c0d3873d00f5025603988f91da2243203dc01900e6032447888cd11b21b4c24d407980e601e4476807b03663cea03dc0191ac6069c39e88f080f323b434c81a70036003c03986bb114e200442681e30d360cf425d89190bce251a00dc0191ac601e403988dd11d6006c3a991f711d9006e00c8d6300f22374475874111e10066007807307e60fc439787730ebe069c00c85ab00360c1403d86ab11d623c4309838322c21a1c3638713118a22a496081aa80f7003c039875f11e2006c00c85ab034e003c039875f0ee61cbc1c1807b0382039c36788eb11b2184c1a8407b80361cbc03d88d92562069c1c1801b060a00642d5800f00e61d7c3b9872f11d6184c46d8713210a0ecc33a88a5067621cc46a85b122ea127203dc1a70706006c39788d9060a0cc41d9401b801e01cc3b788ec8033003c039875f0ee6035c47440158da61a7c797400f80e6003c22480db012a024c1b78079089e006c1f8801500320fbc46e8eb5020e01ec2fe8b2f024e23b4397875d01fe236406e90850db204fc8ba88a516d6233c2a788d70e1a23848b6883911c6232c2788d7881ff036c083807b00e611240078093012a049c3ae88f100f223741b78b2f11da1cbc2fe801b0032005475a86ab1cbe071438588cb11c21b1c0d8916480f7006c00c800f002a3ad42248095012601cc93080ff11b2397c48d807b186903fe03c88dd11d61d5c6b18073001e112404a809306de03fc08b869f023503fe039800f08920254049836f01ce0cc407f8cec823701e446e807307e60fc4657868706621b6446d410780f22374039800f0892036c04a809306de0a447dd811b218e1c24382869f165e236439788f116261c2c93088eb0706236c363810681b701e403983f307e2036c14888dd02361a7c0918d630eda1d6c93088eb11e20e0c34391610dee1b1c36c88db020e431446c41ab850a239a08dc01b0032003c00a8eb500f22374148807307e60fb447687551ac6045c46c86ab1e761e1c331859f11ce1fac34683d2822f01e446e88ed060a1d5484288b11042360441188cf11b604fc46681b5067a0b7a083c331104633b467b881d0c82454206dc07901b6237207fc64f22c233da073c07311b623ac8ba829b11ad036e0838d6300e6458403980e701b60dbc13140db820e358c06d807307e60fc40e086f722c203fc3558b13035503fe06d81c107e2041c6b1807307e61bdc6579161022e068c0738ce301fe1a7c8c18b13038e250207fc1c107e201e46b1807307e61bdc6578ce322c21e1c79d86a701fe) (ReplayFast.packedGroup 6 0x84c421865103be328c8c380ff1ac1077e1098e8b1895074e2328085084200b41208d8a810b021466941c5901a20bc308409fa0f249ac93686cb0b1a164c92f929e810b021489887ad0f264a8404f8d6082531fbc4034085805e2fb42048085013e00bc0948c0d0c9238a48cc8b7a8253027c0178bc115b6303204fc09f1a1d043e32591fa813f028404f8cd301e6312c21e8039227103fe6258d57252a358a079cf451759027e050809f19a5030e32580b38aae2d7a050c02f1801027e7a19130805f00bc2108d0f010e10240178085084a33c45d6402f805e021c20480851d22312a017c087081200bc042407984e633da017c161005e3ddc6f480510252027c0508d651a2231ec03c80b3175d01e6028846507ce07c487684830902359c2e1855507ae1e7403c81d681670afc0f740a1813e05840178f7701420cc45d740a182c200bc7bb809f1bd234440948c7b0062183c028846507ce02840f884810aaa3ba4413906101860fea04fc09f034603cc40880b281e70abc0b08de91a41027e0b0802f1bd204a404f80f323460a2c9618bab057e07ea079c1611bd2343a059d1a3104a4b0c07f409f80a211941f3802518f2027c0f891a30902209c1a3409f804a1194087809f04ca192c68a83d71192081c578817503a500be6699141005e058405980f31cca08a41668cdc81ff366441780f881e701441568d60816702cc01780f319ae32dc0e2802702523174028846507ce07c424185c30f3a01b40ef81c081e74624059c0b3171e36a466a40b3805e014405982ad1ac902ce0288da9055a2ee2017c0f3005e03fc66d803d08be019405940ff81e61f7c01740f3805e462466a802f0c1e0144094846507ce118417f8cd1196e317401381f12586120483083fb01860d3a017c02f19e22ebc678803d08be02ce1a880fe805f00bc2308d5e805f320c5c78465050a320c5d78651005e173c5dd402f8c7a320c1a58baf0ba607cc018802f0c0e162416b83fa805f08a40f9860f00622e440178f3101e60b3c05987b30f6a174413187e11066165c15c81e481874a3406183558f3a1d1a017c3e700a200bc798435182de118a017c7b3000f00bc003434b8136089c5ce4343943246920f9c1291705061640c8c4a81f33f5c6d1906f214a0e240f980f9030a215c3ea40a187ce012c0948c7b03e20c94013834301420d2a1a1c3e7009604a463d81f1064a009c114825319ee0b3c3ca80070686371a1a7c02700960f9c1a5d06107f6001c1a1c7b31062210c94991ee8663417c6af4227a31230ca094c087081200ec198841f010a05ac1a181291d1a245c0418f0d00ae414411382188687107c23c8409107a36c2198c3311a1e021c2048de501090cc623c83310696349c6258343044e0d2c6af882b19dd0d0e1a583431abd0d2e198808708121184642808486630d2c23c84090662357a1a6d14118950d2e20480871cfa02121a4c51d05bd0d1e2aa8ee8868b344c4158cf28687450466943338a3a176c16f40f381e63cc2183c47d18a508063c98dcf108e21fc8c9926b083e3f7a0f7c1ef19ed07fe10087b2838b00cc21081c503fd08960f98d871c0a16c20ffc465084200cc8e641e7861a337c1d68cae832b1fd477740cd804a012c2128465201a03341928111108621044228333104e20bc3d08e5b20c2412c036859710f505ee18d8d20821f29546d14085821e021460040f38456099c51b87b281df05a467b4085810a328c0778d5f02f6343c22f8a1319a63774114825319de400c63c802f087a160477d82e10b12355c07987b3252105ee2108b95102205ec6b0863d0c9608dc02884210fda0a2c0fd92a5248209946688d5d04a6081c1a5417b88ca108491a40ef810a312c23c8d271a1e37749519047243502162328ca31abe2eb4212804b03fe312c0bd92a5010a464c24081951aae18f46b085551ac603bc2298f1303ce34720ffcbad1abe00945aa8cd30096109423283e7194611e40388d6104fe08dc2e483311a1e37741298cef03fe358c32e9011058e081c03691cb0f3e1e843f78fd501e6211411284a70b1a164c8c3830686630fd42ca83e3088229ca0f3c4cb02ea412c71d8fd682f7109402892a5004a119442088451b3220bc3d08da3223a05ec8d9904b20fe07cc108881310fa21742678677094640b42d841dd82224a5a0d6cd6500e23132087c1e718ea079c60082910bbe328c12b84610662183c2e986591e4e16241a081ad1a1e2eb462580251cca3f6c21281e903ba05546ab8cef0ab243948cf929702fa121c108820b0f6e043c3ed81bd075a0e9c44a8652835b10845d68c4b06863f8c42581ad06490d0623082571ea90cc612b847906620d046878d61175a312c02581e903de33ba1a1cbad009621143d08d9f225631e21a0c0711bba344a198c257194611e41fa84210662312c6b08bad088201449528033066647bc192863d1fea170c2aa879d104a41fc84f906107f6077c08681b70966162457985110ee21812199c02700961084232884310822114413882f0f4241841fd904b213e367c2cb9258866310841f3847900e22ec47dd804b001200ec63e81f1230e39e46ad430d87523b4a0f3c30d06663004651846103ce0cc412c8b7c86631184687843d1e0e00d46698cef18f20cc459c81591896355c2ac846c83cf343c01e91af1a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x180c20183ff00121aa420c80498b6a3d2a023cd4500ee2eb406a846718020d4403b8047009201bc05980450056343c95c8cd3043623447c980c118f102ce20f802b0ba6343c22e8f93016631e4677823509820b3c3d687a905721f943e280ff03c901be0228f5119a601147a892a50092119c0d285550aae1964022802b0ba6343c6518d6308ba0f5c3728f93085e499467780f918f21bec12584c1059e3e7c7c082dd1b3a084410581810b522caa024c045084e08ac7a88cd2808f0354600835100ee174c0238c4b0092107c87982091a1d0126625804908ce00ac2e992b919a6343c120810108ba3d5c3288d8d1ac61624843842f0dea43cc79b4049a23e312a023cc4b06a2300406a822b00ee017c213846700564ae46699131048201bc7a88e3d0f5a395c84180470ffa1f942ac81e505fa032c25e87cb0f9a012440080ab0d3609941d282a281ab30041a8817f1aae088421380d4844301147a8822101ab035468741a58cb211ac01590a31cae210442281a50452092c6cc87a1114641fc13282070582328c1e58cee8443026c2ee8cd282ff01dc1a88c0104a2312c6ab903704ca0884630817e8443155417b92b919a608846b142f78e3a2bf20bfcc4b02fe40da128c6590456343c22e8c4b1aae09fc18088a10a8e3f92115d11f0bb908863288dd681ff019c07f83fe82ff099401582351832395c0bf87ac84133d5c0edc45d0572148c79b41d58c5202aa0bfc4431e2d0356739842f00122ce2059c45d04aa0c247938fb70b36167425f8b3f01a901de6a280b304a201da0bcc4371f3501de059834706c601dc0ce80ad1f8e099482381d506f62fcc89887ad0ffa48c494a8d3e80ef0d7c1b180b31d16014c2e9835106fa355c60084670ab244c412080770f5a1e943d587a70f5e107c3f2879310761f6c42184170b7243cc87d84cb09ba18f43288d6303b63b2411582f51fd631e417b8179088a088c132829b1a5622820bcc24100660f94307883f015614ec29c85d104ca05e40bf87130442230c46288170f820c9c104924a86fb411c669437ba08e33121b1c0b31d16328a059cd450166312a13ecd9906f902ce1a8827d0ba602cc23090b90a26417c02c82ff19a6355c0be855906f6428c20f841709960d8c43387bb06fb099c845437b84fa02cc23082ff06a2355c2e990b90a260164420883b06c6132c1b6c437082d0d8e235817d0ab214ea181c24116bd02ce0598c4a8377016494740b386a23f1c0dd835f04fa11ac1a880590166174c6008d5702fa156403b841f2222105c2da84cb09ae0c0c0aa83631fd50c0e016846b209247a43d2863d1b3220ec84590f90a7d01de03b8e590482334a0ddc3511f8e0d7c13e85df0c1e30040168d5719de092c260817d0ab23dac0ad8b5f0f561f6c1a581bb037a3a9c32983a7060645144494363806e04bc05b832b1fe109f60598ca2845700dc16b41d5846a08ac5e941b384ce05f489a40b39b523514600835106be312c016805908d63f1c21b9077082e137426b81b303aa08d46698d630166355a0eac059086e105c26e84cb026a3f1c2e986591dfa3c3410b889704f20f0413e818b0c6e0754114870f0736155484e81530f4a144c41d85391aad0d7e1af8d0e836716e432a85731cf606cc93240b38ca202ca1b0c2410ca22d7a1afc35108ba46d42e982b886a30d1c697434f88623c6445d85b91b6503fe25980fe84fb09f41e082c483f347840fc872916910d2e2ad921286930094060c20f21fa1e3c06087b4868f00bc6a243398192437a198c45d0571030606092ba864b1a0c33d84c885af02dc00e42cda50e18d215ccfb905bd0abe2b78e5c855b2e4c657428b875e288a139c27314610a1635482e70e0d09ce50f83391441098e01e91ae84272e9c1078ccc83f700bc62341f985de37fc71141f388c22df20f8cdab171507be66986511ac507266ab81c91ac5077e65d847d184d074e1178ee28267411c62540f9a4ea31e207bd22f015503ce6d58cda819b365c39084d08143175c1a4408b9f6e0ffa042c5890c1901ae09a8f40805f00bc050404b8c8a2a1a017c085005e108405a802d08ca11e41f3808b00d603cc02581f90fc60334907840d0f4e209c2ac90df0c1a3c7c2cb80f70f3903ce017808b013e021423c802f084202d403588b900ee1e9c4218325230e15745d58baf17623a845d9408b99460214045802e813f08d484e408b884202d404d80f2805f08d4015808b0f4a36640428d0f0266368c13280f92522014404d81a3005e119423c83e7081219e46ab8039087a027c6af8b390382358204fc43d1aae00ac04587a50f4e210c3d68e670bbe043c2c08d631d06358493585891cc6027c2628c78826700ac07c808501161e9c42187a5105e119423c81851896109424190db00d6395c8c3863d0b5635842ae8d5704fe18e438e8d6281f3021411a8ca301e600ac04587ad0fca03e45d6843d026a3c3401c813303a6230467741d3887a3bf48848207249631e2079c02b030a312c7348d57046a012c21284650116395c7a781010f4a155c103882f1ac6412c2d0852701e635820e2c25520b903e621280f882bb104431a40ff859e057400140f9805611940458e5702021e942e18d99105e3f5c852852f01f103ce1f381c4810b334c05080f3010a074c2328421005a44c412087a70202) (q (ReplayFast.packedGroup 6 0xa361c480d781ae3124146800d058e035c6ad864504da0a24528428d801a0b1c1b080d71ab619141468cb9184a11a40178485198621149658b8d084e011478e81c081af035c1c6864508ce155c1c7438d858e0e3461141958b9a09d40ca82d4871b0b1c1b080d70c8a119c2ab848510861fbc73b837b85aa32ba06bc361058e003462a8cd70ca2119c73b80d719e50c0e015830286c30b1c006837b06c2356c624838d1ba62ffa1c6c0330c8a0a347268bd886c3155c23382c706f60d84322838d1846414c5df438d86f60b1c1b0864508ce155c1c6838f848e12121c6c37b00660b1c1b086450aae39345eb4361801a313c60680330aae0d8466b437b858e00341bd8d1b1a26191424288430f4e0e3465c913117d50e361bd800d1a26191468d8485108e223c163800d167a415a163ceb7058d0e2e7218c18871300346a942c7858e35121c2c7f50c3d0b1e0068385058e30241c18c0c870b003416383851ad634342508c48870b35841c1c64523b10b1e39792290e4a386c8ab867b04a23874163437f8bba30021afc35f06fe33321c0d2b914590dfe3238d52829f058c0a7437b8aae3432193cfa906f62c64193437b94d60a5c5284363805e34fa1afc6510c8a33721a3cecf05bd0d06395872505d219ec362433f851e348a19dc15f22850b7600582dc866b1c3c19a42fd8cba498a10fc647043d046617e8118866f2bb488943358e7a0ef2193c29914990c4633e86810e0d0c262b38ff285ef2c0c57a873716010b7625781028423084453c41038206137a160cbf3016a33fa0ecc059086e1f42024c04903b20b046a142cd80b210dc2dc91a884a30944166874d0ea62a5a166ca6d0e8a29ba0c7cec3031e40e43aa8a988583156c64e42ab940e27fc3a789fa851b33442ab8cc884e7321c2ac8cd0828b01840a2426393f6281439e8a0883cb079413187530e822a620b6c16d19d9098e548873d152909465498a910e9229aa03bc5b900ed03e607c8c008497092c55f8ab7052e2aea125c24b05360a64559424b95620a8455c422b968608ac5b28753168d08ae3a6874b0e8a2d12068d1cf01a241b45364227946212e451742218742041a108ca770e6229ea105cac1140d08260cd915a809301246aa41ef83de0cdc85341ef94a60cec53141e594d629b439c8a7083b347cc926404780be011c7cd41c790b2285419a833f14a506961d0839d0c6d060627084f5082d05fe3548df482db49cc5fb41459f3a105a08fcf791a2903fe3608b7116960aac3a28b5280ef477c0308416809347cc654400d801a3512023c4e308390036023846105fe01dc5d683471a5e011c00682630091037663c811119450126023800d0b9e01240b88077257239dc68781ef084e355c233848318f2328c08890b2809311847c685cf04b2174c32c925125021c04024400d868e003469740d784ce0a32060c05f1f3613a420e400d80ee00345d6406f832e1c8c2a8401593ee28040f089f2801b003402380151bba17ec78a4015801a18f407f8077002a343c01284272572030200ac04708c23e34748801502aa01bc6778c7902b2328a037c05f00de3d2c879909309e2138c2a6406f816e00ec7b78a271f6216ba00ac04708c23e3428f800d0caa3a442bb807701fe086c0b692b91ac6355c2ab8ab4801b011c07f806f0ba6118403b800d0b120054353860904520794687401581ba011c2308f8d001a162407f806f002a055403b8f4b0afe035c300809681af11847c6851f0ba6388c31981070c1208a40f282cd01ae13542dc84e909de1e241d18c2f196e11ac02287f681bb03fc02384611f1a174c006858900de147c74880dd0d4e1824114817e81bb011c748805f00ee03fc2308f8d0ba6003410d858900de005428f8f4b0afe43cc8498e230c6a18cc27184f109ba041c277854d1f4a0b7419087610c1208a406e8c9119ca0564632400d808e03fc03780150ba611847c69123001a07647a586fb1a1e00942138cd3041e07bc060d10f189500362e98047224605542308f8d01fe01dc748800d0df6086c1ef8cd3041e358c0f781c719dd00562e9804708c23e3429180ff00ee0304303920b0b121a9c709821b1e9615fc71186350c66099400a8761028a047c0f2907d185608fc611414580be43cc140909309c613c426e831105ea0b7419040c18ba6011c2308f8d0a3e03fc2ef8077045206040d285890436180410485b51e961a2435086af0d5a3aec0f280d7146203040a08145145e28b45058a2104e61d141c240c181ae345c233890f004a30cc65d8c69008a0302104c2cd0b72107c0f282271975079695c8dc4834b060402385d308c23e3428f80ff00ee448c0ec8f4b0df61aac10d81a502c215dc0f2820923e6392c64b420994b228a40f08a8483cb009421392b91896355c8728ca283b316d42c381d90599060602384611f1a03fc03b85d302da0604300800d0df61aac10d81a583de2af2006cf4b0b6a161c00680928303011c2308f8d1d2208a42e9851f01fe448c2c4817f81ba343a0b6c1411119037601284271b8a083c06e8e5b191103fe03b8bad008e11842e9865904ae181c07f811f8ba60ae468740ff88c2174c32c82570c0e1624012842707f620946cc8f8d24161a9c1a08f4b0afe18d413288a3189503561d09022816705b408f406f885e11742e982b91eae) (ReplayFast.packedGroup 6 0xee47e38651048200b45af85571ad1007e00f816d17d9007e6a2816d009a0814017865119fe3f1c1228fcb071e007c72a4245986200ac72a4205861635120b6c16d1a4e351402682051f8e30242ab839c840b05b46938d4522f200bc8a08bbc82db3514693804d005a39540b68fc7068105b6017816c82c716541f18b6682530edc1ba40f98e120cac3814081a0e61aa493c404d809a02046a292cb06c50136026856d01f20202044c385077102066a2804d025200340448cdf02c600e40178f6d026a3f1c21e8bf5188202046a041639eda3f1c017800d1a82337c5fa8d051ba63102044cd45005e02240c1804c811301340948089087a117401c84030b3610a42b681351b2e1c6c37a877f0f0a1b0c1e28ee71e8102260268fc71a8a02241d9408184da19248988dd70f4a081c6cc808100863702044cd45005e04a4006804d1eda02240b18205187611ac01782cb17ce04d42b68101031a42041228cea859700bc6388f6d1826374c63142058c9234f20b1c04d1a8a00bc094800d1eda058c0008c3c825308146a2804d025201347e38d45005e2fcc6a2802f009a3f1c7b68eb9075908160268d4503a300bc0c1cfc7198905b61858c3a82c708146814129805e40f207cc135201502266f6804d878236a4026400184da1734117812924ce1ecc000404d87820b2c026816d181e10dc1e08cdf001a41ac0068d231ae6374c62b404d9802334c1e0816d0ae600340b183c102da3514006836102da0f04687800d1dee35846ab802d0812192423480f9011247a43d687a50ffa223c6cc8cef189637047e8824504da013c02681830a6244cc310861f101615ec43c85b282c70f3c37f87890f0a1afc3618f331dee058a0b6c3a502d9058e0b183ec82db0f040b68d5480e70904039416d87d215cc09a800d02da0f3c0b186ff03a21e1435f86c31e660fb616d837482db0fa4683800d1d1605b45fd8ccd1a5241243d28d991886226c6a443e9816e057c01b813520aa2d347b243dd8da202321b6c05906d90f6623e8cba87ab093c88643d3805e33121e5c4271dd10f060028cd2877f107c2d58f9a8247156409143a7a48a2c9a082cfbf02090e6e7e7887e83f707ec61c4005800a357a091c12320e100060008dc080370a6400d4005800a343c6a28d5708fa0e6c62583a723410e6e23e8d4507360efc5d683cb18950efe01792cb1a5d040e28881030a1d09461f282511dd9040e2548102873730041df839b1aae119c23e81f518950efe0028be9077e0e6c3278d5708ce001482992e11d1607d461743bf8736355c1df847d07822de45df83cb884e45021e0c64f08ce09242d18bac877f0014687439b800a355c685847d07362fea1dec59514550eee0af81ce877300bc69d43b186ce052a0e8c7871e6a0e840e840059abe351400283a4870331e41678cee800b00141d883811a890ec61c68004870310bc6c185890c9e08c46d6887f1b9e3bfc6254005980200146a2864f1aae119c651855920a500166ab8d45070200141d883b3805e2fc2002c3b1000a090c82c864f04ba2bfc2b991a11785001601c81d9026a10c41d8864f08ce15547138c07000a0ba41ea85ff0d86135c28887890f0e3cd483b817e873b46845df4005a0b22efc01c81d9040e0e7460285c715ae09b400282a51fde1fe4295844687633cf4714802f08ce0eb60fa8c3a873b10f42aa805920ee105c89784d7078a1c7c1ce92651d3e097c36a8b0b034a14c456443a78ab2328a1c0cd450436193c1c043a5805e34ba1cec6f724c90e6e16e8c4687332b9414b8af68727117c8c591b5069e106a1c8c049150d0b7623a81f4802f005c16e438f870a345a1c6c42f1b06430c7cd857f1e110e162ca925686833144185c46b03e90b1e12e8a4484a31eec441423980963512115c45d236a106c955411989ee140486140d796121cc4583404b822e1c442ab86450e5e00340258e1b1529012e322800d150e00bc025845d0e5e035c54a922904a1035e1a088990a0a13dc28080d709d62cc45568b5916ae474c5ad8adf00ce046206bc4f70a020ffa025c0d71a96035c053872f009215dc006804b1ad5035e06b8d44838b4afc39286dd05bd064e0068cdc81af155c053872f001a15dc08b87110c8a2d8c9148e1b068208aa053c1931a96035c0c980a71d223022053c00d01ae064c6868189014e33d48fe8d5b0c8a071466882450b4632645d541c5a08e2eac11c85a2814f003406b81931a1a029c1638cd0814f06241e581c5014e19a413d8124858f00b4328822f1eea1eb43d387fd111e210c6b584690b9a09a41859070851b09a41c2421f8252222a0c9cd45071a045c322855701ae1cbc00682c70e564afc70d9157051a064c450821f005e2e8210fc8a108e6009c213802f239a162489186050452087c5f8438d81ae1cbc00682c70e56455c0c988a1070700bc67d4361886e41aa163c383022d0a3639591570326161210fc4271cb1045e0068d6081af0b1c06b8117051a332c67a800d043e353a146c0d7022e0a3473b8bf8851b035c08b800d1a9e0b1c6658c451ba6342208bc0d7058e0d84146838d0c8e1c44205872f001a39dc67683ab071e455c08b8b4e871f2c749148b16871b035c1638cc886c3035c163828d0e2211cc1b0864708160e162e6838525410d8616380d717aa308414684a11969))) (q (q (ReplayFast.packedGroup 6 0xb7c24f8f9b083a13c427784e90162012406e89e680f3356465291870b9a210c3f78078818300bc2cc8d2e8173027c05c808b0182000a023c05f0076059405b80ed05ae3ec402340c18182094c213816921d5030621383f510220d1204fc09f0116000c6258427008a044c06b80c108d600bc23c800d004e109c09a8ca51a6231ec08890bd201215540614135826a328a06bc479001a357c21387f302c2035a089c045084e04dc08980c0829f16546af413788d6009c213900f02ea42dc455810d0f663f9c2a6413588d6109c2ca87f3109620944148d99108a1f0a089c479001a05ac06b8d5f084e009c6e640d788d6009c2138829104e211493883ca8183328c9528d56813f000c6258d61008a3d62045c003011630042c780708117035c04580031802357c0178d2f018216642138ca30226210c3d3809e8227461c6ab4103846a3cac84e40c19ac200bc6978469084e017c8659207206e48041e88265026e040c7fa84831086211c3d3888f209205540eb80c10b56173430e410385d60bb42b986c30161035e1bf8002818705d4954408b8006022c2c783b28117000c04580c30b1e3032061c58f08f2044c8f38bce8117000c2c78c0d0006163c21391931082366409a40638bbe0e32001ccd300062eb200fc55907a9000e1d280630006007c687407188f200346af401fa23e3ffc22f8c4b19463ecc0b181e9018631e2001c0630006007c04584791a2633ec7488070811711e40458f39013634c47ff81ac811737a40aa8ddd04523ffc651802f1a66190410086a3200605b46968c6d02ea156487d81111d59007e0318003003e343a001c3a500c6343c0018c4b008a022a061cd57022201142ac8f8b02b233ba045c08b0185000e2178d830b12117c01e840109663ecc06b8c4f182a3ffc60d811103d230ac0ac824d059e49ac3e4800281af10bc6c1858908be00f42008fff03d2035c6538cf31f6631f40ac811109660b3c00187c70fca078a06bc0450205030e79c8d648117377411481c080c7022c05c80628177035c3998739161902e6017911f1a5d018e6878c010116018c6258479001a070c23c800d1abe11ac60c87a51b3222ac0ba88a304ca1e9c4218ca3233e043c0e44063874a312c23c800d1abe08f4235842f00c6008423c800d18321eb43d28d571cce1e4c6cc88a3115609940ba80c31ac619741eb857324ca1b9c2e485ed0b12413419180b905ce100c1ff800921e2365a05cc44b089a054c0a78637001602ec751817f0809022e68783a503f6088c8ca8c0123ce357c22e91fd00be11e42178f9b2162137426b808b1eae144c0ed80cd0b6e0ffc05c901b09c2139c17480b1009208e46b040b18cc602c211ccf951fd603742e688b512023d72111cd611802008481b8265203a1eb43d3888f108647041df9192840b055c8f441fb9802312c6f78d60826b303409a8bc0839f0e5c0c54179a36205e20e6c63d0c8a0f020c0c15f025a06ac0e781cd0ae60be480b80e900120602026c66d07821cbc026408b88ba175c791808a83b310bc835406f88f218f432583c080c701bc0314197805639320c6c5cd1de1007e217801e80d71b8403540cd88ba1674066418b865a1b841a34125961e05cc5034063885e39cc26c85671e0600240318dd90b7a100c340844b1c4a152c0cb87271bc2049473f41798a3e133444e830882db17341118265015903c67ff83b2819b3da415c401f9f36017c22f803d01263ec400f888c80df10bc2dc856709b23c0c03785b5024a03340784163885e430c6c1845f1e060ccc8f54135808a09d484d4103846e070207ac00d1a3d01ae37182de809b01342bb839080af147c752401f827a0072009c00100723bd4000801f009a10f409a8573007201ac009805700aa3a4c0c6818b01ea040a000c00119a5029e1348c548113003469e404b84920ff2000c00125960d42000c001003e022481b80a7001a012a053c66d0c5205e2044cd450706000423e800d00960d42000c08917d230bc05380011a25029e6a28089185e11ac5f4800d03ea347a044cc010112312c6e98d6081130034625802d1f9a357a039c71105190136338800d0cdd012e7b68135003e10dc81b90b11f3606ec0419043208a135c26e866f0d8619f42b98412803f007c0398089009a029c7e3804b19a102260538089003e01cc006804d06be41641c980391f8e07640258d5b040e30246eb826d1891029e039801f009a3f1c0b1408980e6007c0268fc7014d01ce03983d3199a01ce0448e2900e5022600f816d001a01341af808882db05b40398e29188d05b600f807319e22fec1c48d2911361ecc3d3913082c708e46a54073803e003402680a71eda01cc3288089805e0a24528826704d230fa039c0731b52007a039c01f009a029c7b6800d17f607ec6858d2900e6354a00fc01f1e7a058c04483b882c7351c044c01f0686007c79e816301120f4a0b1cccd011301343268243058d007e0448cdb011232ec6a2804d0c96022400f92cb02c644041148cc1006628320b1c64b0e5e32bc38486e902c502260268d45003e343c96586510111007e00f8cdb003e32dc00f8bdb1a8a077c016804d005e192c6628fc719b2155c11e8b5e803f007c6a2804d0ca205b45f7802f1a023f1c1028d1882db007c0b68c0a840b119c2ab905282db351400f804d060e) (ReplayFast.packedGroup 6 0x1940c28c268057000c600802b1fa60e92015cc4b0003000423c8117003d00060c680710056192403c8001003e000c6688bd702fa3e3c1198b75195d01e60c6800318ea007a038c18d00561924017801f00063f1c1d9905f012100ae000802b00f2035c2358071090a21046cc846b08f2007c00680891ab5035e23c801f001a15646ad408982fa466a038c02b00e211e40c9801e80f300ac0018fc7011100ae038800108d6000c06b83a51f8e06ec0158079034609cc1028c5c81af000406b812301e2355a06bc003000201c406b846b034609cc2428bd7006a210c3f7801f235e0dea06bc1d1000502460c1800280f30c0c89882410f5a1e943fe8d9901ad01c603c8071000600040488fc708f2007c00680ed1ad50246038808880f301c4001801f20be01e2038c18d0006007c82f800108d6040424288411b3201c47e3800101223022038c07100050406001801f20be15641d98fc7181103b62ac8196800311e4000801f001a044a044c02f08f2022400f4071803e417c1d940019946000c00f800508f231d4000401f9abe043c327810100e203b45b087a7108643ec017800308f2349c00f8f66821f000c23c801f000a01940c281de8203000c03880ed020211e4693801f18390406002800308f2027400040ed821e000c080864f000a03ec7e380ed00e244c408040ed8f4e210c076410f826a0406002800308f2040482383d882030014619801f80e211ac0fa801e81af09b47e881af054d01be32e83c3166e1e1a00fc01f01ae11e4001801300e2322480f87a71f8e210c03790fb19b1035e038810108d6027400180650b2a407c3d388431946043c80f87ad0f261f94733824f005a1724081826f026d007e038802f000a11e400f8cb31c6621b200fc00300e200bc0028065046a035c0b08ca3003e192c67f8d37005a165484e8f6b0b921eb40278e670fca1e4c09b40d780e200bc00283e3046a026c04381611946035c3258cff058234fc2ca847f0aca2a1206bc02f0266035c2ca917081af001467f401f805e007c01680d71a6d007e0178005003e33f206bc24f01ad05860178005013a33fa048c17d16dd01c600184790202349c625807101e2040460080911aae15648d08cd280e303c40808c0108f2000c03880918122000c15f8cee8123000c23c8d2702c200141f18163012231e20b1c32f0b2a000c05e82cf074a296c21b82d082c3000c01a910519de000c01a8ef51f9220aa09ac003000a11e41488013192504060028d0e81f700141c140f180063f1c1d240718026328a002c0050749018e0fa8c86800b0014001834f00c601c40024063820204d4031846b000611e4002800d00720e942188059082e328c127901f0b921eb43d387931086043c6b1865d01e203ea09bc5ed1ff641340f582fb0fd2129209ac0031e7a0e92099c46b1112399c3d78847209e02340d4848481f7160494c40f18e3e030626e80c081af15645af40c1912e0b32031c06303d2300204fc36f1b49018e031800308f2001400680391802117c21e81a1013e41dc1dc409f800610f46c1845f08f2001400680390b0206845b682e120ee15fc10a82fd0aee01240178a8b19d61ba41b14063800600e477a80f0809b013416a4005805e0014697404d8fe2078a002c003000a08ac06b4005800a08ac0014005818203ec031809f000601346708d6d000a416487d8c59108205f413e404d80c603ec02684790399013603180c1009a03ee07d8101022706346b041018266000a07dc00301f6300206bc0c1013e32b2060cf3d0005027e03180c1000603ec04f8d5b180a313c65392cd003d027e651809f00c6093c6ab855901ad027e320800301f6018c0608bff179a027c5df40fb8862360c20d90c281af000c44085891e3201642188f04809b11e402640c1a0b2000a031cfc70005011e133839b1b59000e5d680471a1e0e9407d8101083e018c02380030182193c2ef847905223e6c02f80d703aa19b2080c063008e000c060864f18020924010810108ce46546ab40fb80c603ec0108c0081f7312c0318047000603047e68c0080c70e9403180471a1d018e03180fb00c6044c0228c4a8227018c20f8d830b12312c06080470006193c2358ac681f70304023834d0005018e02380631a1d03b687d8d1680c7018c06040dd80ce276a060c02f01822e8c01780c11a7611e4006802f018234f4023831b000503060608bac8173087c05c40c19abe011c0018291018211e40068289041e086c50e80a784ce029a060c0c11abd035e148838704ba083c10d8ace81871e9c7ad40c1808e000c14880c108f200340ec40b988d2192405c81d28183011c68f8047000611e4006817a816306c46904047975a011c0608427016245046af40c1808e02c423c829108fa312a002c29108f218f43288004816302c45d640b9883e3e647cd40b1817202c203cc47900f102e60238427048e42a2058c479022d027e0be8be121f5024601d8165225a024422580fa808f011c669408b82b20d2a03cc00d1819011e04f8479005e02e4023800d223e34c2023c0b90116027c001802f1a5e3a440608427111a05d40238d65194e356c23082571f7615648c38097007621240aa8c7d0fba369a023c047202a357a023d03704ee099402f8ff9111a3a44060842708f2066476e804700f2118412b80970282)) (q (ReplayFast.packedGroup 6 0x65c2e9909504ae10cc15781f9039105765e780bf80160034003811101460684013841f0866077469640a3832e174c0ae4007800e06b40054007800e002c05180bf001a11640cb85d300ea15c40e09227083e2dfc042ce111ec208a44128085039102fe005800d032e01d40248b728147001c05f8b810016003421f91ad038215542e9845905be144c63b8c5b18ba05f405187a5226102fe00380bf000e2e0a05fc00b032e003421f9065178d001e003800b017e065c006845900ea15c49138dc903e22e8205fc007001600340cb807500922de2003c00b001a001c2b181a8800f002c0068007034210fc2198ba0800f002c0068007038201be21f8bac800f002c0288409001a065c2e9856f0342107c21f8f610fae08541f28b8b17562e145d98f8302fa01643d981bf017e001a024c45b1f89011e023806f08a60122005c00b1a1d055e686919f1921002e0058d5e8097356466a8ca5026e359a005cc7902c2055c04e800b004e011466990d90f5a1ea43f287a10095055e080800b02c2055c2b18187008a06cc0efcf47194506ce2118d2e82c304040ab800b02c206cc1348c0083af197c24c41b38ac606cc6008223249e334a0d9c41f084615ac5f9416182ae04040b0800a830f10cc26c826e82c305842198f030ac6300422d8273244d0586292860f1a5e058465141779b3602220b0c42308e2009c08889e520121e7c3ce8177104e366441783fb07f2368c82d8f2d0b1608920abcc7902ae355a0aed1f506a9055e005804508ea055c59a927703ea334a0abc101001630040ae804502ae334a0aec45b004e197c84a841f092e07745a0415788ea3c02025c249004e16541078f0f009504de088817d233e3e1c0df400b80162eb2023c56320ea107c037400b808e002c68f4049883e3d82005c00b008e04dc0ab81df01da10fc5f6845b25061254747863d19f6442c11484711a1a34540248cb6826f002c02380ed0c1e197c09b8c6b1a0210fc03a8edb00a2425464a8d19166a075a09bc00b008e03b409b8157830e03b209bc1370cbe3b6c67f81a313ea01440ab8c6702fa08f41ee4157966a345a09bce5317d1011e0238c78822708f47b540478016011c69740c58cb6435a060cd2d00b234d2027c2670a2d011e023800b0202013c05ccdab19a501be2b18ed508961134037404f809e49dc03a8cac809f34bc0288b350cbe3b6c6ab40479abe0404600804f008d01e603a8ca2808f116c21f84950c7a334c2ca804680e31b0c288406f80a211c46cc882f1fae368c0ba826502b9013e7298c0080930ebc0d9402b846e165401883e50fc2209c00381eb018a3f62005cbad1a1e357c0158049001631e403a8fc70b2a328c80f87a51b3221b4127840919a6355c0898475166a3fb441b911d009e09ac6c6820d101101660be921c801710d48c8844d0cbe49bc24c91bf1f8e1374942903309da002c0418217112e09e40d286371bfa054a000c3e30002086c5154049805a03b408783e3005601242ca8087049e172a024c02b013602d405c809d00f210dc88885ab0b2a102473881570f5a3c847338793096a12dc12785c907d641342f686cd08f6044a015c02b048a2eb2015c02d01da01641f184370b720124015806f026d00ae1f18049086e3f1c01585b900b201be01a8db4805716540154049821e165402492cb003d012600f836d09ba10dc88885b920ee3f1c02c8035018240cc03e84f3057e01bc0b080490e1201c45ae423984722e3a139c62305c109be7818e8920f509a622d82478ae24372122d0cf180100ae01580b3008d08560cb85d3042a07e40e4825506224ab459d9022816718f432683c080e31ba40384061801200440598060848711c41f3880d0b8a3d820efc1df196d08fe5c482dd1735030e013804500da030c3cf423985ba2ed2119c24313d21fc477f422b866208a40e442238cbe3b1210fc257207508560068459032e174c0fc8602814711d40cb8d991076028c29e82650e1e3f92109c5d3001a0cc48174205852e28a2100cbb103d301140f4410582ce00dc93781051bd507ee326906683d3083c3c792ba83c7285c50582a11421077e6cd8cfa83b734dc6cd8c0883b30ebc32681b283af2fbc8bd8c1082df3e24455413582de094c81d40fb81f604d20eac20f1439000e019800282cb10b40b241d385d648220bdc17b2049074629084b0839b160c00641c99b8600320e1c17b06010706810800c835b05ec17f41a9a15600320d0cda10019065e32b800c83270b9c381416388ee058a0c1c6031aa23c6a07dc123013a03ea0bfc0ed013a043a0bdc459001905b61d4823f054505ae0128045041e3d4a0b2c419082a0024868416384ea36fc8fc40018002084a0b0c00119d904de0008bfc826b00045bb41338002157a091c0011751046e0008d4c822f00046674113800210aa087c0011a8d04060008d4481f700045cb40f180023422076c0011a15035e0008c8e8173000463940918002332a044c001199901e60008c9e80e300046aa402f80023492016c001174900ae0008bd4803f00045fd40058002310a001c595049a3b5a000c479003e00346b0802b00e2000405c83a4800300ac002802d00e200bc23c80030522004c32484690002307461e81bb1f8e305c08d8c50800b01c40158001000a30cc05c80fa80e3000c1be80010006) (ReplayFast.packedGroup 6 0x12aa030c4cb20b50166022826d222d01562198f0280a3026c0538e4e809f1164050868680970634017404988ee334466f817d2391011e21f9284805f00046b040298202006603a8bac8027401c0088178800f0d5c26640018002001c92a8100800f001c00090ef0201001e00380870002040401f8feb0032328423a801900020404003801301ce00fc21c8029170a068403180468053004c00380010032084c0318ca48033355c009800700020404073803f0872006401481a1008e2eba014c019010e0004073803f042631ec66a8d67005201643ec87a71c4e023a00cc17d08ea0004073823d1e2202341ee87ab0fb600640178bb300b22e2a017c45707b612fc26190771e963aaa00cc0c11981004e6518101000e000422b84390cbe12442aa80e7007e0064017804900263562024c00108ea05f48cf816f0f6604443d38c7b10ea174c115402f8cbe45ec22b8013175d00666ab85df0002115c21c865f092215548bd80e7007e11d40be8f1117022ecc7388b350f4a1eac021805110761f6c5d081bd02ca16d420b84cb09c213ac29f87a31f560cd2003c0071945004e2e98f570662148429181830f45001e0008101007e10e4003801302aa31dc5ff8f85212a2eac0178cd08027001c0aa80010202039c01f8439002601247c290c31b0612fc00c8077019a011e0258c7a803300040aa8e651f0a039c00c80011cca08a47c280e7007e011c8cf87b90ffa000401f8055009e317202ac025233e1ed43d0804502224ae4034401984520062024c00101ce00fc5e28c0717ae04dc1d78b79042607ec6014013800e00040808439212a00fc7f540078002040401f8439000e004c63b8bff1756008c84a90c31b06334425f8589019a356495c823280270004073803f0872004c84a90c31b0612fc02481e700c2015403bc0cd175d01860be919f00361edc63f87db037101562ef870907be2ecc7638b90809300f48d781691cca08a40248019175d012600d804798fe337c017c11103d1006e8cf87b70fb605f423a855b00b205bc0888c5c803311d45d981d91715004e0be8475178a301c5bc855b022205ba003c0010202039c21c917b0426001c6ae8bff1ab233448328f85221600341869137024e3b1c67a400780020404109917b01ce001c885800d04b5001e000821322f60cdc003400d82d23e12003c17d180e2f5c5f8921d1f0e3f5a000c0190002028c00940018002006c00c8013086615c40e08d11005e001c00d80130ae200640248001025a00348dd91f10f4a366468b8fdd02ea06ac7678d76805f001c00d80130ae2006421981c103ae01248d38001047e2e7a009c0ed0003001c00d8ded0092006c00c8007000210cc2b881d7038204b40af800d19624324259814f07f900362b8812d237610cc0af912f03ae16e48d3806107920b4c074821b20360c82000c04900360064003800d0002004c017811b022e06040ba8241071500be02480010026006c003800d003206040ba823d18320e2c3d687a50122399c6cc80b31156110c90b4013809200340bf801a8003003400d80190092021c003802f00260004091402f9dee03ea00dc019008e006c05180ec80370124023802f0032006c5cc80550866068465b81571852344202ac0d701e2015407a40478036006402481010866028c03b8047034235a45d7847519aa08bc1338870808f006408080a3005f355c6518049005e001c00c81010136028c32f843308ea05f4788815b19de011c8574077809201dc6518045047a3dac6ab4077803601dc11c804880ef012493b8049005e355c02ac17d049e0e2a023c44d089602dc0b38deb02ba491403b402f975a006e00c81bb000d006600d8cff0092006c00c81971a3e00bc6cd865f197500be076801b9a5e006408080490cbe02e200ccd0f1a5e0064024801b083e068200dc5d30109006668780550092001c04e8019003600bc0798d3a805f34bc2b88087005e2d843d28d99105e011c7eb80b50486429429981da816b05d420f8491089635da017cb8f084621b200cc0490032006e02484411b6229d4017810f005a022406182490035027602a809d00ea004a04ec04900aa027400ccd2f1abe08f400c909d008e1e9200cccd31aae0064651409d80aa01240178177021d0156024809b00aa027467f8055016a02fc2b88497089a126420f8007025a2b8c04d8049013a05845ce8ee5183102fe0bf8048816b012402a807502fd027604e80b5083e45f486040558092015408980bf01da061c3d2804719fd061e68891f11731044e02480bf1a5e026c05a8423175902fe02a8edb020101560248055017e044c6884161810e2f7a089ccfb1926345c02480511f061ecc3d3901e817f026c05a80bf046a42743d28d991a6e058464d40bf80a2108c5db8b8702262ed202ac049010e001c01b812f017e040421f926f250a446c71c8f0d042e01547b2827904c20cec16240bf800e026c05f810082c3467c5d0415d865206940a5410588b6471a05fc43f020900062ca80008147158c0c340499802001c005d2030201001e687800b035a31e400380490016003422c8197017e15c40e09227083e34bc0cb85d31ec2028c3d288250672412205fc0450342107c0ef4049801600340cb80bf0092300205fc0bf000e002c0ae816107ca3224655804508ea0d220b0c00d08b2)))) (q (q (q (ReplayFast.packedGroup 6 0x8d41478589002901ce22c852300e9010e006910708b207346e4856f038a19948d6850103ca010a036c155043e03a458740439b9215bc6b14021801a441c04d84590152004401080690296054c2298523001a055405480091f7600448d6841f1b92199422c857109ea10e42b785030a0205cc075849b0afa182430180870452162419f8c0e8043003422c8665015201cc053809d04aa00448d6841f0042482c302814d0b12055421c811e8043003405384590cca02a403991ad1b9213a48238bad013a008412a80430022107c38080a10592081c27a843920261624036879f104e183468a40a7801a11640e68665015201cc0e28011015a029c12a920b0c0a3fa48e982b301fd029e0068459039a19940548073038a46b46e480110142028e28081e481430d4c1d84073801a07348238072813b003405480091f76300204dc00d04f6066c0564095829e0472049c00d04fe197c31a409193d6278c15089dc809f013c006408d9ffa0032045c2491b21021e08380fe810b02a40558edd0502011a03cc2ed0c5a17fa03ac5d705bd015e0ce8afd113a015a039c1d30dfe095437283cd1cde48442eb821d063a3baa034c18b03360e5c056406388b605a404940618ade3752009c0130019016634f870280ab14b4172886902650146179805b01ed013e22d819d099a47440e780ac807b1c9c0cf803c809b115c0c8404b85ee2bec3a18b10809311840809197087247946ee4047814a03dc09e81fd003901161cf8106807b0e7c0564031a02a33ba017ce91001900b623082570cca372430386090ade384a015c20f0549008e34290d4803f059c074401b8d862212005c3df050a2ba2002ca2f053a291a001c01100120392000c00319a600040c24003975a000c00085df0c1e312c0028d0f166648ec444841f0f5e45dc5b080351801000e5d680031abe0404006805300160a443078e811ff20a1c10191130036008c522401b88b2002c00d85fb2511006e307829100363a040298ff9050e080c88982eb0216116400f80238cc234bc6b1846f00e63ef46ab401f945a180c54781a703c2297200dce8123b609942e285f11c3e30040818d0e80170a44307800b00f618f4080801988b2125a006c0011895002e323800b021e15bc6b3400b820218f422c9288800b476c0804003800208a45d68003000a442c1178bbe8007000c11782290016442c6fd400b84520a4423e810f01da09246ee801e800708bc11481f30396007a000c10100060a44006800b0002025400d8019008a35846e08d570b8e033c02c82510f6a158c2d5870f0a2620cc02a854b00c234ba00cc0191759006e080800d1aae43bc68740198202027400692831aad000e0008d61009630040068d570032040400d92831716116c00585c70ac615a487790e71d8a107c31e8003004a343c677824d247d000e0058b911766000c5cc401b80360404006928309ca334200dc019171617bc0164019808a058c005400d82020274901801b001a04040178019001636dc66940198032328a00dc00d013a040463c801b250a10e400580011946358495b8135009a33ba00dc00d1946040404e800b000204d46b18d6119de18fc0ca400d8202003400d8023008e2eb2011c00d0202006c333809d18f20114011919f012200ac3d9401b820202740068c7900360114088919f0f6600ac7c5855b1ac500ae005815502b240ec6f482530056339200dc09d020200340178bad221613941148d630016156c388863f0eb233ba006ccd3001a002c32192c504da1ee43fe8ebf19de36dc00d400d8202027463c800119ae00340008cd702fa068c080809d18f214946798159075200c45d88f850002026c1448267141e0e9c526403182fa0444760919e801b00040068bb10222080200dc01b00162e2c96287b30fde47e200dc101001a0272005c101003601e4005401b834600046af809d0202026c01886650cc2002c8858f8516ea44dc14481e70035002e0058bac8063002c5d681a30002357c04e81010136417c95a8b750512079c1ef801b80a22932005c00100d2013c012800b0036107c0ee8c788037002c0318069009e467c3db88630fb605f42928d61007a357c04e810100ea02140468cdf0062156c00d808b0092055465784cb010d02360128d5f013a040410f866502aa0242042c10124b6357a018ccb700623302005c00b013901d6292845b18ba319412b8665250a42bc7af8c7f014631b2031c069009e467c3d987ef25423582027cd6100d2357c04e8101009e018c107826d02d63bb408887b90ffa021403a808d18ed01d6148845b219a3b5431e82a9075e02840f340639ac2013c6af809d020201d4669404f9abe040420f87b119a6441c6ab403d80d2357c080809d08b600f4053806302d61ec4088841f2186100c356859b007e12fc0278c7680c7040404e8d5f1e72116c668843900c5029e080809d1abe3ce403292b900d201148cf87b50f424aec08880a7007e3172053c06903fe467a034c0651abe040404d8069014e000485f828919ae099c10d81d4814f0004653406980d2328c6af8101217e334a051c711084629ea050c17118fd02760258c00806300c421181dc812301140ee8111083e48147c5408d82e233d2043c4170012118a042c20f02d901de28e86db05bd01d6332906480d307fc7764063807a) (ReplayFast.packedGroup 6 0xa2c37840258016357c22d8049012e4194762841f00de15bc039802500fe00cc05f40978016012431e80a10ade03dc2498073004a107c03fc5c9247e02c2035c04900d6363c01a8073041e017c50d407580de01fa031c03500c50126024810f046201d2024c07304620124114807308b6025c11680ee809301241178049047a027a024cc0b0462012207bc06f092503261879162818f08bc05e800100ca292c51989f10192031c0338a7f14c229ec35884fb05b20dac06840a78042029c17a40f595462a841508a9e813b0bac174809c81e7014c02640f180fe1f3c03e406580ca04ea020c0650081017e032805e80fb01f45d6407f80fe2eb2041c083175903b60978bac81cf04e45d64035806a2eb201bc0371759014e0298bac801b003424b4007800e05ca01ec03d038903963ad918080fb014c03e407f80a601fa071c10502010306060810080671fb411b859521ea00cc2e4923f053201ca06ec39501b70c540444077811e034201ec0770079021e2a0854505e2015a025c12d00960eea042cbd122ae015a02dc087001601d201fc19702f5006e2b78782801b016c24a400b801600fc600400b80e6006c5d6800b0b1249ea001c00d00060212023c003008e0032034c069001900f601e800c81af36bc0064007800e003203dc00300f5033e0018eb0819b2be400640c380060d7204cc003013103066e8800c817f000c92140bb9e52003205cc0fd001902d67fc800c816743fc00640af9cf20032056d037001902ae0019136815340fc00640a79dc20032052cecb00190286001866a80bb0174006409f8006336a04ec003050d026e141800c812b0294006408f80060f7a044c00307c1021e0018cba80eb000c04440738006334a036c00304bd01ae001825a80c3000c10c405380a6003202fc0030435015e056800c80a302a4006404d81560032025c189001901260018bda808b278c5338067144500fe0018de91bba012490d401b8876006a01cc22923ba000c577402d801a000c0284027801a01740fb80aa803f000c17582ef07c1003e0068221008a02b2005c45708721e8c26184bf003e0b8c0018439205e007c22b9125007e465c3d184030012130c25f80e7001e0e1c12e80390326364c75482df001a000c754821b04123d2c87985870b8202bc0138141005a33e4587800b055a2aba01cc00d0326124427b8209020e358c05d8d5f16162c142f08b10805b000c1bb91c306f1009e035814924fa1a1a00fc0030872115c24a80610cd6003e00684390f4637540078457092a100c00480ab097e130c6c985c10baa01cc343401d8006097200dc00d0072014c22b83db092613e403e400f801a13d493440038202000c333856f1d8a006a001c00d005a012c02b8095011e026c8238bad00da1cac001804d0c7a00fc2b88d63180235846ab8ca318f23fac38881111cd627c42c484f90f45000e0068095011e411c5d680031a5e009c2118d0e8007003404a804b1ac6015c04d802d00da1cac001800f03a6411c02f8daf01b6223481b9115028a16f427084ed09d60f1c33e8681003e1c0c020809d01fe00740aa82b1028e0dda016c057012a023c04d8dd500ea358c3958d0f180235846ab802d24ed000e001804b8872107c04a808f004f30044368d0e80070034047800f0136015c384808700ea12646b18cef0e56000c0c480ad056e012a001c00d011e025404d802100ae003c38480871ac633bc37480750e5612640e98027024a0bd4263809f1132231c02580ab015a000c09f81c680971ba4158823b0095027e006802103a6026c17a849900ae143c28884a909be017c81b9115056e0ad416b80e30641009e17a8121063e009a043c09b011e015c007870900da1cac6b18cef1aae35843748086812b0084007809b0bde02546ea8439232e430c27c809e812b17bc901808f012a107c63c8cef23fe343a04ac00d0bde003c04a8e912406023c832863d18f233bc6b181ed1945027e006920303a60f8c7b18dd51bba013408c82bd05760c8417a401f85a6007a04ec00d0042074c04d82f5208e2eb41e38041003a04f40a38129012727f406e89f2810f1c4454d4075801a197c88f80868037003402b80210136074c333856f003601d202bc00d033a013c266856315fa02b436f827f00ae48ca047c00f1abd021e0068497089a026c0e9827f0c6e024c05685bf033a2da2016c55b2111006e006856f0cce125c2258021001e026c0e988b304fe004417a83c300360b1404f802c80af00342b786670042004c0ce84cd1cf23b2c57e8057015a050c1ad80090036045203ac2f507861b0c79a406d801a074c32f911f04fe02b48c785bf0d0217648de405b8a0203fa016c2610589009e587817304150086006805b033202a2007c00d08b21994010802704aa46b46e481d309d213d40e8802d00860f1c1878d5123ba003c0a0814906e1010e76e800c805b00340e986650042009c8508edc804f003401081890332441c04d91ad1b92199422c81cd03a6411c5d684e909ea10e42b785030a0207440e2804324ba01b401685c51ed2343c03a82c304ca009c90180311aae358c6b087110702280a03ac5f50bee1aca013cc01004e08d4795808e805b003401081891b9246b427a850303a6026c22c8439033201cc021925d00da0bd418a841f05be00b40a08d0f1802)) (q (ReplayFast.packedGroup 6 0x4c2b78499018a005c073904300160f8c7f583a3064a037c80c8015003605cc1b780490a31005e037849901e6002c0209043063a008c28880d700f1004e02980ae8023000c6b1400f81aa328a006c661013d0026004839905420cf2004cacf15960a6c5664005806200ca001c101000608a4004804908b200fc007805301e602d406780050082141407b40058202000c002800f001a03ca007c0730e5e0404001804908b200f40048005001e00a400b8088801f01cc39781010006012422c803d0012034405885010a0a017c107804514621cdc519400d8012000c11481010e5e012422c803f007a027403880d08013000c04c81010006012422c82e7001a08a43978d8f207600c400480bf09360cbc0268f4903dd00360808003000b0094005802f211d000e08080050ae2012c0014005800a0404397801108b200f4009800d0bfa00d2006c0130e5e04040088459007a003c006848f0161004e39781010022116401e8003000e01cc0028029002e0064044401180660074002400f80060014080872f0022116c060906521ce378c00780d901c2004c0d085f111320b7c016850d095a137a009c0330021003e080801108b6124c39790e7001e000c05b800520ca021c70a808f0076034428284f701d500460808003000a1cbc0088017002600ac28280b1003e1262015c101000a00ac02c84948057000c080800700e6004439780170026001431e805b008a0ebc5e7801f016213dc44c8003020202dc003807301d203ac0aa800910ea01343d68265004f1ff4015401f8d3e17f407c40138e5e04040018005004e004c00e40118202000c002872f0022007c013c00f010a116404d8729065601b200fc0030e5e04040088013016601b40024011800a1cbc008801903ca17f400e401986ca023a008c1010006001c397821101a2033400f80290242009c113400780de00da001c007000a006404381010e5e01940018011000a006404380d50e5e03440558feb25c901060378082804f019c05040038022001400c80d50e5e005c027804300ae02c405485050a0213dc1b48003016a014c039805b008a0ebc62d80610e6e29f43df89ee80070404043802100160bd402e802701060104001406194c227c40658a7e80af013c397800700ad010e02780070e5e010c02bc0850136029a021c0d5009e1cbc00b80110162141428080430106009c0304043803203540108155009e1cbc00b801100d2009c064804305ea0dd41cb805680d301cc39780d5002e004405885010a0a001400c808702aa013c0038045075e2f3c034889906e901a603980210652029c62d8ca1194e1c44063404f8e5e035400b801100d202c4280831d063e020c039872f002e013a034c72f0202001c0028019010e0196007805988b20072027c045075e328a00bc31900e1001e0028019010e001a008c00500320dbc0528019000a0d641b78365010e035439780bb009e00447f58a5680231cbc08080bb08961164034800b01021234245818f00b60164340801101720c7c03240118126142c03e8011002e013482280d680d3040402980f300de014489080f0809f0b9c397800501aa00641b280bb006a17f402c836f04c6021c7f540358202013c24b401981aa0014080872f011e00d400c8e150e12158c22c80bb009f028c24a403582021cbc01a806908b6013c0074069806a1cbc06a808f000a0404587817300d2003c22c806c80d304042b182aa806b1cbc06a808f006a2c3c0b980a8806b1cbc06a808f00ea380402d8033020200d4039845b00620eac034820f15a901d639780d500ed00d601a807481ab040401280c38016343a00cce1500321c2204dc3a10136015a05dd14b01aa015a058c0b114e229bc39a8a68816302c454d874f151902c639b8743151502a650489fb0e6e281a043c259006501f60aa8150806f03b401b807c80b7009c18e8060800b04040438a4b000a28e43a087370e861cf45228a491482291c77c8505091e016a002c08714960014080872f00e200a418b831900b6291c39c873b148a123c520408782021cbc043803d807a003a043c00502021cbc0438a45091602a451c80dd00e20c5c02d40a98202021c522848d148211643aa874f0151021e0808459010e28e43a9874d0153291c0728a48810f0014080872f018603740388317148e016c3a884891481016e4ef8a1b1476019c041403d807a021c3918497060a18ac2a380568027116401e808703510016080800b0e5e004c012805b0162292c6fe8085001e02a405d84592046292496783c906e628e418783130e920012058c70f016215c40804007814a004c00340bf86ce023a058ca4114961cec3a18735148e28e42698a48814301cc014820f13b9027e03784948113083c113407f83ee458a023c04d00a200d483480470282070a038c0cd011100a606680da804b00a4012802f00fd00960128d5e80474114050802300e100060008d60804b177c04f80251801027e014807302561eb444780131aae21b42118d2f0ae202b406b913b04ca16ac3148097a1ee358203fcc0100e601fc22c8571048e06a46dd8d3c80ff06c422c863d1f8901ae60585df00663002031c02722c500ce080802580d600bc6af845b0016038c01282af00c6017c039820f07c60ef402d83e3041e017c6348c9310ca28ac05c8065062e) (ReplayFast.packedGroup 4 0x3d200bc30f002e278200dc01f000a04c400783a9017a006c555830f002e2a9a00fc00f0752001405e81b700360c3c00eca89002e296200cc005001204c4007856f13d606dc5434009800a001c02f8008802f000c8b74009802e001403983a30ade003c00e878700120e7c00d81b5036e00640108095003e0242010c00f035e0e8c0f1401f81a607f4090401987460ed2004c00f00e60ea42b783a3001100361b78cee801300640da824b19de0dbc004829d00190076039800f0ade0e8c00e4017800a001c039801700fe0e8c2b78789001e007600d81b721ae141c048401b94520a84543401980320a8414d8ad080332c6c14b8adc802f03cc03183a3064e01ca006c295053e2b4a002c0110ade003c008800d000a01cc06181a3002a3fac6af8c0118f2412413887ad1a5e223c06b8433015a02342d580c504ca025c6ab401588b2198424b4005801e01cc1d48004802733dc039805f07c6083c7a68a2a801b014c006804700650036008801308b20032009c0030026014c0288011074615bc0378499018a005c00a84f309fe04243b68763007200745208a3f149628f402a8a48802b03cc037801100a602d4009856f09320084062801701ce1f9c06b904300160f8c00a85090cfe012400e82db0a31005600880f300de003c0d1805300a2))) (q (q (ReplayFast.packedGroup 3 0x4672002c0052429001e0038d0e801710cc08040098ade0402003c00b0201001608080031ac600243308d5f001a09940028007001201cc31e800f049204ac01387ac801f003c00280090cc201cc1d4801300d500360078005000e002433080730752002c00680131abe3004056812b0f521e8468787471a5d004e003800b01c6004a006c00d001e06dc00280070ade293c0318204801b003c08680090cc20014003800b07461b0c006832105a601cc1d48012801b1b0c1878073000a003c0db856f017a0ea400e4009800a01cc00c82a1053e15bc1d180090d861e24098800f075202f400f801b036a27b400b8a9d001a) (ReplayFast.packedGroup 2 0x6465183e50bbe01ec6b092490b8e11cc149883f0c36145429a8529000a000a00ec07300120054008801b1a5e002c045800f1ac1005600a8c008037001c03980090846493a00ac0090bbe00ca004cd5f0022002400a810080330094080401780de0402009c0d70201003e0628100801b023408040038006)) (q (ReplayFast.packedGroup 1 0x16002800f0021001600b80038012006c0038073002a04ac1248d2f00221eb43d287ab0f5e002c009800d1cce223c3ed85ab1aae00742c8858b001e) (ReplayFast.packedGroup 0 0x280030001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25650 : (runProg 6 (evenMask 217) (s25650,get4 s25650 0) p25650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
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
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h46 h52 h72 h77 h82 h85 h103 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6657 u46 46) u52 52) u110 110) u116 116)
  have u89 := (R (R (R (R Z6658 u46 46) u52 52) u110 110) u116 116)
  have u59 := (R (R (R (R Z6659 u46 46) u52 52) u110 110) u116 116)
  have u123 := (R (R (R (R Z6660 u46 46) u52 52) u110 110) u116 116)
  have u18 := (R (R (R (R (R Z7553 u46 46) u52 52) u82 82) u110 110) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have good : Claims4 f s25650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z979 91),(R (R Z4762 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1760,(R (R (R (R Z7023 u46 46) u52 52) u110 110) u116 116),Z1760,Z1760⟩,Z2797⟩,⟨⟨Z191,Z3811,Z191,Z191⟩,⟨Z1193,(R (R Z4876 u8 8) u72 72),Z1193,Z1193⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7283 u52 52) u116 116),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z550 91),Z4095,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1399 27),Z5492,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2266 108),Z7738,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3202⟩,⟨⟨Z742,Z4528,Z742,Z742⟩,⟨(R u27 Z1559 27),(R (R Z6758 u46 46) u110 110),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u121 Z2519 121),Z3312⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R (R Z4787 u8 8) u72 72),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1819,Z7110,Z1819,Z1819⟩,Z2831⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3841,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1219,Z4955,Z1219,Z1219⟩,⟨(R u57 Z2074 57),(R (R Z7474 u46 46) u110 110),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u108 Z595 108),Z4196,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1446,Z5588,Z1446,Z1446⟩,⟨(R u101 (R u77 Z2320 77) 101),(R (R Z7764 u52 52) u116 116),(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,Z3251⟩,⟨⟨Z775,Z4600,Z775,Z775⟩,⟨(R u91 Z1598 91),(R (R Z6850 u46 46) u110 110),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R Z2589 u82 82) u116 116),Z3353⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3689,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u18 Z1107 18),(R (R Z4806 u8 8) u72 72),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R Z1867 u116 116),Z7144,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2862⟩,⟨⟨Z462,Z3881,Z462,Z462⟩,⟨Z1249,Z5175,Z1249,Z1249⟩,⟨(R u108 Z2147 108),(R (R Z7654 u46 46) u110 110),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u77 Z648 77),Z4324,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1515,Z5732,Z1515,Z1515⟩,⟨Z2411,Z7796,Z2411,Z2411⟩,Z3273⟩,⟨⟨Z806,Z4676,Z806,Z806⟩,⟨Z1640,(R (R Z6897 u52 52) u116 116),Z1640,Z1640⟩,(R (R Z2645 u116 116) u123 123),Z3410⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3750,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z4837 u8 8) u72 72),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z1941 101),(R (R Z7244 u52 52) u116 116),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2899⟩,⟨⟨Z504,(R (R Z4016 u8 8) u72 72),Z504,Z504⟩,⟨(R u27 Z1365 27),Z5420,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2250 108),Z7685,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u77 Z699 77),Z4428,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨Z1539,Z5848,Z1539,Z1539⟩,⟨(R (R Z2458 u44 44) u46 46),(R (R (R (R Z7838 u46 46) u52 52) u110 110) u116 116),(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,Z3294⟩,⟨⟨(R u18 Z898 18),(R (R Z4738 u8 8) u72 72),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1657,(R (R Z6986 u46 46) u110 110),Z1657,Z1657⟩,Z2764,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z990 18),(R (R Z4767 u8 8) u72 72),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z1765,(R (R Z7027 u52 52) u116 116),Z1765,Z1765⟩,Z2803⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3817,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1197 u85 85),(R (R Z4886 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2048,(R (R Z7430 u52 52) u116 116),Z2048,Z2048⟩,Z2946⟩,⟨⟨(R u91 Z558 91),Z4112,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1403 27),Z5504,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2270 108),Z7743,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u77 Z752 77),Z4552,(R u77 Z752 77),(R u77 Z752 77)⟩,⟨(R u27 Z1570 27),Z6819,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2541,Z3316⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R (R Z4792 u8 8) u72 72),Z1095,Z1095⟩,⟨(R Z1840 u44 44),Z7118,(R Z1840 u44 44),(R Z1840 u44 44)⟩,Z2839⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3860,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R Z1226 u8 8),Z5000,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u121 Z2093 121),(R (R Z7478 u46 46) u110 110),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2978 121)⟩,⟨⟨Z602,Z4240,Z602,Z602⟩,⟨(R u77 Z1476 77),Z5597,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2385,(R (R Z7772 u52 52) u116 116),Z2385,Z2385⟩,(R Z3260 u123 123)⟩,⟨⟨Z781,Z4620,Z781,Z781⟩,⟨Z1620,Z6860,Z1620,Z1620⟩,(R (R Z2593 u82 82) u116 116),Z3375⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3696,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1111,(R (R Z4811 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u101 Z1890 101),(R (R Z7158 u46 46) u110 110),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2869⟩,⟨⟨Z472,Z3890,Z472,Z472⟩,⟨(R Z1253 u72 72),Z5218,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2168 u110 110),(R (R Z7661 u46 46) u110 110),(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u77 Z660 77),Z4344,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1520,Z5745,Z1520,Z1520⟩,⟨Z2427,(R (R Z7806 u46 46) u110 110),Z2427,Z2427⟩,Z3277⟩,⟨⟨Z819,Z4692,Z819,Z819⟩,⟨Z1644,Z6934,Z1644,Z1644⟩,(R u37 (R u21 Z2710 21) 37),Z3420⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3758,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1152 21),(R (R Z4852 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1961 37),(R (R Z7253 u52 52) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2906 u116 116)⟩,⟨⟨Z508,(R (R Z4032 u8 8) u72 72),Z508,Z508⟩,⟨(R u91 Z1379 91),Z5432,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2254 108),Z7694,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3173⟩,⟨⟨(R u77 Z705 77),Z4448,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1543,Z5859,Z1543,Z1543⟩,⟨Z2469,(R (R Z7843 u52 52) u116 116),Z2469,Z2469⟩,Z3299⟩,⟨⟨(R u18 (R Z907 u17 17) 18),(R (R Z4745 u8 8) u72 72),(R u18 (R Z907 u17 17) 18),(R u18 (R Z907 u17 17) 18)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6995 u46 46) u110 110),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R Z2776 u38 38),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z1003 18),(R (R Z4773 u8 8) u72 72),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1791,Z7034,Z1791,Z1791⟩,Z2807⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3825,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1201,(R (R Z4898 u8 8) u72 72),Z1201,Z1201⟩,⟨(R Z2058 u103 103),(R (R Z7447 u46 46) u110 110),(R Z2058 u103 103),(R Z2058 u103 103)⟩,(R u57 Z2950 57)⟩,⟨⟨Z576,Z4128,Z576,Z576⟩,⟨(R u91 Z1423 91),Z5508,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2275 108),(R (R Z7756 u46 46) u110 110),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3219⟩,⟨⟨Z757,Z4568,Z757,Z757⟩,⟨(R u91 Z1584 91),(R (R Z6833 u46 46) u110 110),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2558,Z3322⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1099 21),(R (R Z4797 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1848,Z7132,Z1848,Z1848⟩,Z2850⟩,⟨⟨(R u1 Z408 1),Z3864,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1231,Z5074,Z1231,Z1231⟩,⟨Z2112,Z7640,Z2112,Z2112⟩,(R u121 Z2982 121)⟩,⟨⟨(R u108 Z607 108),Z4276,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1501,Z5649,Z1501,Z1501⟩,⟨Z2392,(R (R Z7784 u46 46) u110 110),Z2392,Z2392⟩,Z3265⟩,⟨⟨Z789,Z4644,Z789,Z789⟩,⟨Z1627,(R (R Z6872 u46 46) u110 110),Z1627,Z1627⟩,(R (R Z2616 u52 52) u59 59),Z3382⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3715,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1115,(R (R Z4822 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u101 Z1899 101),(R (R Z7163 u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2879⟩,⟨⟨Z485,(R (R Z3987 u8 8) u72 72),Z485,Z485⟩,⟨(R Z1330 u25 25),Z5333,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7673 u46 46) u110 110),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u57 Z3124 57)⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4368,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1529,Z5750,Z1529,Z1529⟩,⟨(R Z2433 u103 103),(R (R Z7812 u52 52) u116 116),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3281⟩,⟨⟨Z826,Z4716,Z826,Z826⟩,⟨Z1649,Z6971,Z1649,Z1649⟩,(R u37 (R u21 Z2720 21) 37),Z3437⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3780,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u21 Z1161 21),(R (R Z4858 u8 8) u72 72),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1971 37),Z7263,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z2911 u116 116)⟩,⟨⟨(R u27 Z515 27),(R (R Z4048 u8 8) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1388 91),Z5452,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2258 108),(R (R Z7720 u46 46) u110 110),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R Z3182 u46 46)⟩,⟨⟨Z714,Z4468,Z714,Z714⟩,⟨Z1547,Z5872,Z1547,Z1547⟩,⟨(R u108 Z2479 108),(R (R Z7850 u52 52) u116 116),(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3303⟩,⟨⟨(R u27 Z945 27),(R (R Z4750 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7003 u46 46) u110 110),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2783,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3604,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1037 u82 82) u116 116),(R (R Z4783 u8 8) u72 72),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R Z1814 u103 103),Z7072,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2824⟩,⟨⟨(R Z298 u69 69),Z3833,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1208,(R (R Z4902 u8 8) u72 72),Z1208,Z1208⟩,⟨(R (R Z2062 u72 72) u103 103),(R (R Z7455 u46 46) u110 110),(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z589 u44 44),Z4160,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1427 91),Z5540,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2299 u13 13) u46 46),Z7760,(R (R Z2299 u13 13) u46 46),(R (R Z2299 u13 13) u46 46)⟩,Z3239⟩,⟨⟨(R u77 Z761 77),Z4584,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u91 Z1591 91),(R (R Z6842 u46 46) u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2562 u52 52),Z3339⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3656,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1103 21),(R (R Z4802 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u108 Z1855 108),Z7137,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R Z2857 u103 103)⟩,⟨⟨(R u65 Z441 65),Z3874,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1238,Z5104,Z1238,Z1238⟩,⟨(R (R Z2138 u44 44) u46 46),Z7647,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨(R u108 Z611 108),Z4300,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1507,Z5662,Z1507,Z1507⟩,⟨Z2403,Z7789,Z2403,Z2403⟩,Z3269⟩,⟨⟨(R Z798 u8 8),Z4660,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1631,(R (R Z6879 u52 52) u116 116),Z1631,Z1631⟩,Z2639,Z3388⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1141,(R (R Z4831 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u101 Z1934 101),Z7170,(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2889⟩,⟨⟨Z497,(R (R Z4000 u8 8) u72 72),Z497,Z497⟩,⟨(R Z1356 u89 89),Z5369,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u108 Z2201 108),(R (R Z7678 u52 52) u116 116),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z683,Z4400,Z683,Z683⟩,⟨Z1535,Z5813,Z1535,Z1535⟩,⟨Z2444,(R (R Z7834 u46 46) u110 110),Z2444,Z2444⟩,Z3288⟩,⟨⟨(R u65 Z872 65),Z4732,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1653,Z6977,Z1653,Z1653⟩,(R u101 Z2738 101),Z3470⟩⟩,⟨⟨⟨Z187,Z3789,Z187,Z187⟩,⟨Z1181,(R (R Z4866 u8 8) u72 72),Z1181,Z1181⟩,⟨Z2011,(R (R (R (R Z7279 u46 46) u52 52) u110 110) u116 116),Z2011,Z2011⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u27 Z531 27),Z4072,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1395 27),Z5461,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2262 108),(R (R Z7729 u52 52) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3193⟩,⟨⟨Z731,Z4512,Z731,Z731⟩,⟨Z1551,(R (R Z6725 u46 46) u110 110),Z1551,Z1551⟩,(R u57 Z2490 57),Z3307⟩,⟨⟨(R u91 Z970 91),(R (R Z4756 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1734 u38 38),Z7011,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2790,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z980 91),(R (R Z4764 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1761,(R (R Z7024 u46 46) u110 110),Z1761,Z1761⟩,Z2800⟩,⟨⟨(R Z192 u72 72),Z3813,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1194,(R (R Z4882 u8 8) u72 72),Z1194,Z1194⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z7287 u52 52) u116 116),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z554 91),Z4096,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1400 27),Z5493,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2267 108),Z7739,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R Z3205 u110 110)⟩,⟨⟨Z744,Z4532,Z744,Z744⟩,⟨(R u27 Z1560 27),(R (R Z6760 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2525 121),Z3313⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R (R Z4788 u8 8) u72 72),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨Z1822,(R (R Z7112 u46 46) u110 110),Z1822,Z1822⟩,Z2833⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3854,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1222 u8 8),Z4962,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u57 Z2076 57),(R (R (R (R Z7475 u46 46) u52 52) u110 110) u116 116),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2975 121)⟩,⟨⟨Z596,Z4220,Z596,Z596⟩,⟨Z1447,Z5590,Z1447,Z1447⟩,⟨(R u101 (R u77 Z2322 77) 101),(R (R Z7765 u52 52) u116 116),(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,Z3257⟩,⟨⟨Z777,Z4604,Z777,Z777⟩,⟨Z1606,(R (R Z6852 u52 52) u116 116),Z1606,Z1606⟩,(R (R Z2590 u82 82) u116 116),Z3359⟩⟩,⟨⟨⟨Z88,Z3690,Z88,Z88⟩,⟨(R u18 Z1108 18),(R (R Z4807 u8 8) u72 72),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u37 Z1880 37),(R (R Z7146 u46 46) u110 110),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2863⟩,⟨⟨Z463,Z3882,Z463,Z463⟩,⟨(R Z1250 u72 72),Z5177,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2157 108),Z7655,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u77 Z650 77),Z4332,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨Z1516,Z5734,Z1516,Z1516⟩,⟨Z2414,(R (R Z7803 u46 46) u110 110),Z2414,Z2414⟩,Z3274⟩,⟨⟨Z809,Z4680,Z809,Z809⟩,⟨Z1641,Z6900,Z1641,Z1641⟩,(R Z2646 u123 123),Z3413⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3754,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1147 u82 82),(R (R Z4838 u8 8) u72 72),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R Z1957 u110 110),Z7248,(R Z1957 u110 110),(R Z1957 u110 110)⟩,Z2900⟩,⟨⟨Z505,(R (R Z4020 u8 8) u72 72),Z505,Z505⟩,⟨(R u27 Z1371 27),Z5421,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2251 108),Z7688,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u77 Z700 77),Z4432,(R u77 Z700 77),(R u77 Z700 77)⟩,⟨Z1540,Z5849,Z1540,Z1540⟩,⟨(R u108 Z2466 108),(R (R (R (R Z7839 u46 46) u52 52) u110 110) u116 116),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3295⟩,⟨⟨(R u18 Z901 18),(R (R Z4740 u8 8) u72 72),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1658,(R (R Z6988 u52 52) u116 116),Z1658,Z1658⟩,Z2766,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z992 18),(R (R Z4768 u8 8) u72 72),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1773,(R (R Z7031 u52 52) u116 116),Z1773,Z1773⟩,Z2804⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3820,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1198 u85 85),(R (R Z4887 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2049,Z7431,Z2049,Z2049⟩,(R u57 Z2947 57)⟩,⟨⟨Z560,Z4116,Z560,Z560⟩,⟨(R u27 Z1404 27),Z5505,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2271 108),(R (R Z7744 u52 52) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u77 Z753 77),Z4556,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨(R u27 Z1571 27),(R (R Z6823 u46 46) u110 110),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2547,Z3317⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3639,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u21 (R u18 Z1096 18) 21),(R (R Z4793 u8 8) u72 72),(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z7122 u46 46) u110 110),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,Z2841⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3861,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R Z1227 u8 8),Z5039,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u121 Z2096 121),(R (R Z7479 u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2979 121)⟩,⟨⟨Z603,Z4252,Z603,Z603⟩,⟨(R u77 Z1483 77),Z5598,(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨Z2386,Z7774,Z2386,Z2386⟩,(R Z3262 u123 123)⟩,⟨⟨Z783,Z4624,Z783,Z783⟩,⟨Z1621,(R (R Z6869 u46 46) u110 110),Z1621,Z1621⟩,Z2594,Z3376⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3707,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u18 Z1112 18),(R (R Z4812 u8 8) u72 72),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u101 Z1891 101),(R (R (R (R Z7159 u46 46) u52 52) u110 110) u116 116),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2873⟩,⟨⟨Z475,(R (R Z3976 u8 8) u72 72),Z475,Z475⟩,⟨Z1307,Z5313,Z1307,Z1307⟩,⟨Z2170,Z7662,Z2170,Z2170⟩,(R u57 Z3111 57)⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4348,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨Z1526,Z5747,Z1526,Z1526⟩,⟨(R Z2429 u103 103),(R (R Z7808 u52 52) u116 116),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3278⟩,⟨⟨Z822,Z4696,Z822,Z822⟩,⟨Z1646,Z6935,Z1646,Z1646⟩,(R u37 Z2714 37),Z3432⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3762,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1156,(R (R Z4855 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u37 Z1962 37),Z7254,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z2907 u116 116)⟩,⟨⟨Z509,(R (R Z4036 u8 8) u72 72),Z509,Z509⟩,⟨(R u91 Z1380 91),Z5441,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2255 108),(R (R Z7699 u46 46) u110 110),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R Z3179 u46 46)⟩,⟨⟨Z708,Z4456,Z708,Z708⟩,⟨Z1544,Z5869,Z1544,Z1544⟩,⟨Z2470,(R (R Z7844 u52 52) u116 116),Z2470,Z2470⟩,Z3300⟩,⟨⟨(R u18 (R Z908 u17 17) 18),(R (R Z4747 u8 8) u72 72),(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6996,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R Z2777 u38 38),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1014 u52 52),(R (R Z4776 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1799,Z7044,Z1799,Z1799⟩,Z2811⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3828,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1202,(R (R Z4899 u8 8) u72 72),Z1202,Z1202⟩,⟨(R (R Z2059 u72 72) u103 103),(R (R Z7449 u52 52) u116 116),(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,(R u57 Z2951 57)⟩,⟨⟨Z582,Z4132,Z582,Z582⟩,⟨(R u91 Z1424 91),Z5510,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2276,(R (R Z7757 u46 46) u110 110),Z2276,Z2276⟩,(R Z3233 u59 59)⟩,⟨⟨Z758,Z4572,Z758,Z758⟩,⟨(R u91 Z1585 91),(R (R Z6835 u52 52) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u18 Z2559 18),Z3326⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3645,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u21 (R u18 Z1100 18) 21),(R (R Z4798 u8 8) u72 72),(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u108 Z1849 108),(R (R Z7133 u52 52) u116 116),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R Z2853 u103 103)⟩,⟨⟨(R u1 Z415 1),Z3866,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1232,Z5077,Z1232,Z1232⟩,⟨Z2117,Z7643,Z2117,Z2117⟩,Z2998⟩,⟨⟨Z608,Z4280,Z608,Z608⟩,⟨Z1502,Z5655,Z1502,Z1502⟩,⟨Z2395,(R (R Z7785 u46 46) u110 110),Z2395,Z2395⟩,Z3266⟩,⟨⟨Z790,Z4648,Z790,Z790⟩,⟨Z1628,(R (R Z6873 u46 46) u110 110),Z1628,Z1628⟩,(R (R Z2618 u52 52) u59 59),Z3384⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1135,(R (R Z4826 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u101 Z1901 101),(R (R Z7167 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2881 u52 52)⟩,⟨⟨Z486,(R (R Z3988 u8 8) u72 72),Z486,Z486⟩,⟨Z1345,Z5336,Z1345,Z1345⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R (R (R Z7674 u46 46) u52 52) u110 110) u116 116),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4372,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨Z1530,Z5751,Z1530,Z1530⟩,⟨(R Z2434 u103 103),(R (R Z7813 u52 52) u116 116),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3282⟩,⟨⟨(R Z827 u72 72),Z4720,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1650,Z6973,Z1650,Z1650⟩,(R u101 Z2729 101),Z3439⟩⟩,⟨⟨⟨Z181,Z3784,Z181,Z181⟩,⟨(R u21 Z1163 21),(R (R Z4862 u8 8) u72 72),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1972 37),(R (R Z7266 u46 46) u110 110),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u27 Z518 27),Z4052,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1390 91),Z5454,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2259 108),(R (R Z7721 u46 46) u110 110),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R Z3184 u46 46)⟩,⟨⟨(R Z723 u110 110),Z4472,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1548,Z6714,Z1548,Z1548⟩,⟨(R u108 Z2480 108),(R (R Z7851 u52 52) u116 116),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3304⟩,⟨⟨(R u27 Z954 27),(R (R Z4752 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7005 u52 52) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2784,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1038 u82 82) u116 116),(R (R Z4784 u8 8) u72 72),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1815,(R (R Z7076 u46 46) u110 110),Z1815,Z1815⟩,Z2827⟩,⟨⟨Z300,Z3835,Z300,Z300⟩,⟨Z1210,(R (R Z4903 u8 8) u72 72),Z1210,Z1210⟩,⟨Z2064,(R (R Z7457 u52 52) u116 116),Z2064,Z2064⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z590 u44 44),Z4168,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1428 91),Z5568,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2313 101),Z7761,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3240⟩,⟨⟨(R u77 Z764 77),Z4588,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u91 Z1592 91),Z6843,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2573,Z3341⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1104 21),(R (R Z4803 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1857,(R (R Z7139 u46 46) u110 110),Z1857,Z1857⟩,(R Z2858 u103 103)⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3875,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1240,Z5111,Z1240,Z1240⟩,⟨(R (R Z2140 u44 44) u46 46),(R (R Z7648 u52 52) u116 116),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨Z612,Z4308,Z612,Z612⟩,⟨Z1511,Z5670,Z1511,Z1511⟩,⟨Z2404,(R (R Z7791 u52 52) u116 116),Z2404,Z2404⟩,Z3270⟩,⟨⟨(R Z799 u8 8),Z4664,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1632,(R (R Z6880 u52 52) u116 116),Z1632,Z1632⟩,(R (R Z2641 u116 116) u123 123),Z3390⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z4832 u8 8) u72 72),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1935 101),(R (R Z7196 u46 46) u110 110),(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z2893⟩,⟨⟨Z498,(R (R Z4004 u8 8) u72 72),Z498,Z498⟩,⟨(R (R Z1357 u82 82) u89 89),Z5371,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u108 Z2203 108),(R (R Z7682 u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z685,Z4404,Z685,Z685⟩,⟨Z1536,Z5834,Z1536,Z1536⟩,⟨Z2445,(R (R Z7835 u46 46) u110 110),Z2445,Z2445⟩,Z3291⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R (R Z4733 u8 8) u72 72),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨Z1654,(R (R Z6978 u52 52) u116 116),Z1654,Z1654⟩,(R u101 Z2740 101),Z3472⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3791,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1182,(R (R Z4867 u8 8) u72 72),Z1182,Z1182⟩,⟨Z2016,(R (R Z7280 u46 46) u110 110),Z2016,Z2016⟩,(R u121 Z2931 121)⟩,⟨⟨(R u91 Z544 91),Z4080,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1396 27),Z5462,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2263 108),(R (R Z7735 u46 46) u110 110),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3195⟩,⟨⟨Z732,Z4516,Z732,Z732⟩,⟨Z1552,(R (R Z6727 u52 52) u116 116),Z1552,Z1552⟩,(R u57 Z2499 57),Z3308⟩,⟨⟨(R u91 Z971 91),(R (R Z4757 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1735 u38 38),(R (R Z7012 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2792,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3569,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z985,(R (R Z4765 u8 8) u72 72),Z985,Z985⟩,⟨Z1762,(R (R Z7025 u46 46) u110 110),Z1762,Z1762⟩,Z2801⟩,⟨⟨(R Z193 u72 72),Z3814,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1195 u85 85),(R (R Z4883 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7289 u52 52) u116 116),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z555 91),Z4100,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1401 27),Z5498,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2268 108),Z7740,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3206⟩,⟨⟨(R Z747 u13 13),Z4544,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u27 Z1565 27),(R (R Z6787 u46 46) u110 110),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u121 Z2529 121),Z3314⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3632,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R (R Z4789 u8 8) u72 72),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨Z1825,Z7113,Z1825,Z1825⟩,Z2834⟩,⟨⟨Z343,Z3858,Z343,Z343⟩,⟨(R Z1224 u8 8),Z4979,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u57 Z2080 57),(R (R Z7476 u46 46) u110 110),(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u108 Z598 108),Z4228,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u21 Z1456 21),Z5591,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2382,(R (R Z7770 u46 46) u110 110),Z2382,Z2382⟩,(R Z3258 u123 123)⟩,⟨⟨Z778,Z4608,Z778,Z778⟩,⟨Z1608,(R (R Z6857 u46 46) u110 110),Z1608,Z1608⟩,(R (R Z2591 u82 82) u116 116),Z3372⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1109,(R (R Z4809 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u37 Z1885 37),Z7147,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2867⟩,⟨⟨Z469,Z3883,Z469,Z469⟩,⟨(R Z1251 u72 72),Z5179,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2158 108),(R (R Z7656 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R u77 Z654 77),Z4336,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1518,Z5735,Z1518,Z1518⟩,⟨Z2418,(R (R (R (R Z7804 u46 46) u52 52) u110 110) u116 116),Z2418,Z2418⟩,Z3275⟩,⟨⟨Z813,Z4684,Z813,Z813⟩,⟨Z1642,(R (R Z6911 u46 46) u110 110),Z1642,Z1642⟩,Z2700,Z3415⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨Z1148,(R (R Z4847 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u37 Z1959 37),(R (R Z7251 u46 46) u110 110),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2901⟩,⟨⟨Z506,(R (R Z4024 u8 8) u72 72),Z506,Z506⟩,⟨(R u27 Z1372 27),Z5427,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2252 108),(R (R Z7691 u46 46) u110 110),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3155⟩,⟨⟨(R u77 Z702 77),Z4436,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1541,Z5850,Z1541,Z1541⟩,⟨(R u108 Z2467 108),(R (R Z7840 u46 46) u110 110),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3297⟩,⟨⟨(R u18 (R Z904 u17 17) 18),(R (R Z4741 u8 8) u72 72),(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6989,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2768,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z1000 18),(R (R Z4769 u8 8) u72 72),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1787,(R (R Z7032 u52 52) u116 116),Z1787,Z1787⟩,Z2805⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3823,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1199,(R (R Z4888 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2051,(R (R Z7438 u46 46) u110 110),Z2051,Z2051⟩,(R u57 Z2948 57)⟩,⟨⟨Z565,Z4120,Z565,Z565⟩,⟨(R u91 Z1421 91),Z5506,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2273 108),(R (R Z7754 u46 46) u110 110),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R Z3210 u110 110)⟩,⟨⟨(R u77 Z754 77),Z4560,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨(R u27 Z1572 27),Z6824,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u18 Z2548 18),Z3319⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1097 21),(R (R Z4795 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1845,(R (R Z7124 u52 52) u116 116),Z1845,Z1845⟩,Z2845⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3862,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1228,Z5053,Z1228,Z1228⟩,⟨(R u121 Z2102 121),(R (R Z7483 u52 52) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u108 Z604 108),Z4256,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5603,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2388,(R (R Z7782 u46 46) u110 110),Z2388,Z2388⟩,(R Z3263 u123 123)⟩,⟨⟨Z784,Z4628,Z784,Z784⟩,⟨Z1622,(R (R (R (R Z6870 u46 46) u52 52) u110 110) u116 116),Z1622,Z1622⟩,Z2606,Z3378⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3708,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u18 Z1113 18),(R (R Z4815 u8 8) u72 72),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u101 Z1892 101),(R (R Z7160 u46 46) u110 110),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2874⟩,⟨⟨Z478,(R (R Z3980 u8 8) u72 72),Z478,Z478⟩,⟨(R u18 Z1321 18),Z5316,(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z2188,(R (R Z7663 u52 52) u116 116),Z2188,Z2188⟩,(R u57 Z3112 57)⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4352,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨Z1527,Z5748,Z1527,Z1527⟩,⟨(R Z2430 u103 103),Z7809,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3279⟩,⟨⟨(R Z824 u72 72),Z4704,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1647,(R (R Z6940 u46 46) u110 110),Z1647,Z1647⟩,(R u37 (R u21 Z2716 21) 37),Z3433⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3763,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1158,(R (R Z4856 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u37 Z1969 37),(R (R Z7259 u46 46) u110 110),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2908 u116 116)⟩,⟨⟨Z510,(R (R Z4040 u8 8) u72 72),Z510,Z510⟩,⟨(R u91 Z1381 91),Z5442,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2256 108),(R (R Z7708 u52 52) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3180⟩,⟨⟨Z709,Z4460,Z709,Z709⟩,⟨Z1545,Z5870,Z1545,Z1545⟩,⟨Z2471,Z7846,Z2471,Z2471⟩,Z3301⟩,⟨⟨(R u18 Z909 18),(R (R Z4748 u8 8) u72 72),(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6997 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R Z2778 u38 38),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1021,(R (R Z4777 u8 8) u72 72),Z1021,Z1021⟩,⟨(R Z1812 u103 103),(R (R Z7047 u46 46) u110 110),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2813⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3829,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1203,(R (R Z4900 u8 8) u72 72),Z1203,Z1203⟩,⟨(R (R Z2060 u72 72) u103 103),Z7450,(R (R Z2060 u72 72) u103 103),(R (R Z2060 u72 72) u103 103)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z587 u44 44),Z4136,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1425 91),Z5521,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2287 37),(R (R Z7758 u46 46) u110 110),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R Z3234 u59 59)⟩,⟨⟨Z759,Z4576,Z759,Z759⟩,⟨(R u91 Z1586 91),Z6839,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u18 Z2560 18),Z3327⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R u18 Z1101 18) 21),(R (R Z4800 u8 8) u72 72),(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨Z1851,Z7135,Z1851,Z1851⟩,(R Z2855 u103 103)⟩,⟨⟨(R (R Z429 u13 13) u25 25),Z3868,(R (R Z429 u13 13) u25 25),(R (R Z429 u13 13) u25 25)⟩,⟨Z1234,Z5081,Z1234,Z1234⟩,⟨Z2126,Z7644,Z2126,Z2126⟩,Z3052⟩,⟨⟨(R u108 Z609 108),Z4288,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1504,Z5656,Z1504,Z1504⟩,⟨Z2398,(R (R Z7786 u46 46) u110 110),Z2398,Z2398⟩,Z3267⟩,⟨⟨Z793,Z4652,Z793,Z793⟩,⟨Z1629,(R (R Z6874 u52 52) u116 116),Z1629,Z1629⟩,Z2632,Z3385⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1136,(R (R Z4827 u8 8) u72 72),Z1136,Z1136⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R Z7168 u52 52) u116 116),(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,Z2887⟩,⟨⟨Z488,(R (R Z3992 u8 8) u72 72),Z488,Z488⟩,⟨(R (R Z1354 u82 82) u89 89),Z5341,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u108 Z2197 108),(R (R Z7675 u46 46) u110 110),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z671,Z4388,Z671,Z671⟩,⟨Z1531,Z5752,Z1531,Z1531⟩,⟨Z2435,(R (R Z7814 u52 52) u116 116),Z2435,Z2435⟩,Z3283⟩,⟨⟨(R Z828 u72 72),Z4724,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1651,Z6974,Z1651,Z1651⟩,(R u101 Z2732 101),Z3463⟩⟩,⟨⟨⟨Z182,Z3786,Z182,Z182⟩,⟨(R u21 Z1164 21),(R (R Z4864 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1973 37),(R (R Z7268 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u27 Z522 27),Z4064,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5457,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2260 108),(R (R Z7723 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3186⟩,⟨⟨Z724,Z4476,Z724,Z724⟩,⟨Z1549,Z6721,Z1549,Z1549⟩,Z2481,Z3305⟩,⟨⟨(R u91 Z964 91),(R (R Z4753 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1712,Z7008,Z1712,Z1712⟩,Z2786,Z3525⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3614,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1039 u82 82) u116 116),(R (R Z4785 u8 8) u72 72),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R Z1817 u103 103),(R (R Z7078 u52 52) u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2829⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3839,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1212,Z4905,Z1212,Z1212⟩,⟨(R u57 Z2067 57),(R (R Z7462 u46 46) u110 110),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z591 u44 44),Z4180,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u91 Z1429 91),Z5583,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2316 101),Z7762,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3245⟩,⟨⟨(R u77 Z765 77),Z4592,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u91 Z1596 91),(R (R Z6844 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2584,Z3351⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1105 21),(R (R Z4804 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u108 Z1859 108),(R (R Z7141 u52 52) u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2859⟩,⟨⟨Z459,Z3876,Z459,Z459⟩,⟨Z1242,Z5123,Z1242,Z1242⟩,⟨(R (R Z2143 u44 44) u46 46),Z7649,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,(R (R (R Z3077 u44 44) u52 52) u59 59)⟩,⟨⟨(R u77 Z645 77),Z4316,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1512,Z5685,Z1512,Z1512⟩,⟨Z2406,(R (R Z7792 u52 52) u116 116),Z2406,Z2406⟩,Z3271⟩,⟨⟨(R Z801 u8 8),Z4668,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1634,Z6892,Z1634,Z1634⟩,(R (R Z2642 u116 116) u123 123),Z3401⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z4834 u8 8) u72 72),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z1937 101),(R (R Z7232 u46 46) u110 110),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2894⟩,⟨⟨Z499,(R (R Z4008 u8 8) u72 72),Z499,Z499⟩,⟨(R (R Z1358 u82 82) u89 89),Z5399,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u108 Z2205 108),(R (R Z7683 u52 52) u116 116),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z688,Z4408,Z688,Z688⟩,⟨Z1537,Z5841,Z1537,Z1537⟩,⟨Z2455,(R (R Z7836 u46 46) u110 110),Z2455,Z2455⟩,Z3292⟩,⟨⟨(R u18 Z894 18),(R (R Z4735 u8 8) u72 72),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1655,Z6979,Z1655,Z1655⟩,(R Z2748 u85 85),Z3475⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3792,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1183,(R (R Z4874 u8 8) u72 72),Z1183,Z1183⟩,⟨Z2019,(R (R Z7281 u46 46) u110 110),Z2019,Z2019⟩,(R u121 Z2932 121)⟩,⟨⟨(R u91 Z546 91),Z4084,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1397 27),Z5463,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2264 108),Z7736,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3197⟩,⟨⟨Z733,Z4520,Z733,Z733⟩,⟨(R u27 Z1554 27),Z6754,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2511 u17 17),Z3310⟩,⟨⟨(R u91 Z973 91),(R (R Z4758 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1737 u38 38),Z7013,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2794,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3570,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z989,(R (R Z4766 u8 8) u72 72),Z989,Z989⟩,⟨Z1763,(R (R Z7026 u46 46) u110 110),Z1763,Z1763⟩,Z2802⟩,⟨⟨Z247,Z3816,Z247,Z247⟩,⟨(R Z1196 u85 85),(R (R Z4885 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z7428 u46 46) u110 110),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u91 Z557 91),Z4108,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1402 27),Z5503,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2269 108),(R (R Z7742 u46 46) u110 110),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u77 Z751 77),Z4548,(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u27 Z1566 27),(R (R Z6789 u52 52) u116 116),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2537,Z3315⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R (R Z4790 u8 8) u72 72),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z1831,(R (R Z7114 u52 52) u116 116),Z1831,Z1831⟩,Z2837⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3859,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1225 u8 8),Z4984,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u57 Z2083 57),(R (R Z7477 u46 46) u110 110),(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u108 Z600 108),Z4232,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1470 u13 13) u25 25),Z5593,(R (R Z1470 u13 13) u25 25),(R (R Z1470 u13 13) u25 25)⟩,⟨Z2383,Z7771,Z2383,Z2383⟩,(R Z3259 u123 123)⟩,⟨⟨Z780,Z4616,Z780,Z780⟩,⟨Z1609,(R (R Z6859 u52 52) u116 116),Z1609,Z1609⟩,(R Z2592 u82 82),Z3373⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3694,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1110,(R (R Z4810 u8 8) u72 72),Z1110,Z1110⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7148 u52 52) u116 116),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2868⟩,⟨⟨Z471,Z3885,Z471,Z471⟩,⟨(R Z1252 u72 72),Z5191,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2159 108),Z7657,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3105⟩,⟨⟨(R u77 Z656 77),Z4340,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨Z1519,Z5736,Z1519,Z1519⟩,⟨Z2424,(R (R Z7805 u46 46) u110 110),Z2424,Z2424⟩,Z3276⟩,⟨⟨Z815,Z4688,Z815,Z815⟩,⟨Z1643,(R (R Z6913 u52 52) u116 116),Z1643,Z1643⟩,(R u37 Z2703 37),Z3418⟩⟩,⟨⟨⟨Z161,Z3757,Z161,Z161⟩,⟨(R u21 Z1151 21),(R (R Z4849 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1960 37),Z7252,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2905⟩,⟨⟨Z507,(R (R Z4028 u8 8) u72 72),Z507,Z507⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5431,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2253 108),(R (R Z7693 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3158⟩,⟨⟨(R u77 Z703 77),Z4444,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1542,Z5858,Z1542,Z1542⟩,⟨(R u108 Z2468 108),(R (R Z7841 u46 46) u110 110),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3298⟩,⟨⟨(R u18 (R Z906 u17 17) 18),(R (R Z4744 u8 8) u72 72),(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6992,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2771,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3577,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 Z1001 18),(R (R Z4770 u8 8) u72 72),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1788,(R (R Z7033 u52 52) u116 116),Z1788,Z1788⟩,Z2806⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3824,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1200 u85 85),(R (R Z4890 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2054,Z7445,Z2054,Z2054⟩,(R u57 Z2949 57)⟩,⟨⟨Z570,Z4127,Z570,Z570⟩,⟨(R u91 Z1422 91),Z5507,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2274 108),(R (R (R (R Z7755 u46 46) u52 52) u110 110) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3211⟩,⟨⟨Z755,Z4564,Z755,Z755⟩,⟨(R u91 Z1580 91),(R (R Z6825 u52 52) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u18 Z2551 18),Z3321⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3642,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u21 Z1098 21),(R (R Z4796 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u108 Z1846 108),(R (R Z7131 u46 46) u110 110),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2847⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3863,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1229,Z5073,Z1229,Z1229⟩,⟨(R u121 Z2106 121),(R (R Z7639 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u108 Z606 108),Z4264,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1500,Z5607,Z1500,Z1500⟩,⟨Z2389,(R (R (R (R Z7783 u46 46) u52 52) u110 110) u116 116),Z2389,Z2389⟩,Z3264⟩,⟨⟨Z787,Z4636,Z787,Z787⟩,⟨Z1626,(R (R Z6871 u46 46) u110 110),Z1626,Z1626⟩,Z2613,Z3380⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3713,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u18 Z1114 18),(R (R Z4819 u8 8) u72 72),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u101 Z1898 101),(R (R Z7161 u46 46) u110 110),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2875⟩,⟨⟨Z482,(R (R Z3984 u8 8) u72 72),Z482,Z482⟩,⟨(R u18 Z1324 18),Z5323,(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R (R Z2193 u44 44) u59 59),Z7664,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4360,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1528,Z5749,Z1528,Z1528⟩,⟨(R Z2432 u103 103),Z7810,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3280⟩,⟨⟨(R Z825 u72 72),Z4712,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1648,(R (R Z6942 u52 52) u116 116),Z1648,Z1648⟩,(R u37 (R u21 Z2719 21) 37),Z3436⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3773,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 Z1160 21),(R (R Z4857 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1970 37),(R (R Z7261 u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2910 u116 116)⟩,⟨⟨Z511,(R (R Z4044 u8 8) u72 72),Z511,Z511⟩,⟨(R u91 Z1387 91),Z5443,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2257 108),(R (R (R (R Z7719 u46 46) u52 52) u110 110) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R Z3181 u46 46)⟩,⟨⟨Z711,Z4464,Z711,Z711⟩,⟨Z1546,Z5871,Z1546,Z1546⟩,⟨(R u108 Z2478 108),(R (R Z7849 u52 52) u116 116),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3302⟩,⟨⟨(R u27 Z941 27),(R (R Z4749 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6998,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2779 u38 38),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R (R Z4780 u8 8) u72 72),Z1032,Z1032⟩,⟨(R Z1813 u103 103),(R (R Z7049 u52 52) u116 116),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2815⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3830,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1206,(R (R Z4901 u8 8) u72 72),Z1206,Z1206⟩,⟨(R (R Z2061 u72 72) u103 103),Z7452,(R (R Z2061 u72 72) u103 103),(R (R Z2061 u72 72) u103 103)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z588 u44 44),Z4140,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1426 91),Z5538,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2290 37),(R (R Z7759 u52 52) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R Z3236 u59 59)⟩,⟨⟨Z760,Z4580,Z760,Z760⟩,⟨(R u91 Z1590 91),Z6840,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u18 Z2561 18),Z3337⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3652,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R u18 Z1102 18) 21),(R (R Z4801 u8 8) u72 72),(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R u108 Z1853 108),Z7136,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R Z2856 u103 103)⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3873,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1236,Z5084,Z1236,Z1236⟩,⟨Z2137,(R (R Z7646 u46 46) u110 110),Z2137,Z2137⟩,(R (R (R Z3073 u44 44) u52 52) u59 59)⟩,⟨⟨(R u108 Z610 108),Z4292,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1505,Z5658,Z1505,Z1505⟩,⟨Z2401,(R (R Z7787 u52 52) u116 116),Z2401,Z2401⟩,Z3268⟩,⟨⟨Z796,Z4656,Z796,Z796⟩,⟨Z1630,(R (R Z6878 u52 52) u116 116),Z1630,Z1630⟩,Z2636,Z3386⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1137,(R (R Z4828 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u101 Z1932 101),(R (R Z7169 u52 52) u116 116),(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z2888⟩,⟨⟨Z496,(R (R Z3996 u8 8) u72 72),Z496,Z496⟩,⟨(R (R Z1355 u82 82) u89 89),Z5352,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u108 Z2198 108),(R (R Z7676 u46 46) u110 110),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z682,Z4396,Z682,Z682⟩,⟨Z1534,Z5785,Z1534,Z1534⟩,⟨Z2443,(R (R (R (R Z7833 u46 46) u52 52) u110 110) u116 116),Z2443,Z2443⟩,Z3284⟩,⟨⟨(R Z829 u72 72),Z4728,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1652,(R (R Z6976 u46 46) u110 110),Z1652,Z1652⟩,(R u101 Z2734 101),Z3469⟩⟩,⟨⟨⟨Z183,Z3787,Z183,Z183⟩,⟨Z1180,(R (R Z4865 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u37 Z1974 37),(R (R Z7278 u46 46) u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u27 Z528 27),Z4068,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1394,Z5460,Z1394,Z1394⟩,⟨(R u108 Z2261 108),(R (R Z7727 u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3188⟩,⟨⟨Z729,Z4500,Z729,Z729⟩,⟨Z1550,Z6723,Z1550,Z1550⟩,(R Z2485 u110 110),Z3306⟩,⟨⟨(R u91 Z967 91),(R (R Z4755 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1726,(R (R Z7010 u46 46) u110 110),Z1726,Z1726⟩,Z2788,Z3545⟩⟩⟩,⟨⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨(R (R Z1041 u82 82) u116 116),(R (R Z4786 u8 8) u72 72),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1818,Z7108,Z1818,Z1818⟩,Z2830⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3840,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1216,Z4937,Z1216,Z1216⟩,⟨(R u57 Z2070 57),(R (R Z7464 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2973 121)⟩,⟨⟨Z592,Z4188,Z592,Z592⟩,⟨(R u91 Z1430 91),Z5587,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 (R u77 Z2317 77) 101),(R (R Z7763 u52 52) u116 116),(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,Z3246⟩,⟨⟨Z770,Z4596,Z770,Z770⟩,⟨(R u91 Z1597 91),Z6845,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2588 u116 116),Z3352⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u18 Z1106 18),(R (R Z4805 u8 8) u72 72),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u108 Z1862 108),Z7143,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2861⟩,⟨⟨Z460,Z3880,Z460,Z460⟩,⟨Z1245,Z5144,Z1245,Z1245⟩,⟨(R u108 Z2145 108),Z7650,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u77 Z647 77),Z4320,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1513,Z5700,Z1513,Z1513⟩,⟨Z2407,(R (R Z7793 u52 52) u116 116),Z2407,Z2407⟩,Z3272⟩,⟨⟨(R Z802 u8 8),Z4672,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1635,(R (R Z6895 u46 46) u110 110),Z1635,Z1635⟩,(R (R Z2644 u116 116) u123 123),Z3403⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1145 u85 85),(R (R Z4836 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1938 101),(R (R Z7242 u46 46) u110 110),(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2895⟩,⟨⟨Z501,(R (R Z4012 u8 8) u72 72),Z501,Z501⟩,⟨(R u27 Z1363 27),Z5414,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2222 u123 123),(R (R Z7684 u52 52) u116 116),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u77 Z698 77),Z4424,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨Z1538,Z5847,Z1538,Z1538⟩,⟨(R (R Z2456 u44 44) u46 46),(R (R (R (R Z7837 u46 46) u52 52) u110 110) u116 116),(R (R Z2456 u44 44) u46 46),(R (R Z2456 u44 44) u46 46)⟩,Z3293⟩,⟨⟨(R u18 Z896 18),(R (R Z4736 u8 8) u72 72),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1656,Z6982,Z1656,Z1656⟩,Z2753,Z3488⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3810,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1184,(R (R Z4875 u8 8) u72 72),Z1184,Z1184⟩,⟨Z2028,(R (R Z7282 u46 46) u110 110),Z2028,Z2028⟩,(R u121 Z2933 121)⟩,⟨⟨(R u91 Z548 91),Z4088,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1398 27),Z5490,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2265 108),(R (R Z7737 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3199⟩,⟨⟨Z734,Z4524,Z734,Z734⟩,⟨(R u27 Z1558 27),Z6755,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u121 Z2516 121),Z3311⟩,⟨⟨(R u91 Z977 91),(R (R Z4761 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1759,(R (R Z7022 u46 46) u110 110),Z1759,Z1759⟩,Z2796,Z3563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25650 ok25650)
