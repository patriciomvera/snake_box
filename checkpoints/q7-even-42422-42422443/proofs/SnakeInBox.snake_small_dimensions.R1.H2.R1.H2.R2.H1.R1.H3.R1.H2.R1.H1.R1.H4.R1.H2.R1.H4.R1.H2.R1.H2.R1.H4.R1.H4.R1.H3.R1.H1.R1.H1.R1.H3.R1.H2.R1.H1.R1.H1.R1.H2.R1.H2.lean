import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s25481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 1333122668064743432) (lf 891811141637423112) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 990909030104334484) (lf 8559982881516640485388) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 991351) (lf 1153043558988234832) (lf 991351) (lf 991351))) (node (node (lf 10134659219) (lf 107215269134380) (lf 10134659219) (lf 10134659219)) (node (lf 1515699) (lf 891800691847618592) (lf 1515699) (lf 1515699)) (node (lf 9371954918371161194702) (lf 7231844334202947633172) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445881518900173848766)) (node (node (lf 1269787) (lf 1144037463741677664) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 16577708126) (lf 4228341807) (lf 4228341807)) (node (lf 131407277777095) (lf 8707755000186771390490) (lf 131407277777095) (lf 131407277777095)) (lf 3195157)) (node (node (lf 999887088878043286) (lf 7084360458003596869660) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 127556839309448) (lf 8781370829800298774536) (lf 127556839309448) (lf 127556839309448)) (node (lf 69826438291503) (lf 13288128572) (lf 69826438291503) (lf 69826438291503)) (lf 3195211))) (node (node (node (lf 4630683653) (lf 16107724944) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723149) (lf 806229005090111500) (lf 59927477723149) (lf 59927477723149)) (node (lf 6376104027) (lf 990868890009960460) (lf 6376104027) (lf 6376104027)) (node (lf 1153058410315284664) (lf 8707863122861712195676) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86321931657363) (lf 1026927929504596020) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825639449) (lf 5369200691) (lf 3825639449) (lf 3825639449)) (node (lf 70925010214945) (lf 8707745989688981749780) (lf 70925010214945) (lf 70925010214945)) (lf 141304359002353)) (node (node (lf 33537319477275) (lf 756690508969213980) (lf 33537319477275) (lf 33537319477275)) (node (lf 70922862567457) (lf 1153057309192093790) (lf 70922862567457) (lf 70922862567457)) (node (lf 136905372803303) (lf 9445777885523826507802) (lf 136905372803303) (lf 136905372803303)) (lf 3277089)) (node (node (lf 10625612834976808796184) (lf 131954818482216) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 14832738501) (lf 9445615746041636225032) (lf 14832738501) (lf 14832738501)) (node (lf 16175194345) (lf 9445624786226239815748) (lf 16175194345) (lf 16175194345)) (lf 3490135))) (node (node (node (lf 1188972292462395396) (lf 878294296783290396) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16174669969) (lf 81369229582356) (lf 16174669969) (lf 16174669969)) (node (lf 68725987057755) (lf 9395896332) (lf 68725987057755) (lf 68725987057755)) (lf 16846250171)) (node (node (lf 10268893331) (lf 963877535526600768) (lf 10268893331) (lf 10268893331)) (node (lf 16711622809) (lf 13154803780) (lf 16711622809) (lf 16711622809)) (node (lf 1053968771944571074) (lf 8560280123490093989908) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 141303956250817)) (node (node (lf 51131384569877) (lf 131953476108340) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728707) (lf 8559919828922833928200) (lf 1728707) (lf 1728707)) (node (lf 9150666052578913616040) (lf 108862389141536) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375413)) (node (node (lf 106113677861009) (lf 131954818678848) (lf 106113677861009) (lf 106113677861009)) (node (lf 14966972615) (lf 127552476479496) (lf 14966972615) (lf 14966972615)) (node (lf 2007267) (lf 8707863109667572662340) (lf 2007267) (lf 2007267)) (lf 3408231))) (node (node (node (lf 147337511141389) (lf 954870333990141982) (lf 147337511141389) (lf 147337511141389)) (node (lf 1482931) (lf 84667764465690) (lf 1482931) (lf 1482931)) (node (lf 9298167940976811344028) (lf 8781650055176219508748) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 139104664527069)) (node (node (lf 10330428900450345598996) (lf 139651400097918) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738221977645) (lf 974928) (lf 35738221977645) (lf 35738221977645)) (node (lf 15906709733) (lf 891797393312808986) (lf 15906709733) (lf 15906709733)) (lf 3383707)) (node (node (lf 990879889489084556) (lf 136355549151352) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736546106338197510) (lf 693629113432489992) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1639378441399517284) (lf 8560280130087163756576) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3350935)) (node (node (lf 3154452519) (lf 1144052859924365436) (lf 3154452519) (lf 3154452519)) (node (lf 1744981) (lf 9445804897225986129928) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 9445723866517553774662) (lf 8389566565) (lf 8389566565)) (lf 3375481)))) (node (node (node (node (lf 548871) (lf 107212988088350) (lf 548871) (lf 548871)) (node (lf 1515689) (lf 9127780360) (lf 1515689) (lf 1515689)) (node (lf 1098999269653250196) (lf 720652910220017676) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2040055) (lf 1071986461069115472) (lf 2040055) (lf 2040055))) (node (node (lf 14161240211) (lf 136352529055788) (lf 14161240211) (lf 14161240211)) (node (lf 2023609) (lf 990879885126164512) (lf 2023609) (lf 2023609)) (node (lf 9371954918370892693662) (lf 882786895388966932) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023841377)) (node (node (lf 10404369013426366930962) (lf 1135032463510175844) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8523341855) (lf 15972810803) (lf 8523341855) (lf 8523341855)) (node (lf 9076843046387410583718) (lf 1062934181703188506) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408153)) (node (node (lf 999903581552459926) (lf 9298167905236374257692) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1486246157188972610) (lf 990866690986704904) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 140203907735783) (lf 14898937916) (lf 140203907735783) (lf 140203907735783)) (lf 3211601))) (node (node (node (lf 188423) (lf 878287699444989976) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 135799081762828) (lf 7449600047) (lf 7449600047)) (node (lf 6376087579) (lf 107761535320076) (lf 6376087579) (lf 6376087579)) (node (lf 8523849851) (lf 8781695135152958406748) (lf 8523849851) (lf 8523849851))) (node (node (lf 117108525703317) (lf 1144021519816441908) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120705081) (lf 2023484) (lf 8120705081) (lf 8120705081)) (node (lf 141302345474209) (lf 8707754996888236507156) (lf 141302345474209) (lf 141302345474209)) (lf 141304358969569)) (node (node (lf 51129237069845) (lf 1116978479159509020) (lf 51129237069845) (lf 51129237069845)) (node (lf 11806492703664705601568) (lf 1071984262649856104) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136905372803301) (lf 10737909792) (lf 136905372803301) (lf 136905372803301)) (lf 3457315)) (node (node (lf 88521357631641) (lf 1135006070465789996) (lf 88521357631641) (lf 88521357631641)) (node (lf 14832738445) (lf 8707754990291166740488) (lf 14832738445) (lf 14832738445)) (node (lf 17248952557) (lf 1071964470836330564) (lf 17248952557) (lf 17248952557)) (lf 3195229))) (node (node (node (lf 110512261111943) (lf 878307490923020316) (lf 110512261111943) (lf 110512261111943)) (node (lf 16174817425) (lf 990873289868673044) (lf 16174817425) (lf 16174817425)) (node (lf 68725987057693) (lf 120955675049996) (lf 68725987057693) (lf 68725987057693)) (lf 70926889492573)) (node (node (lf 10671546515) (lf 131954483134528) (lf 10671546515) (lf 10671546515)) (node (lf 12819325083) (lf 999906881429028932) (lf 12819325083) (lf 12819325083)) (node (lf 64328745951333) (lf 8707863083279293595668) (lf 64328745951333) (lf 64328745951333)) (lf 9482770506747171700928)) (node (node (lf 88521223397525) (lf 1135012668878323776) (lf 88521223397525) (lf 88521223397525)) (node (lf 1459221260487139394) (lf 5682263782215928414216) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15906726115) (lf 990879885126402080) (lf 15906726115) (lf 15906726115)) (lf 3506485)) (node (node (lf 7084274890716363292816) (lf 1135039060378615872) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 184724396580942) (lf 8191345235418162102280) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023651) (lf 8781695121958818873412) (lf 2023651) (lf 2023651)) (lf 3178861))) (node (node (node (lf 13691388045) (lf 1135014319085289502) (lf 13691388045) (lf 13691388045)) (node (lf 11363716799950966136882) (lf 990890334647713818) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1826911) (lf 8781713105571002810380) (lf 1826911) (lf 1826911)) (lf 1153060609606910172)) (node (node (lf 84122774184073) (lf 1117009268907638868) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723839311917) (lf 127551335628880) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443613413) (lf 1062934181703024666) (lf 16443613413) (lf 16443613413)) (lf 3326217)) (node (node (lf 52229017165851) (lf 1144052853481914492) (lf 52229017165851) (lf 52229017165851)) (node (lf 8486430125394151096454) (lf 8117261021547782684680) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104396091627) (lf 9445732852826087604256) (lf 139104396091627) (lf 139104396091627)) (lf 3522881)) (node (node (lf 11745435815) (lf 1112466082901360648) (lf 11745435815) (lf 11745435815)) (node (lf 12544308438262509879364) (lf 81373255860236) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852564533) (lf 8781695123058330501190) (lf 7852564533) (lf 7852564533)) (lf 3473785)))) (node (node (node (node (lf 1597575) (lf 107214867136570) (lf 1597575) (lf 1597575)) (node (lf 15637749897) (lf 1112510063367127048) (lf 15637749897) (lf 15637749897)) (node (lf 122609976631495) (lf 8191075021639542636556) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 129757136912476) (lf 2039929) (lf 2039929))) (node (node (lf 46731190509587) (lf 1026927929101942830) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564823) (lf 1044923081459916832) (lf 1564823) (lf 1564823)) (node (lf 70925010329693) (lf 1044916484390223892) (lf 70925010329693) (lf 70925010329693)) (lf 70927023611969)) (node (node (lf 837756402579759250) (lf 136355549569144) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114341567) (lf 1044956071842349148) (lf 17114341567) (lf 17114341567)) (node (lf 66527500755045) (lf 8191345245313766752282) (lf 66527500755045) (lf 66527500755045)) (lf 3195163)) (node (node (lf 53328528793629) (lf 963857187447603230) (lf 53328528793629) (lf 53328528793629)) (node (lf 1925325) (lf 1071931485487333384) (lf 1925325) (lf 1925325)) (node (lf 9372026984762366017742) (lf 17180917820) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3342673))) (node (node (node (lf 11208302727) (lf 109964250251288) (lf 11208302727) (lf 11208302727)) (node (lf 1958063) (lf 1112511163147206668) (lf 1958063) (lf 1958063)) (node (lf 16846135515) (lf 8707745985290935238668) (lf 16846135515) (lf 16846135515)) (node (lf 8255135803) (lf 8707908159957497610334) (lf 8255135803) (lf 8255135803))) (node (node (lf 954848893111279762) (lf 1008913531397734458) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12953526453) (lf 127555362160700) (lf 12953526453) (lf 12953526453)) (node (lf 140752589668512) (lf 1044916484390387732) (lf 140752589668512) (lf 140752589668512)) (lf 141304358772929)) (node (node (lf 18143888187405) (lf 837756401773658142) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248559295) (lf 5460866824533992112136) (lf 17248559295) (lf 17248559295)) (node (lf 136904835899561) (lf 1071944679626866720) (lf 136904835899561) (lf 136904835899561)) (lf 3457321)) (node (node (lf 123705863954585) (lf 1008923970718318636) (lf 123705863954585) (lf 123705863954585)) (node (lf 6376005711) (lf 990866690986868744) (lf 6376005711) (lf 6376005711)) (node (lf 958547) (lf 129755526299716) (lf 958547) (lf 958547)) (lf 3211615))) (node (node (node (lf 756688309946753158) (lf 1035935127148740636) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 131954281660560) (lf 1062930883906732052) (lf 131954281660560) (lf 131954281660560)) (node (lf 12839492372788973043740) (lf 130851279847436) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 68726792364093)) (node (node (lf 14429642887) (lf 116561655914580) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026797) (lf 1112519962998456388) (lf 35738222026797) (lf 35738222026797)) (node (lf 13134604255219359170628) (lf 9445795896623801139220) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3162371)) (node (node (lf 121506572230805) (lf 139651399680126) (lf 121506572230805) (lf 121506572230805)) (node (lf 125908377215173) (lf 666607517010395144) (lf 125908377215173) (lf 125908377215173)) (node (lf 16846282987) (lf 1153009474127659040) (lf 16846282987) (lf 16846282987)) (lf 3424567)) (node (node (lf 15369412777) (lf 136355549610104) (lf 15369412777) (lf 15369412777)) (node (lf 22549364817) (lf 9445723832432693313544) (lf 22549364817) (lf 22549364817)) (node (lf 2056371) (lf 1062958370958999622) (lf 2056371) (lf 2056371)) (lf 3342701))) (node (node (node (lf 148439304618014) (lf 878307491728326696) (lf 148439304618014) (lf 148439304618014)) (node (lf 16443154581) (lf 1112518860668239898) (lf 16443154581) (lf 16443154581)) (node (lf 52232909938719) (lf 84672327663636) (lf 52232909938719) (lf 52232909938719)) (lf 70927023726687)) (node (node (lf 101715094446217) (lf 131955758227542) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570745373) (lf 135805658841168) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 8117450182627737239578) (lf 1892455) (lf 1892455)) (lf 3260685)) (node (node (lf 2080595991) (lf 954873082366558232) (lf 2080595991) (lf 2080595991)) (node (lf 110514274869385) (lf 8781343808202534502408) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135039063399416036) (lf 8781713116566119088160) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3227973)) (node (node (lf 15503581351) (lf 1112473779482869768) (lf 15503581351) (lf 15503581351)) (node (lf 121510330785989) (lf 8707529812508821061644) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114389) (lf 15838576720) (lf 16712114389) (lf 16712114389)) (lf 3219847)))) (node (node (node (node (lf 1409359877) (lf 116561319952468) (lf 1409359877) (lf 1409359877)) (node (lf 1523886) (lf 1062947927477813256) (lf 1523886) (lf 1523886)) (node (lf 1108003719927611542) (lf 9445453618654073847820) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13872528070710259417144) (lf 129757942218856) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 46732801187861) (lf 878304193998700596) (lf 46732801187861) (lf 46732801187861)) (node (lf 2023575) (lf 107764152565820) (lf 2023575) (lf 2023575)) (node (lf 70925010329633) (lf 107762072190996) (lf 70925010329633) (lf 70925010329633)) (lf 70926620958785)) (node (node (lf 981886983952621714) (lf 1144050657881211000) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114325167) (lf 1062970466325332060) (lf 17114325167) (lf 17114325167)) (node (lf 1621361843598295080) (lf 8707863086577828479002) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3440927)) (node (node (lf 35736342732825) (lf 1080987066475216926) (lf 35736342732825) (lf 35736342732825)) (node (lf 1794243) (lf 8191237149027105013768) (lf 1794243) (lf 1794243)) (node (lf 9372026984762097385646) (lf 1062977062656868412) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3359063))) (node (node (node (lf 891803995751907463) (lf 1116999920173121560) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 11745435793) (lf 720657312225951764) (lf 11745435793) (lf 11745435793)) (node (lf 14967070875) (lf 8191246158425383026700) (lf 14967070875) (lf 14967070875)) (node (lf 16980598971) (lf 9445804950002544263272) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 1135014320964337722) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 129750358917180) (lf 12953526425) (lf 12953526425)) (node (lf 6913024035) (lf 120956211920916) (lf 6913024035) (lf 6913024035)) (lf 141304224686305)) (node (node (lf 51129505521677) (lf 131952670801960) (lf 51129505521677) (lf 51129505521677)) (node (lf 565315) (lf 7305541231908302716936) (lf 565315) (lf 565315)) (node (lf 132506789159081) (lf 8560172043696106668064) (lf 132506789159081) (lf 132506789159081)) (lf 3440943)) (node (node (lf 123705863938201) (lf 9297996781644673400884) (lf 123705863938201) (lf 123705863938201)) (node (lf 647239) (lf 1071931485487497224) (lf 647239) (lf 647239)) (node (lf 679987) (lf 8707854102468317904964) (lf 679987) (lf 679987)) (lf 3391845))) (node (node (node (lf 900812294652559497) (lf 1144021518205829148) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 434227) (lf 98416625942554) (lf 434227) (lf 434227)) (node (lf 139103322218653) (lf 8707854071681992327180) (lf 139103322218653) (lf 139103322218653)) (lf 141304224768221)) (node (node (lf 18143619751945) (lf 126457260564582) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064504349) (lf 1112516664597741638) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906676963) (lf 8117288053041151606810) (lf 15906676963) (lf 15906676963)) (lf 3318163)) (node (node (lf 121506840682637) (lf 1135030261064368224) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026937276964839618) (lf 8559955857719852957704) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1941613) (lf 129753110380576) (lf 1941613) (lf 1941613)) (lf 3359035)) (node (node (lf 15302295720) (lf 1135039062526099552) (lf 15302295720) (lf 15302295720)) (node (lf 14430150867) (lf 8707908112678497615880) (lf 14430150867) (lf 14430150867)) (node (lf 8389599349) (lf 130855172161606) (lf 8389599349) (lf 8389599349)) (lf 3359091))) (node (node (node (lf 10805715085) (lf 1116999921246863400) (lf 10805715085) (lf 10805715085)) (node (lf 974905) (lf 87968916668448) (lf 974905) (lf 974905)) (node (lf 140202833862871) (lf 8707556838504631844884) (lf 140202833862871) (lf 140202833862871)) (lf 141304358887647)) (node (node (lf 828750302635278484) (lf 131956428505155) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362592315) (lf 14764703795) (lf 4362592315) (lf 4362592315)) (node (lf 61029808365639) (lf 8781532969282489057306) (lf 61029808365639) (lf 61029808365639)) (lf 3211535)) (node (node (lf 105014166282395) (lf 9297870667660967264284) (lf 105014166282395) (lf 105014166282395)) (node (lf 110514207752328) (lf 8117288043145546956808) (lf 110514207752328) (lf 110514207752328)) (node (lf 1135039063399366860) (lf 990899676335603772) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3162439)) (node (node (lf 57728185999369) (lf 74774777135112) (lf 57728185999369) (lf 57728185999369)) (node (lf 121510330671253) (lf 7231817308207136849932) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549813) (lf 1062970465587003472) (lf 16980549813) (lf 16980549813)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3309953) (lf 155653) (lf 155653)) (node (lf 1384615) (lf 74772159815688) (lf 1384615) (lf 1384615)) (node (lf 1098999269653364884) (lf 8707556834106585333772) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1040503) (lf 1062977062656868432) (lf 1040503) (lf 1040503))) (node (node (lf 10403094675) (lf 13423370284) (lf 10403094675) (lf 10403094675)) (node (lf 1564857) (lf 87966299349024) (lf 1564857) (lf 1564857)) (node (lf 8265145767599913156766) (lf 87970862596116) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9408965512754617893054)) (node (node (lf 32437673631771) (lf 1035953271707844708) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 16577790056) (lf 4228341791) (lf 4228341791)) (node (lf 131407143526599) (lf 9445624763136495632410) (lf 131407143526599) (lf 131407143526599)) (lf 3227925)) (node (node (lf 8191210140627843104918) (lf 7822284264148849655836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 745551) (lf 9445453616455050592264) (lf 745551) (lf 745551)) (node (lf 13503584176538450182222) (lf 990900775847247932) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3260747))) (node (node (node (lf 1105927) (lf 136352529252472) (lf 1105927) (lf 1105927)) (node (lf 164933992415277) (lf 1112473779751305228) (lf 164933992415277) (lf 164933992415277)) (node (lf 6241869907) (lf 1044912086343712780) (lf 6241869907) (lf 6241869907)) (node (lf 1121531563521933496) (lf 8781650099156684619868) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 99516071190675) (lf 131954483036212) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639541) (lf 491571) (lf 8120639541) (lf 8120639541)) (node (lf 141302345490653) (lf 8781532965983954173972) (lf 141302345490653) (lf 141302345490653)) (lf 141304359002337)) (node (node (lf 51129505521691) (lf 783712106733486108) (lf 51129505521691) (lf 51129505521691)) (node (lf 11806208975238779568160) (lf 1062977062656868403) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 132506789404873) (lf 8781713113267584204826) (lf 132506789404873) (lf 132506789404873)) (lf 3326241)) (node (node (lf 10625756950164884652056) (lf 1144024267790204968) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 15906480325) (lf 108860778528776) (lf 15906480325) (lf 15906480325)) (node (lf 17248952559) (lf 13153992772) (lf 17248952559) (lf 17248952559)) (lf 3539287))) (node (node (node (lf 1188972293469052934) (lf 878297595318222876) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 12953395345) (lf 9932529684) (lf 12953395345) (lf 12953395345)) (node (lf 68725718605909) (lf 1044912086343876620) (lf 68725718605909) (lf 68725718605909)) (lf 16846119099)) (node (node (lf 10671562903) (lf 1008913531800387648) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 16577495108) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 8707854076080038838292) (lf 1876069) (lf 1876069)) (lf 141303956119745)) (node (node (lf 51131384569869) (lf 1135006071808557108) (lf 51131384569869) (lf 51131384569869)) (node (lf 1859779) (lf 8707493781512778776584) (lf 1859779) (lf 1859779)) (node (lf 1925227) (lf 8707755003485306273824) (lf 1925227) (lf 1925227)) (lf 3391797)) (node (node (lf 123705863905425) (lf 1080987068756918336) (lf 123705863905425) (lf 123705863905425)) (node (lf 16040714439) (lf 129751499767816) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 8781650085962545086532) (lf 2007251) (lf 2007251)) (lf 3457383))) (node (node (node (lf 1206988891270258692) (lf 1026927928028200990) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1532083) (lf 10335182874) (lf 1532083) (lf 1532083)) (node (lf 9298167940976811278492) (lf 9445732841830971326476) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9445872513900345131228)) (node (node (lf 10330428896601853558792) (lf 1008922877850550356) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738221977629) (lf 2023504) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443580645) (lf 10335256602) (lf 16443580645) (lf 16443580645)) (lf 3178761)) (node (node (lf 1302559) (lf 138554572406908) (lf 1302559) (lf 1302559)) (node (lf 118210990497927) (lf 7231817306008113594376) (lf 118210990497927) (lf 118210990497927)) (node (lf 1639370194860933164) (lf 8707854082677108604960) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3375425)) (node (node (lf 6912548903) (lf 135802974158899) (lf 6912548903) (lf 6912548903)) (node (lf 51132995625029) (lf 5682263784414951669772) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566549) (lf 8707863110767084290118) (lf 8389566549) (lf 8389566549)) (lf 3408249)))) (node (node (node (node (lf 548883) (lf 107213659177000) (lf 548883) (lf 548883)) (node (lf 1384585) (lf 16577003528) (lf 1384585) (lf 1384585)) (node (lf 1761367) (lf 7231844329804901122060) (lf 1761367) (lf 1761367)) (node (lf 2089207) (lf 1153052355081388112) (lf 2089207) (lf 2089207))) (node (node (lf 7748434236364146507923) (lf 138551552344108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 1112510064977739808) (lf 1564851) (lf 1564851)) (node (lf 9371950412022486253726) (lf 891794094777925652) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023841345)) (node (node (lf 102815008792731) (lf 131956831969382) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575611) (lf 15972884590) (lf 12953575611) (lf 12953575611)) (node (lf 9076870068535266164902) (lf 120956614574106) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490073)) (node (node (lf 1318945) (lf 9371954881531346681884) (lf 1318945) (lf 1318945)) (node (lf 1695949) (lf 999873890375663624) (lf 1695949) (lf 1695949)) (node (lf 132507192058031) (lf 15570108476) (lf 132507192058031) (lf 132507192058031)) (lf 3244369))) (node (node (node (lf 319495) (lf 878300893584719896) (lf 319495) (lf 319495)) (node (lf 1360147564766552102) (lf 12013633548) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 104576584825608357357961242) (lf 8117450174931155845132) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 9445777921807710224476) (lf 8389615675) (lf 8389615675))) (node (node (lf 117110136316053) (lf 878307492936286266) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825541145) (lf 120958292295740) (lf 3825541145) (lf 3825541145)) (node (lf 140752589668572) (lf 9445624759837960749076) (lf 140752589668572) (lf 140752589668572)) (lf 141304358969537)) (node (node (lf 33537051025421) (lf 1134992877669023772) (lf 33537051025421) (lf 33537051025421)) (node (lf 11806492703664705568800) (lf 1153049056546455603) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132506789388489) (lf 990879885126238240) (lf 132506789388489) (lf 132506789388489)) (lf 3375401)) (node (node (lf 88521357631633) (lf 864793387331960876) (lf 88521357631633) (lf 88521357631633)) (node (lf 15906480269) (lf 8781541966586139164680) (lf 15906480269) (lf 15906480269)) (node (lf 17248952553) (lf 1153029265336959044) (lf 17248952553) (lf 17248952553)) (lf 3277149))) (node (node (node (lf 110511187435657) (lf 109964250284060) (lf 110511187435657) (lf 110511187435657)) (node (lf 105564794585232) (lf 1044916485397217300) (lf 105564794585232) (lf 105564794585232)) (node (lf 68725718556701) (lf 122055186694156) (lf 68725718556701) (lf 68725718556701)) (lf 70926889492541)) (node (node (lf 14429642899) (lf 1116999922857476160) (lf 14429642899) (lf 14429642899)) (node (lf 16845856923) (lf 1112511166905303108) (lf 16845856923) (lf 16845856923)) (node (lf 59930430971973) (lf 8707908119275567382548) (lf 59930430971973) (lf 59930430971973)) (lf 9482770506747171569856)) (node (node (lf 88521223397517) (lf 1144019868133081152) (lf 88521223397517) (lf 88521223397517)) (node (lf 1459212463387459588) (lf 5903624711100845686792) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16846266603) (lf 999887084515360800) (lf 16846266603) (lf 16846266603)) (lf 3522869)) (node (node (lf 8265006124671624773784) (lf 1144046259633373248) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 184724396580942) (lf 8560280116893024223240) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023635) (lf 9445777908613570691140) (lf 2023635) (lf 2023635)) (lf 3195245))) (node (node (node (lf 13691486349) (lf 1144021518340046878) (lf 13691486349) (lf 13691486349)) (node (lf 93091568025198314593337364) (lf 1112510064575086618) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 69825498701911) (lf 693635710502256660) (lf 69825498701911) (lf 69825498701911)) (lf 1139548161054703836)) (node (node (lf 88520954929289) (lf 1135023667417153620) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723839311901) (lf 129750358917200) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676933) (lf 1071941381091983386) (lf 15906676933) (lf 15906676933)) (lf 3178765)) (node (node (lf 2214846487) (lf 7084252369413516525592) (lf 2214846487) (lf 2214846487)) (node (lf 8486466154191170060422) (lf 8191047997842755108872) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091621) (lf 8707908125872637149216) (lf 139104396091621) (lf 139104396091621)) (lf 3547567)) (node (node (lf 11342766215) (lf 666607515064238088) (lf 11342766215) (lf 11342766215)) (node (lf 12544200348022960848916) (lf 8117234002149041668108) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7852433461) (lf 14764703824) (lf 7852433461) (lf 7852433461)) (lf 3506553)))) (node (node (node (node (lf 1597587) (lf 107215269789760) (lf 1597587) (lf 1597587)) (node (lf 12416524425) (lf 999873890375589896) (lf 12416524425) (lf 12416524425)) (node (lf 122609976533143) (lf 8560009903114404757516) (lf 122609976533143) (lf 122609976533143)) (node (lf 113643749955258445950943288) (lf 130856648556636) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 29139004497941) (lf 131954482987054) (lf 29139004497941) (lf 29139004497941)) (node (lf 2023615) (lf 1112516662047604768) (lf 2023615) (lf 2023615)) (node (lf 53332690051105) (lf 1062930883168141332) (lf 53332690051105) (lf 53332690051105)) (lf 70926889590881)) (node (node (lf 981871590655615122) (lf 138554572824700) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325103) (lf 1112516666074136668) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498665) (lf 8560280126788628873242) (lf 57731273498665) (lf 57731273498665)) (lf 3277083)) (node (node (lf 35736342749209) (lf 1008893184392396830) (lf 35736342749209) (lf 35736342749209)) (node (lf 1695939) (lf 882780299124572168) (lf 1695939) (lf 1695939)) (node (lf 9372026984762366017710) (lf 1044956066809086012) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3391829))) (node (node (node (lf 13355786375) (lf 954870333587488792) (lf 13355786375) (lf 13355786375)) (node (lf 16040452263) (lf 1112516660705427468) (lf 16040452263) (lf 16040452263)) (node (lf 14832853147) (lf 8781532961585907662860) (lf 14832853147) (lf 14832853147)) (node (lf 17114833147) (lf 8781695136252470034526) (lf 17114833147) (lf 17114833147))) (node (node (lf 954862087250813074) (lf 1035935129162006586) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12416622761) (lf 127551335628860) (lf 12416622761) (lf 12416622761)) (node (lf 140752589652128) (lf 1062930883168305172) (lf 140752589652128) (lf 140752589652128)) (lf 141304224751857)) (node (node (lf 33537319477269) (lf 1008893187614048286) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953526433) (lf 5682227753418909384712) (lf 12953526433) (lf 12953526433)) (node (lf 128108474212521) (lf 107762877497376) (lf 128108474212521) (lf 128108474212521)) (lf 3522857)) (node (node (lf 123705863954577) (lf 1144031961552699436) (lf 123705863954577) (lf 123705863954577)) (node (lf 7449747535) (lf 999873890375827464) (lf 7449747535) (lf 7449747535)) (node (lf 958515) (lf 130855037943876) (lf 958515) (lf 958515)) (lf 3318163))) (node (node (node (lf 900803498022609030) (lf 131954482839580) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1080969475363504272) (lf 1112518860265586708) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 12839492374438441811996) (lf 140746884644876) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 114852675792889672658419772)) (node (node (lf 7895918115861830975622) (lf 117661167542358) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026781) (lf 1153057307447263300) (lf 35738222026781) (lf 35738222026781)) (node (lf 130307766132963) (lf 720660606801412122) (lf 130307766132963) (lf 130307766132963)) (lf 3195139)) (node (node (lf 121506572230797) (lf 1008922874427998292) (lf 121506572230797) (lf 121506572230797)) (node (lf 954875284611965122) (lf 81372987424776) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1958123) (lf 120957017227296) (lf 1958123) (lf 1958123)) (lf 3473719)) (node (node (lf 1474728) (lf 139654084493438) (lf 1474728) (lf 1474728)) (node (lf 5839167571) (lf 8707863076682223829000) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 1153030364848586822) (lf 1859795) (lf 1859795)) (lf 3285391))) (node (node (node (lf 1216014783430770694) (lf 109964250382376) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 1098979476296319124) (lf 1153006175592538138) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825364418591) (lf 8117261028144852451348) (lf 69825364418591) (lf 69825364418591)) (lf 115457138711704186634747966)) (node (node (lf 101715631349897) (lf 1117010368419266646) (lf 101715631349897) (lf 101715631349897)) (node (lf 95509714830349899919687708) (lf 140746078945331) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 57731273482311) (lf 8191237158922709663770) (lf 57731273482311) (lf 57731273482311)) (lf 3293453)) (node (node (lf 6375596059) (lf 1135017067461705752) (lf 6375596059) (lf 6375596059)) (node (lf 128106595147913) (lf 9445426594857286320136) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080994218402152652) (lf 9445804910420125663264) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3260741)) (node (node (lf 1035923583082487942) (lf 720650710592782344) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121510330785941) (lf 8781316788803793485836) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114357) (lf 15972810832) (lf 16712114357) (lf 16712114357)) (lf 3391869)))) (node (node (node (node (lf 4630585349) (lf 123158389719136) (lf 4630585349) (lf 4630585349)) (node (lf 1917102) (lf 1112518859460280328) (lf 1917102) (lf 1917102)) (node (lf 1108007568553853078) (lf 882782497342455820) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956283625) (lf 130857453863016) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 83417800140907063963435012) (lf 878307492533633076) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361316282518) (lf 135802839924796) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010313297) (lf 8117450179329202356244) (lf 70925010313297) (lf 70925010313297)) (lf 14167680482238421270592)) (node (node (lf 1286173) (lf 1144052856904466556) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 1153057309057876060) (lf 17114325151) (lf 17114325151)) (node (lf 132506789404901) (lf 8781650062872800903194) (lf 132506789404901) (lf 132506789404901)) (lf 3490079)) (node (node (lf 53328528777241) (lf 9371954882630858309662) (lf 53328528777241) (lf 53328528777241)) (node (lf 1925315) (lf 8560172030501967134728) (lf 1925315) (lf 1925315)) (node (lf 9372022478413690945710) (lf 1071984262045827132) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3408215))) (node (node (node (lf 1122313) (lf 1135014318682636312) (lf 1122313) (lf 1122313)) (node (lf 16174669993) (lf 135799618633748) (lf 16174669993) (lf 16174669993)) (node (lf 14698569883) (lf 8560181039900245147660) (lf 14698569883) (lf 14698569883)) (lf 17114816747)) (node (node (lf 2080579607) (lf 1144021520219095098) (lf 2080579607) (lf 2080579607)) (node (lf 16711688377) (lf 130849870561340) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 127553281785876) (lf 15504023779) (lf 15504023779)) (lf 141304224686273)) (node (node (lf 51131384602653) (lf 16107307052) (lf 51131384602653) (lf 51131384602653)) (node (lf 581699) (lf 76974940848136) (lf 581699) (lf 581699)) (node (lf 136904835670185) (lf 8707745996286051516448) (lf 136904835670185) (lf 136904835670185)) (lf 3457327)) (node (node (lf 106113677893777) (lf 7822284277342989189172) (lf 106113677893777) (lf 106113677893777)) (node (lf 7449862223) (lf 1152996279988125704) (lf 7449862223) (lf 7449862223)) (node (lf 111830139851395718072385586) (lf 8781641078763290329156) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3457381))) (node (node (node (lf 1155085) (lf 878300893987373086) (lf 1155085) (lf 1155085)) (node (lf 483379) (lf 135800021286938) (lf 483379) (lf 483379)) (node (lf 139103053717661) (lf 8781641047976964751372) (lf 139103053717661) (lf 139103053717661)) (lf 139105067180253)) (node (node (lf 31338296188949) (lf 16107765955) (lf 31338296188949) (lf 31338296188949)) (node (lf 68723570860085) (lf 1062958375723958342) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369789637) (lf 8560009910810986151962) (lf 15369789637) (lf 15369789637)) (lf 3326211)) (node (node (lf 121506572181645) (lf 131956697333860) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 8707529810309797806088) (lf 1630279) (lf 1630279)) (node (lf 59930565189677) (lf 130852622024736) (lf 59930565189677) (lf 59930565189677)) (lf 3440955)) (node (node (lf 1867956) (lf 1144046261780856928) (lf 1867956) (lf 1867956)) (node (lf 14698586323) (lf 8781695088973470040072) (lf 14698586323) (lf 14698586323)) (node (lf 8121131109) (lf 140750776959046) (lf 8121131109) (lf 8121131109)) (lf 3391859))) (node (node (node (lf 10805715081) (lf 1135014319756378152) (lf 10805715081) (lf 10805715081)) (node (lf 417815) (lf 135800423940128) (lf 417815) (lf 417815)) (node (lf 123710025162911) (lf 8781343814799604269076) (lf 123710025162911) (lf 123710025162911)) (lf 9445881521099734106334)) (node (node (lf 828746454143238280) (lf 131956429316192) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592303) (lf 14765416540) (lf 4362592303) (lf 4362592303)) (node (lf 108203214782563847118798886) (lf 9445615755937240875034) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244303)) (node (node (lf 122606352326811) (lf 9371657643955939688476) (lf 122606352326811) (lf 122606352326811)) (node (lf 1044945627757707400) (lf 8191075019440519381000) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 1044942872669356092) (lf 1957999) (lf 1957999)) (lf 3211591)) (node (node (lf 1333122668064743462) (lf 135798813327368) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 134705007206549) (lf 84671790792716) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547861) (lf 1071977664975962192) (lf 16443547861) (lf 16443547861)) (lf 3383707))))) (node (node (node (node (node (lf 548869) (lf 107212585435160) (lf 548869) (lf 548869)) (node (lf 11342766217) (lf 9127223304) (lf 11342766217) (lf 11342766217)) (node (lf 1098995421161226388) (lf 8781343810401557757964) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 974951) (lf 1071984262045827152) (lf 974951) (lf 974951))) (node (node (lf 14161191059) (lf 126456924258348) (lf 14161191059) (lf 14161191059)) (node (lf 1515687) (lf 10737836064) (lf 1515687) (lf 1515687)) (node (lf 9371954918371161194654) (lf 8117288049742616723476) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 2105473)) (node (node (lf 10404224882845128286226) (lf 131956697751652) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4228243487) (lf 15839158380) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266394310) (lf 10335420442) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277077)) (node (node (lf 999903581619609754) (lf 8265105201110486532124) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 876623) (lf 891787497708158984) (lf 876623) (lf 876623)) (node (lf 13503516619794991923246) (lf 655420) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3342667))) (node (node (node (lf 73735) (lf 138551552508028) (lf 73735) (lf 73735)) (node (lf 1433647) (lf 1112477078286237708) (lf 1433647) (lf 1433647)) (node (lf 8255152219) (lf 1071933684510588940) (lf 8255152219) (lf 8255152219)) (node (lf 1153058410315186360) (lf 9445732885811436437596) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 99516339626131) (lf 1116999922052169780) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543145) (lf 1466428) (lf 4362543145) (lf 4362543145)) (node (lf 123710025212065) (lf 9445615752638705991700) (lf 123710025212065) (lf 123710025212065)) (lf 141304359002305)) (node (node (lf 15944730714125) (lf 954848892573876252) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806492703664705601592) (lf 1062977063395098728) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132506789404841) (lf 9445795899922336022554) (lf 132506789404841) (lf 132506789404841)) (lf 3359011)) (node (node (lf 10625756967207516225564) (lf 837768490630152236) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 13758931085) (lf 8117459179931387346952) (lf 13758931085) (lf 13758931085)) (node (lf 141303419347177) (lf 990899676335702084) (lf 141303419347177) (lf 141303419347177)) (lf 3391835))) (node (node (node (lf 1188972293469052932) (lf 878300893853155356) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 16174817449) (lf 9933086740) (lf 16174817449) (lf 16174817449)) (node (lf 68725987057749) (lf 1071933684510752780) (lf 68725987057749) (lf 68725987057749)) (lf 2072701)) (node (node (lf 10268893319) (lf 1026927930309902400) (lf 10268893319) (lf 10268893319)) (node (lf 11585104751533025091634) (lf 990899682174271556) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 57731139264581) (lf 8781641052375011262484) (lf 57731139264581) (lf 57731139264581)) (lf 141303419248833)) (node (node (lf 85837127663781805736280084) (lf 109964048859200) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 8781280757807751200776) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 9445624766435030515744) (lf 7449976939) (lf 7449976939)) (lf 3424565)) (node (node (lf 123708011454617) (lf 9371954901322555981888) (lf 123708011454617) (lf 123708011454617)) (node (lf 16040845519) (lf 130851011411976) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 9445732872617296904260) (lf 2007219) (lf 2007219)) (lf 3539303))) (node (node (node (lf 10470162573) (lf 131954482855966) (lf 10470162573) (lf 10470162573)) (node (lf 1466515) (lf 12013748250) (lf 1466515) (lf 1466515)) (node (lf 9298154428528259072156) (lf 8707908114877520871436) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 1153060609606975724)) (node (node (lf 10330428900450345598984) (lf 1026937276360065108) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723839311925) (lf 135804584968272) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638241477) (lf 990876586591354906) (lf 15638241477) (lf 15638241477)) (lf 3211529)) (node (node (lf 18144022454295) (lf 139654084034686) (lf 18144022454295) (lf 18144022454295)) (node (lf 8486466157489772093634) (lf 7305604282303086018568) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1639378441399517228) (lf 8781641058972081029152) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3408193)) (node (node (lf 3154436131) (lf 630578718045208584) (lf 3154436131) (lf 3154436131)) (node (lf 64327672045637) (lf 666609714691473420) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566517) (lf 9445732873716808532038) (lf 8389566517) (lf 8389566517)) (lf 3424633)))) (node (node (node (node (lf 9518817198302440767492) (lf 107214061830190) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1908905) (lf 990866690986631176) (lf 1908905) (lf 1908905)) (node (lf 52232641470535) (lf 87970325725196) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023655) (lf 122060555403356) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 878307492130979886) (lf 1220629) (lf 1220629)) (node (lf 1466519) (lf 999887084515123232) (lf 1466519) (lf 1466519)) (node (lf 1843297) (lf 9932603412) (lf 1843297) (lf 1843297)) (lf 70927023808609)) (node (node (lf 102814874558611) (lf 1117019164512288870) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575599) (lf 999920075568562268) (lf 12953575599) (lf 12953575599)) (node (lf 9076870067985174806694) (lf 129752707727386) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522841)) (node (node (lf 18144022470681) (lf 1080990364875931676) (lf 18144022470681) (lf 18144022470681)) (node (lf 1679555) (lf 1044909887320457224) (lf 1679555) (lf 1679555)) (node (lf 140203907735727) (lf 15838576700) (lf 140203907735727) (lf 140203907735727)) (lf 3260753))) (node (node (node (lf 581639) (lf 878304192119652376) (lf 581639) (lf 581639)) (node (lf 1433767) (lf 16577036300) (lf 1433767) (lf 1433767)) (node (lf 14967087323) (lf 8191237151226128269324) (lf 14967087323) (lf 14967087323)) (node (lf 8523833451) (lf 8781713149551467921500) (lf 8523833451) (lf 8523833451))) (node (node (lf 117110136348821) (lf 109964250529850) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639529) (lf 135804450734140) (lf 8120639529) (lf 8120639529)) (node (lf 123709958095008) (lf 9932767252) (lf 123709958095008) (lf 123709958095008)) (lf 141304358904033)) (node (node (lf 51129237069837) (lf 86871082631198) (lf 51129237069837) (lf 51129237069837)) (node (lf 11806492703664571351072) (lf 1153049056546578536) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 132506789388457) (lf 1044923081459990560) (lf 132506789388457) (lf 132506789388457)) (lf 3408169)) (node (node (lf 123705863954589) (lf 1135009369000722476) (lf 123705863954589) (lf 123705863954589)) (node (lf 1695823) (lf 9445624753240890982408) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837160) (lf 120959433146436) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3342685))) (node (node (node (lf 110512261177481) (lf 954870333855924252) (lf 110512261177481) (lf 110512261177481)) (node (lf 131954281660584) (lf 1112516661242298388) (lf 131954281660584) (lf 131954281660584)) (node (lf 12839366271999406669852) (lf 127552744914956) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889361469)) (node (node (lf 10671546503) (lf 1135014321366990912) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372998078618) (lf 1044942877702815812) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 64328745918533) (lf 8781695095570539806740) (lf 64328745918533) (lf 64328745918533)) (lf 9482770506746634698944)) (node (node (lf 121506840682651) (lf 126457260146790) (lf 121506840682651) (lf 121506840682651)) (node (lf 1459221259480481796) (lf 666607515668217864) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941739) (lf 1044923081460154400) (lf 1941739) (lf 1941739)) (lf 3359031)) (node (node (lf 8265006124671624741008) (lf 131956697792612) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 22549241934) (lf 8707854069482969071624) (lf 22549241934) (lf 22549241934)) (node (lf 2056419) (lf 8781713136357328388164) (lf 2056419) (lf 2056419)) (lf 3244397))) (node (node (node (lf 148439304486918) (lf 107213658357800) (lf 148439304486918) (lf 148439304486918)) (node (lf 11363716797751741530132) (lf 1044919782925033498) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332690001951) (lf 7231817312605183361044) (lf 53332690001951) (lf 53332690001951)) (lf 1153060609204256988)) (node (node (lf 88520954912905) (lf 1144030866671910996) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723570810925) (lf 135805524607056) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443547845) (lf 882790194729222170) (lf 16443547845) (lf 16443547845)) (lf 3195149)) (node (node (lf 4228128799) (lf 7084360455804573614104) (lf 4228128799) (lf 4228128799)) (node (lf 8486466157489704943750) (lf 8559982879317617229832) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127590605) (lf 8781695102167609573408) (lf 139104127590605) (lf 139104127590605)) (lf 3178821)) (node (node (lf 15503532199) (lf 806225706286743560) (lf 15503532199) (lf 15503532199)) (node (lf 12544308438262509879316) (lf 8191020978444014092300) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980582645) (lf 14898937936) (lf 16980582645) (lf 16980582645)) (lf 3539321)))) (node (node (node (node (lf 13020315782) (lf 13423370384) (lf 13020315782) (lf 13020315782)) (node (lf 15637881001) (lf 1112511162878771208) (lf 15637881001) (lf 15637881001)) (node (lf 1108007568553951430) (lf 8707583855704349605900) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710259515448) (lf 129757271130206) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 46731190542357) (lf 1116999921649516590) (lf 46731190542357) (lf 46731190542357)) (node (lf 1368215) (lf 1112518861070893088) (lf 1368215) (lf 1368215)) (node (lf 70925010329681) (lf 1071938082557100052) (lf 70925010329681) (lf 70925010329681)) (lf 70926889590849)) (node (node (lf 981886983952629915) (lf 139654084452478) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 1062970465587003443) (lf 12819325087) (lf 12819325087)) (node (lf 66527500754985) (lf 8707854079378573721626) (lf 66527500754985) (lf 66527500754985)) (lf 3326235)) (node (node (lf 53328528793625) (lf 1144001175226777630) (lf 53328528793625) (lf 53328528793625)) (node (lf 1794255) (lf 107761266884616) (lf 1794255) (lf 1794255)) (node (lf 8855513644349823500462) (lf 1062970465587003452) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473749))) (node (node (node (lf 13355901063) (lf 1026927927625547800) (lf 13355901063) (lf 13355901063)) (node (lf 16040583343) (lf 1112518859728715788) (lf 16040583343) (lf 16040583343)) (node (lf 14967070931) (lf 9445615748240659480588) (lf 14967070931) (lf 14967070931)) (node (lf 16980599019) (lf 8781713150650979549278) (lf 16980599019) (lf 16980599019))) (node (node (lf 954862087519248530) (lf 131954483085370) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12416622745) (lf 135805256138812) (lf 12416622745) (lf 12416622745)) (node (lf 6913040483) (lf 1071938082557263892) (lf 6913040483) (lf 6913040483)) (lf 141304224751841)) (node (node (lf 51129505521685) (lf 131951999713310) (lf 51129505521685) (lf 51129505521685)) (node (lf 17248559265) (lf 5903588682303826657288) (lf 17248559265) (lf 17248559265)) (node (lf 136905372803273) (lf 8117450185926272122912) (lf 136905372803273) (lf 136905372803273)) (lf 3375405)) (node (node (lf 123708011454623) (lf 1144037459110920236) (lf 123708011454623) (lf 123708011454623)) (node (lf 663631) (lf 1044909887320621064) (lf 663631) (lf 663631)) (node (lf 1007715) (lf 140750642741316) (lf 1007715) (lf 1007715)) (lf 3514795))) (node (node (node (lf 900812294115631238) (lf 1116999920441557020) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 131954281611408) (lf 1153002877057654804) (lf 131954281611408) (lf 131954281611408)) (node (lf 139103322218709) (lf 8191345237617185357836) (lf 139103322218709) (lf 139103322218709)) (lf 114852675792889672658288700)) (node (node (lf 1253401) (lf 123158725681248) (lf 1253401) (lf 1253401)) (node (lf 68723839311931) (lf 990900775847247923) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241507) (lf 7231844337501482516506) (lf 15638241507) (lf 15638241507)) (lf 3227907)) (node (node (lf 88521223348365) (lf 1135023663994601556) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026932878649893058) (lf 8117233999950018412552) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925347) (lf 122056528871456) (lf 1925347) (lf 1925347)) (lf 3506487)) (node (node (lf 15302295720) (lf 1144052857240010876) (lf 15302295720) (lf 15302295720)) (node (lf 6107603027) (lf 8781650052977196253192) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 120959567364166) (lf 1859763) (lf 1859763)) (lf 3309935))) (node (node (node (lf 88520417976457) (lf 1026927928699289640) (lf 88520417976457) (lf 88520417976457)) (node (lf 516153) (lf 1153006175593095194) (lf 516153) (lf 516153)) (node (lf 105785658228184424664186958) (lf 8191048004439824875540) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 115457138711704186634616894)) (node (node (lf 6789122479188201341064) (lf 1135024766928781398) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 95509714830349899919622172) (lf 140746079264848) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 61029942616135) (lf 8560172040397571784730) (lf 61029942616135) (lf 61029942616135)) (lf 3326221)) (node (node (lf 86441664369572614550798358) (lf 7895918118056491204636) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 128106595131529) (lf 720650711196762120) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135039063399416012) (lf 891820483057057852) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3293509)) (node (node (lf 1384489) (lf 74770817638408) (lf 1384489) (lf 1384489)) (node (lf 117112149942421) (lf 5903651734897633214476) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549861) (lf 17180917840) (lf 16980549861) (lf 16980549861)) (lf 3416479)))) (node (node (node (node (lf 1409392645) (lf 125357412974692) (lf 1409392645) (lf 1409392645)) (node (lf 1917114) (lf 1071931485487259656) (lf 1917114) (lf 1917114)) (node (lf 9076798001593970114710) (lf 891789696731414540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284712) (lf 130857722298476) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 83418980840616371454885892) (lf 109964250480692) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543157) (lf 108856349261875) (lf 4362543157) (lf 4362543157)) (node (lf 53332555735073) (lf 8191237155624174780436) (lf 53332555735073) (lf 53332555735073)) (lf 14167680481138641207360)) (node (node (lf 18143888236565) (lf 1134990678645768216) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 1062971565098647603) (lf 1581121) (lf 1581121)) (node (lf 136904835916005) (lf 8707908122574102265882) (lf 136904835916005) (lf 136904835916005)) (lf 3178785)) (node (node (lf 53330676293661) (lf 1144046257351671838) (lf 53330676293661) (lf 53330676293661)) (node (lf 1925339) (lf 8707745983091911983112) (lf 1925339) (lf 1925339)) (node (lf 141303419363565) (lf 108864805060676) (lf 141303419363565) (lf 141303419363565)) (lf 3424599))) (node (node (node (lf 9740061028098481635332) (lf 1144021517937393688) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12953444497) (lf 1112496870032703508) (lf 12953444497) (lf 12953444497)) (node (lf 16846119067) (lf 8707754992490189996044) (lf 16846119067) (lf 16846119067)) (lf 17114816731)) (node (node (lf 5838675991) (lf 109964250579008) (lf 5838675991) (lf 5838675991)) (node (lf 12416524441) (lf 135805658841148) (lf 12416524441) (lf 12416524441)) (node (lf 15772459235) (lf 129752305074196) (lf 15772459235) (lf 15772459235)) (lf 141304224555201)) (node (node (lf 33537050976269) (lf 139647641436204) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 8117197971152999383048) (lf 1614019) (lf 1614019)) (node (lf 9150666052579048063144) (lf 8781532972581023940640) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3506479)) (node (node (lf 123705863938193) (lf 9298023803242437673012) (lf 123705863938193) (lf 123705863938193)) (node (lf 778319) (lf 120955406614536) (lf 778319) (lf 778319)) (node (lf 2023669) (lf 9445723865418042146884) (lf 2023669) (lf 2023669)) (lf 3539301))) (node (node (node (lf 147336437276676) (lf 878307491057238046) (lf 147336437276676) (lf 147336437276676)) (node (lf 417827) (lf 882803943590625306) (lf 417827) (lf 417827)) (node (lf 9298167940976811344076) (lf 9445723834631716569100) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224719085)) (node (node (lf 31337759285257) (lf 136352865214584) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860077) (lf 655411) (lf 68723570860077) (lf 68723570860077)) (node (lf 134706081112293) (lf 8707583863400931000346) (lf 134706081112293) (lf 134706081112293)) (lf 3514795)) (node (node (lf 720662262378037388) (lf 131956831551590) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736550504854511682) (lf 8781316786604770230280) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68726792478765) (lf 140748226822176) (lf 68726792478765) (lf 68726792478765)) (lf 3506491)) (node (node (lf 1368103) (lf 1135043461646352504) (lf 1368103) (lf 1368103)) (node (lf 14698602707) (lf 9445777875628221857800) (lf 14698602707) (lf 14698602707)) (node (lf 8121131093) (lf 8191345269503022563398) (lf 8121131093) (lf 8121131093)) (lf 3539315))) (node (node (node (lf 87970662154376) (lf 107214463729708) (lf 87970662154376) (lf 87970662154376)) (node (lf 974887) (lf 882793492458659872) (lf 974887) (lf 974887)) (node (lf 140202833862815) (lf 9445426601454356086804) (lf 140202833862815) (lf 140202833862815)) (lf 9445881521099734106302)) (node (node (lf 828750302635278472) (lf 1117015865977405536) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362592287) (lf 16577691740) (lf 4362592287) (lf 4362592287)) (node (lf 108203214755541699262988326) (lf 108861986488346) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3260687)) (node (node (lf 122608365592731) (lf 1080956280014962716) (lf 122608365592731) (lf 122608365592731)) (node (lf 1044945627757707400) (lf 8560009900915381501960) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 61030076833839) (lf 1071964470836232252) (lf 61030076833839) (lf 61030076833839)) (lf 3227975)) (node (node (lf 1333122667058085896) (lf 882803942382665736) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 134704470204565) (lf 8117261023746805940236) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547829) (lf 1153042459476590672) (lf 16443547829) (lf 16443547829)) (lf 3408255))))) (node (node (node (node (node (lf 155655) (lf 107212853870620) (lf 155655) (lf 155655)) (node (lf 11342766217) (lf 12013600776) (lf 11342766217) (lf 11342766217)) (node (lf 9003002017000365523092) (lf 9445426597056309575692) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974935) (lf 1153049056546455632) (lf 974935) (lf 974935))) (node (node (lf 10403111059) (lf 16107724844) (lf 10403111059) (lf 10403111059)) (node (lf 1515671) (lf 12013797408) (lf 1515671) (lf 1515671)) (node (lf 9371954918371161129118) (lf 8560009907512451268628) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023841401)) (node (node (lf 10404368998033204142098) (lf 1117018065000661092) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8523341871) (lf 16577822828) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394278) (lf 999883785980477466) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375385)) (node (node (lf 999903581619609750) (lf 9371909845535072895004) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 876635) (lf 9127297032) (lf 876635) (lf 876635)) (node (lf 13503584176538449985582) (lf 14764703804) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3178833))) (node (node (node (lf 4764803079) (lf 139651064135806) (lf 4764803079) (lf 4764803079)) (node (lf 7449468967) (lf 76969840893964) (lf 7449468967) (lf 7449468967)) (node (lf 6241869851) (lf 882782498147827724) (lf 6241869851) (lf 6241869851)) (node (lf 2056315) (lf 8707908158857985982556) (lf 2056315) (lf 2056315))) (node (node (lf 99516339658901) (lf 1135014320561684532) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543129) (lf 974908) (lf 4362543129) (lf 4362543129)) (node (lf 141302345490593) (lf 108861583835156) (lf 141302345490593) (lf 141302345490593)) (lf 141304358969585)) (node (node (lf 33537051025429) (lf 1008892088102420508) (lf 33537051025429) (lf 33537051025429)) (node (lf 96718788228421268288241696) (lf 1112518865902731368) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835915977) (lf 882793492458733600) (lf 136904835915977) (lf 136904835915977)) (lf 3391779)) (node (node (lf 10625756967207516209176) (lf 864790088797028396) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 15906611405) (lf 8560181037701221892104) (lf 15906611405) (lf 15906611405)) (node (lf 16175177961) (lf 1044942872669454404) (lf 16175177961) (lf 16175177961)) (lf 3178845))) (node (node (node (lf 110511187370119) (lf 878304192388087836) (lf 110511187370119) (lf 110511187370119)) (node (lf 16174620817) (lf 990890334245060628) (lf 16174620817) (lf 16174620817)) (node (lf 53332555767837) (lf 1152998479011381260) (lf 53332555767837) (lf 53332555767837)) (lf 70926889607277)) (node (node (lf 14429659287) (lf 1035935129564659776) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665754) (lf 1112510067393658948) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 59930162520133) (lf 9445723839029763080212) (lf 59930162520133) (lf 59930162520133)) (lf 9482770506747171700960)) (node (node (lf 85837127663781805736280076) (lf 131954281414720) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 55531042021381) (lf 9445363544462503018504) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040960235) (lf 10738073632) (lf 16040960235) (lf 16040960235)) (lf 3473717)) (node (node (lf 123708011454609) (lf 1117024661869101120) (lf 123708011454609) (lf 123708011454609)) (node (lf 130856783569094) (lf 140746616209416) (lf 130856783569094) (lf 130856783569094)) (node (lf 2056439) (lf 8707908145663846449220) (lf 2056439) (lf 2056439)) (lf 3309929))) (node (node (node (lf 112160656195725) (lf 1116999920575774750) (lf 112160656195725) (lf 112160656195725)) (node (lf 1482805) (lf 10335739930) (lf 1482805) (lf 1482805)) (node (lf 9298167940976408625308) (lf 9445777877827245113356) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 1153060609606975708)) (node (node (lf 88520954929301) (lf 131955624009812) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738221912093) (lf 127550328799283) (lf 35738221912093) (lf 35738221912093)) (node (lf 134706081079493) (lf 1044919782925107226) (lf 134706081079493) (lf 134706081079493)) (lf 3227913)) (node (node (lf 2214846491) (lf 1135043455203901560) (lf 2214846491) (lf 2214846491)) (node (lf 7896134315035445444742) (lf 84671522357256) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788191944845590572) (lf 9445723845626832846880) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3440961)) (node (node (lf 6912598055) (lf 806221308240166920) (lf 6912598055) (lf 6912598055)) (node (lf 51132995510293) (lf 7231790286609372577804) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852564565) (lf 8707908146763358076998) (lf 7852564565) (lf 7852564565)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 107214464483380) (lf 1204359) (lf 1204359)) (node (lf 12416524425) (lf 990890333439754248) (lf 12416524425) (lf 12416524425)) (node (lf 12618104422856248672278) (lf 8117288045344570212364) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023639) (lf 127558113624156) (lf 2023639) (lf 2023639))) (node (node (lf 46730922074131) (lf 109964250431534) (lf 46730922074131) (lf 46730922074131)) (node (lf 1564839) (lf 1112511164489383968) (lf 1564839) (lf 1564839)) (node (lf 53332690051153) (lf 990873288056471572) (lf 53332690051153) (lf 53332690051153)) (lf 70927023808577)) (node (node (lf 120409073901723) (lf 1135033563021803622) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575583) (lf 1112511168515915868) (lf 12953575583) (lf 12953575583)) (node (lf 1908841) (lf 130852219371546) (lf 1908841) (lf 1908841)) (lf 3162395)) (node (node (lf 35736342749213) (lf 1117024659453181980) (lf 35736342749213) (lf 35736342749213)) (node (lf 1794253) (lf 1062924286098374664) (lf 1794253) (lf 1794253)) (node (lf 140203773452463) (lf 15972810812) (lf 140203773452463) (lf 140203773452463)) (lf 3293521))) (node (node (node (lf 10134560903) (lf 878307490654584856) (lf 10134560903) (lf 10134560903)) (node (lf 1564847) (lf 1112510063635562508) (lf 1564847) (lf 1564847)) (node (lf 14832853203) (lf 8560172032700990390284) (lf 14832853203) (lf 14832853203)) (node (lf 8523833435) (lf 9445795936206219739228) (lf 8523833435) (lf 8523833435))) (node (node (lf 810733705035423890) (lf 954870335869190202) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8120639513) (lf 127550328635443) (lf 8120639513) (lf 8120639513)) (node (lf 1153045214564941984) (lf 999880487445594132) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358904001)) (node (node (lf 51131384569883) (lf 810734804009386014) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953575585) (lf 1153057310265835630) (lf 12953575585) (lf 12953575585)) (node (lf 136904835899593) (lf 1062937480237908000) (lf 136904835899593) (lf 136904835899593)) (lf 3424553)) (node (node (lf 106113677910169) (lf 1135012667535654956) (lf 106113677910169) (lf 106113677910169)) (node (lf 5436465223) (lf 9127460872) (lf 5436465223) (lf 5436465223)) (node (lf 1007733) (lf 122058944790596) (lf 1007733) (lf 1007733)) (lf 3162463))) (node (node (node (lf 110512261243017) (lf 1008913529384468508) (lf 110512261243017) (lf 110512261243017)) (node (lf 131953073651856) (lf 1062947928283119636) (lf 131953073651856) (lf 131953073651856)) (node (lf 12839492374438441861148) (lf 129751768203276) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 68727329366109)) (node (node (lf 14429708439) (lf 1144021520621748288) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026805) (lf 1112516664463523908) (lf 35738222026805) (lf 35738222026805)) (node (lf 13134604257418583777378) (lf 8781713109969049321492) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 9482770504547611443392)) (node (node (lf 86322065875085) (lf 138551888052348) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910645915652) (lf 7305577260705321746440) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943843) (lf 1062937480238071840) (lf 16040943843) (lf 16040943843)) (lf 3408183)) (node (node (lf 1306097771362959395) (lf 131956832010342) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 184724396580942) (lf 8781641045777941495816) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056403) (lf 13288210502) (lf 2056403) (lf 2056403)) (lf 3309933))) (node (node (node (lf 148439304617990) (lf 878304193193394216) (lf 148439304617990) (lf 148439304617990)) (node (lf 12416622741) (lf 1112516661644951578) (lf 12416622741) (lf 12416622741)) (node (lf 69825498701855) (lf 693635711844433940) (lf 69825498701855) (lf 69825498701855)) (lf 2089087)) (node (node (lf 101715631349909) (lf 1008923977362178134) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723570810909) (lf 130853897093200) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003074085041039229124) (lf 107762474844186) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3244301)) (node (node (lf 6375612447) (lf 7822284261949826400280) (lf 6375612447) (lf 6375612447)) (node (lf 128106595147973) (lf 8707556831907562078216) (lf 128106595147973) (lf 128106595147973)) (node (lf 9298240007368016167116) (lf 9445777888822361391136) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3195205)) (node (node (lf 11745419399) (lf 693629112828510216) (lf 11745419399) (lf 11745419399)) (node (lf 12544308438262509764628) (lf 8559955859918876213260) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712114405) (lf 15570108496) (lf 16712114405) (lf 16712114405)) (lf 3187075)))) (node (node (node (node (lf 872488965) (lf 116557896908867) (lf 872488965) (lf 872488965)) (node (lf 15637749897) (lf 1112516660436992008) (lf 15637749897) (lf 15637749897)) (node (lf 1108007568553951382) (lf 8781370831999322030092) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872496543863466164280) (lf 130856782774366) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 46732801155093) (lf 1135014320159031342) (lf 46732801155093) (lf 46732801155093)) (node (lf 2023591) (lf 1071944679626792992) (lf 2023591) (lf 2023591)) (node (lf 53332689952801) (lf 7305793440084505690132) (lf 53332689952801) (lf 53332689952801)) (lf 70926889394241)) (node (node (lf 981886983818403986) (lf 1135043458626453624) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325179) (lf 1062970470351863900) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738601) (lf 8781641055673546145818) (lf 66527500738601) (lf 66527500738601)) (lf 3490077)) (node (node (lf 53330676293663) (lf 8265006123018195828766) (lf 53330676293663) (lf 53330676293663)) (node (lf 1925327) (lf 8117450172732132589576) (lf 1925327) (lf 1925327)) (node (lf 9372026984762365821102) (lf 1071977664975962172) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3490133))) (node (node (node (lf 13356032135) (lf 131954482806808) (lf 13356032135) (lf 13356032135)) (node (lf 12953444521) (lf 1153057303689166860) (lf 12953444521) (lf 12953444521)) (node (lf 16846151899) (lf 108861046964236) (lf 16846151899) (lf 16846151899)) (node (lf 16980599003) (lf 8781713156148537688168) (lf 16980599003) (lf 16980599003))) (node (node (lf 954862087519273109) (lf 1116999922454822970) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16711622837) (lf 129749620326451) (lf 16711622837) (lf 16711622837)) (node (lf 6778806307) (lf 1153002877057892372) (lf 6778806307) (lf 6778806307)) (lf 141304224751809)) (node (node (lf 33537319477261) (lf 1134993977180651550) (lf 33537319477261) (lf 33537319477261)) (node (lf 1153027620231119008) (lf 630578718649188360) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136905372803241) (lf 8191237162221244547104) (lf 136905372803241) (lf 136905372803241)) (lf 3391789)) (node (node (lf 106113677893785) (lf 7084387492795500675124) (lf 106113677893785) (lf 106113677893785)) (node (lf 7449731143) (lf 1062924286098538504) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 8560280149878373056580) (lf 811091) (lf 811091)) (lf 3375461))) (node (node (node (lf 900812294652502150) (lf 1135014318951071772) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1466419) (lf 1153002877058211860) (lf 1466419) (lf 1466419)) (node (lf 123709890928797) (lf 8560280119092047478796) (lf 123709890928797) (lf 123709890928797)) (lf 141304224768237)) (node (node (lf 13745439023113) (lf 125357748936804) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064504365) (lf 999907975236206643) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307497681093) (lf 87971265249306) (lf 130307497681093) (lf 130307497681093)) (lf 3252619)) (node (node (lf 121506840682645) (lf 131956428898400) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026937276696404162) (lf 8191020976244990836744) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2056427) (lf 127554087092256) (lf 2056427) (lf 2056427)) (lf 3522871)) (node (node (lf 1867944) (lf 1117024664016584800) (lf 1867944) (lf 1867944)) (node (lf 6107619411) (lf 9445732839631948070920) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056518695862450) (lf 129755660517446) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3482023))) (node (node (node (lf 9731940489) (lf 131954482937896) (lf 9731940489) (lf 9731940489)) (node (lf 466983) (lf 87964957171744) (lf 466983) (lf 466983)) (node (lf 105785658228184424664121374) (lf 8559982885914686996500) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358985951)) (node (node (lf 720660063086346376) (lf 1026943873429831776) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 95509714830349899516968988) (lf 140754065293392) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 57731273252903) (lf 8707745992987516633114) (lf 57731273252903) (lf 57731273252903)) (lf 3162383)) (node (node (lf 88521357615255) (lf 8264852999531353325596) (lf 88521357615255) (lf 88521357615255)) (node (lf 127556839325892) (lf 87970057289736) (lf 127556839325892) (lf 127556839325892)) (node (lf 1135037413930598604) (lf 13153894460) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3342661)) (node (node (lf 57727112241161) (lf 98415417982984) (lf 57727112241161) (lf 57727112241161)) (node (lf 134705007206597) (lf 693631312455745548) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549845) (lf 999920069864292432) (lf 16980549845) (lf 16980549845)) (lf 3539325)))) (node (node (node (node (lf 4630618117) (lf 126456924602470) (lf 4630618117) (lf 4630618117)) (node (lf 15704998062) (lf 1153057303420731400) (lf 15704998062) (lf 15704998062)) (node (lf 1794139) (lf 9395732492) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 8560289170271767347292) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 83418980840616371656237060) (lf 954870335466537012) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825639465) (lf 135802974158908) (lf 3825639465) (lf 3825639465)) (node (lf 70925010313249) (lf 8560172037099036901396) (lf 70925010313249) (lf 70925010313249)) (lf 141304359002361)) (node (node (lf 18143888236557) (lf 711654512695427100) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738222010401) (lf 1112518865231642718) (lf 35738222010401) (lf 35738222010401)) (node (lf 128108608659625) (lf 8781695098869074690074) (lf 128108608659625) (lf 128108608659625)) (lf 3211553)) (node (node (lf 53330676293657) (lf 900822191330246696) (lf 53330676293657) (lf 53330676293657)) (node (lf 1053962173398220994) (lf 8781532959386884407304) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 16175194349) (lf 8560181070686570725444) (lf 16175194349) (lf 16175194349)) (lf 3473751))) (node (node (node (lf 1188963496369373188) (lf 878288799225069596) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16174817455) (lf 891811142442729492) (lf 16174817455) (lf 16174817455)) (node (lf 1810525) (lf 9445624755439914237964) (lf 1810525) (lf 1810525)) (lf 17114816699)) (node (node (lf 5838725143) (lf 954870336271843392) (lf 5838725143) (lf 5838725143)) (node (lf 16711622825) (lf 1112497972765573188) (lf 16711622825) (lf 16711622825)) (node (lf 15772475619) (lf 130851816718356) (lf 15772475619) (lf 15772475619)) (lf 141303956250849)) (node (node (lf 51129237020685) (lf 109963243552820) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630403) (lf 8190984947447971807240) (lf 1630403) (lf 1630403)) (node (lf 9150666052579047833768) (lf 9445615759235775758368) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3522863)) (node (node (lf 123708011454621) (lf 9298023806540972556346) (lf 123708011454621) (lf 123708011454621)) (node (lf 909391) (lf 122054918258696) (lf 909391) (lf 909391)) (node (lf 2056437) (lf 8560289157077627813956) (lf 2056437) (lf 2056437)) (lf 3359079))) (node (node (node (lf 147337511018500) (lf 109964250300446) (lf 147337511018500) (lf 147337511018500)) (node (lf 417811) (lf 891797393312735258) (lf 417811) (lf 417811)) (node (lf 8265136760400524181660) (lf 8707863078881247084556) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224653533)) (node (node (lf 31338296188937) (lf 138551888470140) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723570860061) (lf 1466448) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307766132933) (lf 882790193923850266) (lf 130307766132933) (lf 130307766132933)) (lf 3547567)) (node (node (lf 990879889489084564) (lf 1135033559599251558) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027664488512300269574) (lf 9445399573259522048008) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68726792429613) (lf 8191345248612301635616) (lf 68726792429613) (lf 68726792429613)) (lf 3309885)) (node (node (lf 2751782947) (lf 1144050660901109880) (lf 2751782947) (lf 2751782947)) (node (lf 8043744303020015894674) (lf 8781713103371979554824) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131061) (lf 8707854103567829532742) (lf 8121131061) (lf 8121131061)) (lf 3252619))) (node (node (node (lf 1812111379) (lf 107214866432044) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123072213014) (lf 882793495881351200) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202699579551) (lf 720657308266528788) (lf 140202699579551) (lf 140202699579551)) (lf 9445881521099733975230)) (node (node (lf 828750302635262088) (lf 1135030264486920288) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8523358271) (lf 14898937907) (lf 8523358271) (lf 8523358271)) (node (lf 131407277777123) (lf 8191246166121964421146) (lf 131407277777123) (lf 131407277777123)) (lf 3326223)) (node (node (lf 855771900802187414) (lf 1134992876326191132) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 127556839325832) (lf 8707583853505326350344) (lf 127556839325832) (lf 127556839325832)) (node (lf 69826438324271) (lf 1153029265336860732) (lf 69826438324271) (lf 69826438324271)) (lf 3162443)) (node (node (lf 10920940896786378440712) (lf 891787497708085256) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1098999269653364932) (lf 8191048000041778364428) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443416757) (lf 1071978764487606352) (lf 16443416757) (lf 16443416757)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p25481 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cbc01f82ab1cc105661d0807902b13e1e13f87510fce1ce41154f85801e0142744ce890ac53e0e1d481589f03007c7c046e98ec21ba27c0cf7d07993dfe0a6866c9efb1e247bdc6ed00b93de6112821a9eef085c02c4f298aa63ca27bac3831ccb1944227474f84fe16ec732874e885f10bc2eb475784fe1dac3ab47118fe21c4275ec555043d1ea675e87a899a7334c6048bf702463082669ccd3023e04e46724cd39a5604b46694f738dca1bb63f886ec9ee30cf41aa4d7f9af219246bf4e4b84c6392a3e9c8c3119e1a3446547ab8f561f4c3b94f6f9ede31540978bfe9edf04ac0a18d108c7b18f433f4cd98ca21592166c263062a0b325facbf5026e048409d8bfc97eb33640a1812f17e93366607812b19b13db613182cc8833183c20c4f6b8aae175a6fcc1431bf13da61ec85d68fb71f6c2dd471b8f6a1c6a7b3cf5d0bad3d96090813318dd3d8e00f84cb0dad3d8622687cb9e861e22380c7cb0fe21e22022c7f10e01010e022800100853d7e1fb83f10f251f1e06187c68e0702743ef87028f3b1f9c3ce4f5d868615541cf4f598aae3d627adc34300293d662aa85d69e1310b47844f578f221c8e3b087229dc7183c77147938aa2153c2eb47098e121e4a7aac0d501613cb62538f2c9d230e847484f538686175a7a8c2251e7d3d360a58f4d00cd3d3e248844e9e9b0e3c0894f4b87063bb27a4c0ed00a53d1e1ce821e9e8b10e408c46f58ec21bd2390c7d30e413d0e3f887a89e83154c2cb4f3f8aa6086a79ec13b089d3cee19e83a509ca0d5279cc0830cd93cde0418f358872044a799c01700bd3c9e1c28f269e63183c305848a8903183c30584809e5f005c0204ee7823e3c6403f8ee68e271f4c3894f2d8cf2121a795c03306e20da2794c23104353c9e791805e9e4b194411081430aca39440304f239ca21592790ce0d093a355278fc3b10766385a770c01f1dc13c761d5806a9e370e841fc83529cdf0e9c7374f19803a04c402e4f1783c638ea78ac49d07a13c4e00e80631ca2158a3e7c7b30f9d3c461d2806a89130af407e448589120e542424f0f872e0e742414ea98c160c5c754467f8c1619fa786c6390cc93c2e13080a7056a09ca37bc03f0dee1fbc3714f09894a118a3c2c78507113c1e3b787889e0b017c781c3cb1e031bd43b08790881318242044eff804a017c37780410dcf1f7c37346258c12189277ec7f10f9539a63048e689df70b047344ef98a6e3bc277bc0a901f10b1e12d8103058d3bd612d82c69de70a1c141817e8ff31fec3fc4ef18c120afc30f4eef885205cc0834eed80fe041a775cedf00bd3ba637c876f8fe21dba773c1071dcb1c3c3754ee19dc20172204c53b08113b8e1ec84189dc30d2c76fc6f50ec21dda76ec77d0fbe1bea76dc7af0fde1e1a3b4c7690ed61fda3a2c7e70e893b6604b826a8eb31fec3ac4ed7825a31b276ac52503db07b42844ea38c120afc7514eaf9d5e09aa298c6090a62187a766c609057e17b429b861e9d8317d476047998c02177472686171d9a1e62730c1fb04fe39843954ed3828632423a5c14117f91b7e36f874a84d709641354ed18c1618cc33d47eb8fea1e4a071c7eb01c53b3e13082b10bf209ca3a6c27f0c2e1d34766c7fb0fc107fe156860103fd1cc63eb87309d971d9c3f2c7e70fc93b262fa86668fd71b743f54ec78c6619920ffc1ff0c2e3b1639887d70fd13b0e13082b104e531ae08f8c6a9d8315ac33241858e861f8a0c0c1810522061275fc6ed1d7b1fc438f4ebb98d604b46474eb98bf2199a75bc6df0ed13ad63cf87c38fae1f0a759c6090bde3aac142861e9d6318242f982b70c3d3abe75680e08e131fd438447d98e0e0382370c6e10fb216ea756c7430e113aae25d85088e871fd43a14ea98c7e19fa14fc29f04b207dc731826c9d4f1b843a6827e8e5f1f9c39747bf8ff61efa752c0e104fe39843834ea38bda187a750c5d105351c2e31985d68dbb1b743854e9f84c6182c31f85d69d3b0c0431582c584b60b1274dc7fb0f313a66319867c9d2f153410d47058fa61c12336c433022519a633685bf0cd13a5630780c707b2105a4eec60913b93a4e2fb866a9cf70cac13f8e610ec5277e3048e7a81ff16fc2e7840281ef03fc14380f693bb0afc2f88622938f271c4ee868b13bd3a460ab83f908bd3a3e0bd8e8d8106044a0acc15900cd1f1e15c81af01f91b6636c87c69d170eac0344e898f9a1dc63ef87709d0f0aec3124369867e0da2742c60908113a0e1d2806888130afc31244018802170c2044e818b7e173c1ff473b8fae1cea285c1ed0a1539fe05584049cfb0b043124e7b8582188a73cc1f10976141a73bc5ef0c3939d611885948daf017c37786d70ee20d32739c6f11ce31f4c3d54e6f8a9a0e7a736c439073d39ae01380409cd317b43104e67881e16ec3cd8e658fea1f6a3bcc7ef0ef1398e13f87411cc31fec3a64e5f8416015272ec02d00dd396e10880548d470c6c31986a29cb31bac72bc7ef0ded3956075829a8e1f1fbc3874e538e221fc437c4e518f9e1ecc3794655888a178c32a4e4f85f2096c16882c49c9b0f4c20746a38c1611f4351867e8143028400a4e4b862e18fc1664e49874a0d52723c2fd032e0caa722c2b9038203f22c7c60b0b1e390e0f8850c9c8307b42834e3f818e105a71ec29d059e0c9271dc4b509f5) (q (ReplayFast.packedGroup 6 0x414437286e30e22395c7a5509782ce13fa84ac15300d5424e1d2909180ee01a2847c3711e3542361d38572a117107c3a850898a8a158a843c6ed1e313f2e3878fcaa10b10b47375083856a09ca840c1510106045a83fc6e50dda39fa83ec08520f710441ef507982d210a4083501582624054828505b8746416a83bcfad06b13d8e1db8f62a0eb40e41cf47958f5e1e52839c3d3081e0fb43f5879aa0e30b2414d4fd387ea3eb2736c42702ce3f4c08347a381e23e2a3abc7931cd9037e06f87570f4541be39d822aa0db41940d1906b8e421bf23fdc1510ff541a61058056a0cf00dc14d5065877a41927a5c1671e9601b2832c16f00d9418e01683b902ce047c830c06d1cb2017282fc3f307bd41762a38e6ca0b713ac7fb505989d638f282bc37107f202c405a80c320ab0ad407e5053804a00fa81dd03b00b9414606c803ea09f01d4033504d9dbe0d3a825c05d0e0a1bc2811c5f32045412603d8f76a08f08b410d5045877a05cc038504381060052820c0af0bfe02c281fc4a908c540f604187eea0773b7c1a650398a9640de2a485d6a06b074c0eb84e904e540ce2d490318cbe15d2817c361044a13c42ca502d89d63e32815c4c3069940a619e83a3073d409e21e82cb022d40961de8802a00f0e8c8035011877a4042811c2b70c41408604283dea03f0efc7f6806ea03b395c80dcfed1cb93b761b08edd1cb9406621d85d6a02f1f043c084ce9ddb049477650159ee60172809c13f07ce3b82808c17300d9403e2a68fdea01b081c028500b874e197c2b7500987460dc4803c4eb1ee140161f3834aa0071be43768060a0030acc1394fff856617fc1394ffd89d60d62341c3170c7e1a0a7fdc4bb0a0d3fe61ec84169fef151c2cf857287131c4c1c44fe988521e1438a81069fcf0e8c27583590a9a3fa40ed81d705663f9a7fac427021139560798e549fe71bd402e4ff18ef21db27f7c5a709c215ca7f6c2251d2d3fae1898f6c9fd30e8c27385770bee0d627f3c0ad04e53f967bd877a9fc717dc3334fe18ef21b8a7efc3a30b4e137c2b94fdd842201427edc3710066014a7ecc07f0252041a7ebc6430599033606480cd00293f5672b806c9fa71c4c37e806c9fa317ec2034e6d878a39b27e7c21d04360894161806f1ca604227e6cfa106993f2e3d3844c9f9301e47414fc79f1601427e2c3a500cd3f0e03d833503913f0603d81cc9f7f1e943e04fbd82923a327ddc5cf08313ee6117829a84a701ec10b82529f6f0b247d24fb587ea175a7d9c13f003a018a7d8c387089d3ebe0a487fa9f5b136c27685d68faf10e43eb434f87ce0d3a075c0eb040d3eae019837100a93e9e38784271f4e041a7d4c70f084e04247d3c00b0ea13e46213807f02113d8e27a83609e5b082c0284f179ef2397277dc32f1f2139fe00b805c9cc314ac12a4e4d81da014271ec3a107f20d6271dc36f1e3513fe012806c81df039c077829a8983135427f84c09007009403747fb810602c23fac00100dd1fce0b98eef0427001c0364207840e084c14d47f187423dc23f7c0330fcf0cfc00a47df802e398236bc01f0dad1f761d783cc8fb70ce47b147d7878a3cb23ddc6051e2d1ee62ff8e7e8f6b181471d44fd8c0a13f227dc60509f50d2e19c834a869f0ce41a7434986720d221a6c3390699103e303840e8f67181c72646158c02185230cc6010c31184e30086128c2f180430b46758c0619d2339c6030ce50d7619d835c86c30cec1b0476b8a222742134c25904d109b612c826c86bf0cec1af476185f238f239fc76b0e7d1cce3b587328e1b1dac38647278fce1c9a36dc7610db51c563b087148dff1d8437f47538fe21d4a006c7f100191e863da87a08f2f1ed43cb47178f6a1c5a0e7c7d7039d1ebe3eb87ba8f4b1fd43ed442b8fea10aa369c7f50da51e0e3fa87f28f031fd43dc47378fea1cda392c7fb0e491dfe3d988028ebf1ecc3af46d58fbe1b523bec7df0ef91d463f787508da31fbc36847558fde1eba2ddc7dd0b7510ae3d2842a87131e0c1c447538f020e223a8c77f071109fe3aa827e8e531d4c13f47278ea209fa0e7c729039d1c9639281ce8da71c9c0e7400d8da6003236dc6db00191b5636a800c8da31b440064e5d8772397276ac6091df507b630681ec9d67183476a4e998c163a62298c2bf0a61147628e8eb29d5718347554e7d8c1239f273bc6091ced3a1e3048e869cf3183473c450b8c1a142a1b6c33f06d90d9619f83648cf7182c33d46838c161a0a33ec60b0cf90f7e1a083de8c471824311461f8c12187a30ec6090c390d4e19e83528d03182c340408b84ca022a310c6090c4109ce13082728a1318342844e438c1a390a286c60d0a19141630685049c83183472045078c1a141a1b5c33f06d50d9e19f836689830d0c2604359867a0d621abc33d06ad38fe3078e3e882b183c20a441d8c1e107220bc60f082d106e307841a9f370cf47cd4f1b867a3c6a766c6b31d99392619e8e489f4b0a6c0778fa384de02ba7d0c76f0dc93e7e0e985fd1d853e7610681d69f370e841fb84ed06b110be218842e9f3307d47cbc4c303ad3e561c5839508bd1f563d987d49f270e841aac33d06fe0d527c2c0ed1f093e461998f8a9f1f18e410e4f8b805e3e2a7c6c20b03ad3e0e03a8f829f1700c414d4f859f0a02c27c4c0791f05161e2a285869cc3) (ReplayFast.packedGroup 6 0xcda817c2b704e503fe07f8e928c470adc3114c83877240ba638cc71023e04946414c7198e204c466b504ba096026a8f2c81b0029277e2f889dea3c704e403051e182ce047c03886f90dda1c4402e80030209477e7258484a3bb1f8c30b51859cae46128c7c3bd231d472e01391cb0fb9476e0198054a3b30b2410c51d7805a3d8a3e5c7cb089d435686a83c8a3ab00a40b5806ca3a7439c01f51d180660da28e7c4bb0a0947361da8025079a472e86680409fc30f348668f2e9cd7009c7358fe11ec5472604381770225081610281d29ce739cc03051c7841601ec12a51c589d213642eb4f039e0645028e1c48f07620f3a87ec38f21f9470632885451e4546fe0b684fea183006c3c487870f161dbc3bc86e721820d328dec3b3079d454e1dc9152a37745cc8be502f805a395c3bc902f00dd46e62138123020d46de09d8493084239928dac01b069546ce00f834aa2c70dd47b851538ef2395c016915300da102c8b14569874e0e742b48464a363009c1b051af8c8a15823bac7750f9e15828d6c4e10ae13fce2278ff30f5916c621c841107df02241ef43eb87de16c41f5511f8542447a8d5c0bf0f6546a61518614a0cf00d483351a7874a0d4a8d2c01d00ba3c043ee51a3827a04c469751a1804a0ed437586ef1cae1b9c037806d0082462405d830503c2467e1558ea4a33b00941da90e9a1d200fa762c1fb13773b1430b43ed87a60fb24c0c78d079525b611e821a92d726044b5809512d925be781805c92db024c4dd496b92d625b404c896e8e9f12d43a7519b823e44ea15cc2b9066d4666148828301f9465e11c8218a32b1df41e6519387420d624c1c3b922a526064b58981012e260a8c8c3b50795463e0b984fea31b04f402e50bf8bba18524d7c4550bee198a4d6c47d06361a0220bc419217e105a4d5c601055e02ec39349a9873200c400a49a7804a439c02049a5934a26bc4d482cf135926964d289ab05b6269a4d2c2d505ca2692839c46d20e5031600d8fcd2311030606280c10029462e7c58014a313006c01f5187876a01ba37bc3b5046b009437b806e846708cc11a829aa30b1e1c1e647f38e1e395c1de87f2a3071bb43c483cca30301748bfc6ed0f1245aa8bec4cb069940ee00f903a8197032c00a517b873a086a8bcc3b500e145de3b891758f1645aa8b9cf07079944f61e68021227942962ef90a48fef1b7c3fb498d8a2a2632775c01f1dd60d2a8b8c60d0c1616428b7c025008145b60958060a2d70ed41e65169804a4472822d0451ca7394c77750b7816e02c413090b6a2cf26844e6851713a145962a283b30ea13f560128fd50dd5458e0b18482a2c3084c083515fa19e1e243b79004a2bb10841d88752a2b73c0489d4467805a0d82230c461071e119a7a5c11d1e95450e3768e57228601728acc6390599455e00f90eaa2ab19c423b4f239e46018a8a9c02d06bd403672a900c813b3e4404e82db08a1454632884509fb3109c7ec514f8a9a08728a6c7150f59452e1a591498f5611328a3c017228b0094401806d1e5e00fc18280bb03c21f7a806c07b2019450e000806ca283007409f805ca27f009c1af513d9e0e0d2a89dc01f00b944e61d59090a26f074c0eb85291d6144d6340867b050615e62df86208ae315c41c885788c6f07c428346358c6a18dc1cf4673860e19ca899c5110f6944c619e83a1073d1b5e19c86d6a25f177c30b512d86163db2895c6a10632163474c51298c723db4893c3131d2d0c9e34582ff064d44962df85c308f2105c148867ea247162434051218176447e04b80e0859b042c166447587620f2476d8474a23b0ed41e686ff00dd446e2a385749e9f10847a7473783f6088c39b872ca23310b41e2839ea22f13947ce511587660f32889c7dd0dfe3972888c027221f3d8c886c77d0fb910c61ce843308623fae10d8feb0439442e33889daa21304e47be90cea20f00b403651058c8a1172881c5430c8a15d2880c7790dce42a60138421215143fe3988746862b0c5474650fb83f643ec26745b98b72103a87ec39d0ae543ee3c0872ca1f30e7422f50f782b601aa828c01920a13ed61fe8fb4a1eb10e4879c14f1d1943c687690ef9e02433a876c01721d704e402e50e9a19a0f2a873cfd50dc53a3e0a48e8ea1cb13847ce50e3a06e4386304853ca06f15e42b98635206d137e26f8e3ca1bf1b5437750dd8a9615241fb83f10bad436e24e90d982ce435e1da90d307951bfe37f8790a1ab1d443c350d38f0e395c27f50d182ce01b2867c49d079543363748790a18343041b05015802e40527c9c4eb1f251df63be878aa1971f2c22950c9802e1f74863cf0100bd431621387529fd301fc7f450c3803a017a860c5131cd542fe1e08368a17b395c85550bb8872061a85cc07700c93ba600d83b909fe3ba41a650b781020a6a79dc36f1e7542d61bf8e48a167005405281daa16307d41275099886e4262857c437086a4272855c02d215542b61df806ca1570ee40364f5580360d2c7aa803ea1531094211801b06be00fc05e90a89eab0f847aa50a986960d341af836107ca12d473350a78c92127c22950a58546184a83cc07f20f1428e24584a3214318fc18b867c9f43009401090511f42401218ac315022d40160109004a13f05bc249906ca13b135c27385d6a13719e424550998aae0e7a7a5c019004a))) (q (ReplayFast.packedGroup 6 0x49760438014a4b700848dd525984c217142ea84ef03b1034e074808101a5495e2aa8aa0a4ab15144f14f21892e3c82925c20f2495494e2138123089919b606180870cd949461d49094a49f109c867924da2ca1e1a925c26f03a54926214838920f1491e041814f0161045621981149e0f10e4783524589de17f40e95243829e480a920c137034942062199080a47f127c91ec321034948ee0ea8ecf04a948e613081daa46f082413781d498d704dc0988c6aa46b0cfc1bd88149a570e3c1ce85748ad30e9c2b885690aed31fe6958143027e31fa695cd2b027a3212919cd31028635928a4c3e722924012918c12b027a2d22907c42708422daa8fdc3b3075e2eaa10ac333042a095276fcedf200947ce00f90c7a18e0f328e0cb8309362de28c6c54d0ae545ce247849b1ad145b66b0813f190d44be306836ca2430ddc02a5107874e15bc1ce845c8b670e2c2d950e1876e44fa843c027218141ce2d391aca0af09941318116a097125c2508e24a033083c028443d887a406280fd1290aed406e1d990cea02715342bb4fc1871e0e742bb4f9182f200dc7d24f0781060462771c38b072e15da744d08707a139b630690e095ff130c7c649ff803e27fc3ee4af9869a3c1c8e14ad78046005256ac38522e5014e03d8052953b08848e04a8d824639b2544d0571e352a162f091fa95070ebc8674a81854244820c2c2a303092986010918c94bf08848b64a438672404a0e7c25d039d1c9612e87248da70974369434f80420d3a2ccc30f0b31177e15185de941b0bfc8f944678772119a501c2a3225d1f5e0bd87d693e704a47c847bb8a261eea4f1ce8906991c0e1d283588dab17e4785454f818e3b8a260c54f098114c62f785308b670e5c2ba42f3a2ee0d3212bc9ff0799042674b8f29044a2c2412b82f3077e2a8c084801f06721c0c01289ef140644543c487870dda395c89d918d00e2046c9078a4285e727cc00f833904be097450680250daa1bec80f42578212007c2d9820b0672095c74b8f29044a075c58484c3077e1c0c01189e305e648bc53049ff9e0e0d32179c7ef05e6020c144903493c7153410e825714be278c16591c50682022400a470384be097436a86fb00dd16ce00f833904be097401686d50df6406a179c54d0fde087404481d70596471213dcfed10050426084812b1545042689d86eb0fe6042457f89f30ef62be2084c25f04b644ec375870f0212107c08281630fe61bcc3af83390a3e0094016827b13e6096454e8ad513fe2b5c1d384a50b66290c07681570396118c18e864505e516ce12f825b22761bac3878109083e04140b186f30ebe09642d9904b07c2035422e864505e60c747e0427b84be096c381827b02ce44ec772810484f709ec5414703823e04ac53b427b8e0609ec4f9825f04b644ec375870f0fe604140b38a89151a2a043bdc3c1067e4212381c25f04b6049489d86eb0e1e04140b38a848b67007c12f82590e0644ea13dc25d003e0ce412f802d001a1dec36a86fb0da21e1c3b683b913e609ec2d9910706964644839835ea45f0d347839114a45315342ba501fa03e3ca4584501f804a407a2c2c5450b0945ce210848f0afe470c76dcedb08ed437e8779156954317f42774a41a2e60d2a509c789238527ce4f98a13027204b409f8a41154246cc1f090de95431dc43c591c31486298c5428e8f15fd29064f981431541284e096813f0236007c19c825f04ba284c36886e30eda1e1c8d98447232229045308a0301063d52509c025140927ce19c922f0a3e44ec91480250dd61bb450189eb0e1e1e241da91c3219e3fd450989f31d1e27ba917d22f22ae1bb43c48f1515b948be19c8ee1227648a41f086eb0e1e3fd486fca6314862a140768fae9feb097c12d8ff48a3f097c12e801f21be44ea25dc4bb0a3e3902916c42d2457129422f5229803e097c12c914107ce48a2826c01f209a4502914c13f0e071c0c377522786723b82912c3b50672097c12e802500360f3436d8790a44712742264f3982a23ce2910c3711ee13b5635a8ed4a097097c12c801d20954626013918881d70ebc8d84053a442014c0758054a44300c40178e55040e016290fc0ed1e5948761088fb389c2075a76fcedf1f65486e1608620a3c7433c78091e29cb70dd472d5219844a444a90bc4f512b948561e0839ea4271db43bb8e570dd2451a908c0a3002942362a6908ca41f058c79c520587624812906c02520c9482e0a88f549ea70d047a950f7875243da83cc11d20f148262f8861ca16308948584e758aa6168473a494d89ea25322a8c5950b260c6c2a8920788fa19fa747c4391d1d260622683b11ce226027fec3a31ff9434e1b883529faf0ed486990ce821f043c7eb5205892e0f2a852c3bd00d941b60b7906c8b3306bc15c45938b320e5c2c941858bbe061485252038106044201bc33f006e0052900c0791d1547fe09f813d1711334e06380f897eb2fd466951fd8bfe02ac84151fb85d2157c32946138bb6145c156861284d7179413547698ed2194a742c5371d09177e2ef82688d6f1adc15d8e68a3f3116425951a98bbe46a28fbc62b1de947d618c8680a3e71a2c8f8c6290ce947be1da8fd59faa39fa8f6c4a50395421e8438788a0ff005c012907f008147ae3ee8f0100c147a6261903a8c4717cc3114029805200ac39351e7861e) (q (ReplayFast.packedGroup 6 0x395c1da8f7309fe06548c8423184623d0227ec02b1e5213f294ed02b0f114a3e0988cbea4cb3bfc8b5521f876a46ea579cf291ab52bbe35a902280572bcc5d78af300b601cc03e802b253a007c0128f330dde1b9c02081f50de61f3c12785ab15dd40ae3b7902a9dff0ed43c487870f161bb472b86e71cfe13fc0c69052805700ac5d7802b044a3bfc79986eb1cae200c1df82311be53bfe94e802b803e3bfc015929304622f12015c2250a1e0884118802a9dff08948b44edf86ee0162129c3350b56094a762c1491dbd397e1568ec49c733ac40ec4bdd9ef201ba04fc7730e0a027a596c0330de92cae2fe90829653083403d91da8fbf00cc1b546f580f6397a2adc7df00b9104e833841306d901ce2ad8073253e1f6c79486d7003e130c37a8e3916562cb45948f8d17b91bd6261801f25524a3c37a47d180f6487a37ac01f03ae3e340fa86f51dfe2f6a37ac01f255249943e886f51e662ed294fc55b04424a7c00f84cb069a1dc43c5916b1b094a7e1108f291b360efc6c28aaf1566007c8b587890f0e1e2c3b78e570dce0d348a384c31f1a2e3292ac5450ac1493609e8d929da73b4c66051d39b0a04f46585049804a474a7c8cb8d02862f2a57ad24d2229156e57a855a9e4f1e1c3c58e570dce451a791c6e50df2451a57ad29d15e7083400f916b0f1215963b78aba8ab7156c00f805f0dda1e2403d850f00e61594794916b15e518be24691908acb156c03d801f25523e4402f86f30f9e4aa46c2862f0c961592577c50f0b424aa45798d850c962bd431785648ab72bbc2ad4af1876a45ac37f807095df2bbc5784cc7827a050c6634b8b88422e2a76fc0831f492d465a88edf17612bc600f92a900e637d4106855b15e2168479180ed1e4e4122791c01f25523c8c6c24af1841a007c2ad8f292552074c7c68215238e09842fe827309860cbc076925515e23f1a791cdf3195a1514791529b82ae3e128a2c0ed20913c8e325813d1e453fc613790669f873bec8e34f278a56075a0bccfa502f23ce255dcf970699156e79382211b0a08341108b87076a0884287801f22d2089412785a122d648943c4878f0f0e1e2c3b787d51cae1b9c1a691470ab6160c55d4063827a018a7dfcff108cd3c9e03992ab1e4d3dce7998f7320a53c9e7938df49f234a3c57a4f27975e3614325801f15e9395621991c916152bd67998f270de61bac3e78e57253e1592579cbbb15e62bd47058b298fbe3cca585c15708663ef40418f908b0b00cc72f44cd8c12182c36740738b0a168c2668b0b00e62bbe11089e31b092b9e019837693c7007c1ead16b0f121dbc57f834c80e701ec00f92a913f2132c1a689e30eda1ddc1c285430a8a395c37a8063043608bc08d822507aa3cb47e1802302c601ca4fcc01f255237ba2c2c4cd066a471a266c4cd161616142d1801f13f2132c573862f253a278a573c01f09960d343bb86f5253a3cca4fcc01f15ce2ed45748e050fbe4a7402f47df877e009437586ef1cae1b9c036806f0fbe00fa2c2cb0b099a16124fad29d0fb5161694e87db0b0918be2a28f291771161694e85848b0f200c1df8e048b0b0cd400f8bb51e66009437586ef1cae1b9c02081f51e5238141df929b00dd13365858f29099a088400f83b523762e3427ec01f076a46ec8b592250f121e3c3c3878b0ede1f5472b86e7069a451c2ad8583165113365858f29003e0ed48dd805f0dde1b9c3758e57076a4a4c5848bdb16524512263cdeb07ce32b21eacaef15e208b472a402b876a007c19c89f913ea2e442a283cd223a1e243c7802b005a1dbc3a987d506960d341ea85850b0e133426384fd0c5e3efa585cb0b0b560cd49568221238e2e1a956cb0b0b560cd48e392aca3b70dcc8ed52ad975e4aae00f92a9876a431a951ce551f8d2a760a18a9ca53b08846c24b0b9e5216ac19a8b0b04424a8c6c24b0b804a08342d5850f066a007c79986eb0dde395c373803f00824a741da929316154a9e27192a58bf20752951c01f22d20894950c24d03ea473294fc5431ef2200a3efc0bb060a089c3ef4b0b80da200c58480bb060a078458587dea53b37cc1df8803253708941264e7581de42da280c3c30a0239d294cc1ef0029160e30186050b053dae5ae83e7179d3af610f8ebd1ed54a5e092805ca52b44547808e7ea5270ecc863529184220dcc3f780a300ad4a3e3258d84822b053408a515187ce10848a8528d82ae1182047c08f007d4a2e13080b2a51310cc08c4585876616128f9c3b323e51c262ab821a87db038438483eca50f0ac414d528589861b5a4ffcf9713fd49fe095811f1a5d453693f914d1fb14a0e7408f6ca5030554032527f884e0f9c094844c816f09bc05b527d9f06384293dc3b317a91216307860b090949e627a890aa4ef126c1e852758ca204bc2274eb5804e006c020913f06c2462405e8eb49d331a9474c5019a3fa09cc2fc846081e703cc80c52739a1242a60b18f389ccf036465643e586721de48548750876f15141db875287c70f941f18e66a4e3251c4b2926f86221a02936c01b2375164e11285929d6b1ecc75a87baa4d70e4410d5269891e2dea933d115178949962a28564a4c707d40eb501789860d22047c08f0da113ee25a901709f549863e187e8a4bf1e943e087ba9f471efc3f0861681e303c47d15165884e45920c2c2e50309) (ReplayFast.packedGroup 6 0x4248b587890dda09f42b4ca611b1509f65ac8a4b1e4d09e626183e10ad1077e1d783ca80bf296490e805e81bb00540f7829a80bf077c52c85a70336007c02f86ef0ee20d34261827901ba42345a840dd84f2007c0ef805f0dde1dc41a68eeb033600ac19c80dd195909e60ef92aa81bb179c02f86ef0dce037437541df94b209f42d3802b148609e46c2813d2076077c261908d176109e613c827c8e6f482c09e8b7484f3290c52c8737177a0424015827903bf007c19c81de84f30ed4521802b027a09e488a8f291b2d1cde39b8f7b027a2e1a39bca59074e0ed42d38109003e3dec8c6813d09860d34553921289a7169c10684e1247641ca13eca59033629146568109155e1cdc1da84d322ae28e463f827c8e6f2d2c8ab8b5489a70ed45248c8509a609f600f8d9884f3007c3c58f270dce09e413e873722dd29160c58aaf195a042400f8c8d16a6291465c8143234239fa557c5a715270e9c270918c94b3066c4ea8a59005637c252cc02b22d61e243768a611b19286e012802b13aa40546ac40dd9ee6009406e916e93f3324c0a18cc283bf40ec770805d0dde1b9c37585e703bd27560158cbc83bf009483f905301bb023c06e81de8fb702541a545019f1e3faa0cdc501033627e226ec2ab004a200c03681e109b91c3621681572455038638680e08daf19347a7465b873a11922c3c23b0435156e01592ab1be112de03d929a83bf077c25b90fa8a0308340cd86d689bb02ec1828ea4883700ac5e143f3828636320cdc19b0836140426e8557003e046c178813705ce050c10592931d2e3e344ea8225098613a426c834d0eda1dc472b878b1cba156c5498d6107e635322adc20b25261f4432d803315b11376280841b0336156c09b84dc8ab7042400f903b00ba130c37592372472395c2ad8571229e3a5c0eb918d0c72089411781f5071a1f6c72e907f142e419c5d3455b803e017437687890b3e45ac5da8ae90ab6381226ec5010836066c00f805b05e20b9c0a189d50b0e01f46a68b7d1ac20ed41d384dd14b1161e08d801f229e3a5c7948263044a286c26184e909b20d343b687711cae1e2c557858717692abe08d83b51006285c1f98f9094373a5c117822d229e098c8c690fd0ae244a41d3808323922c4c7d249d59d2e08ec120823f03ae15ac4a4494b8ce2252a32dc07b01da2ac2280d0e50837066c015801f068a106c5918b251e5212f471b8bd9077e00942ad8f230256050c3b78d1d1c4e3ce47a0816321cd106e0cd841b0a0204dc2ab45018a02155e57f903a8a0304ac0a18557042e00ac00f85011f1a2adc2618cdd1ac60d340418f390eda1fbc0b18e572156350a2abcf8d0056007c261852b069a45143b891751a9d106e0cd8557026e106a2abc20d1f2e40ea20dc19b0056046c178812b028627542ab8b7f143628645b78bcd041a10c40418e8f03ae472481384d509c62c2c2eb841b20bd155e015801f0a02155c58c8b15041a196a2abc02b0a02009400f820d03ae130c1a6876d1cae01b44018163044a3ce4126821b0432155c89649d5805627545db8b7f143628645b78bcd041a10c44ff91c916162ea24eac5ab0b4200ac55786691ac634547168e2f041a020c74781d7204e388433d852b0ce22752557c02b0a02009400f820d03ae130c1a6876d0ee2395c3c5806d079a49ca52cc34d098646320cdcaaf0336362a317c1672371066e015801f1b0a455c6c685a70336046c81d805d09861bb42b88789232212846c8865f1b0d066e8ab8d870b4e007c19c83a714b2066c08f8ee1207601741f084c30dda43f43c4862f08bd29661d385a708664634261834d0ee21e2c8c8848d09422ae4231419b874e169c00f8a5b14b2066a557caaf1cea362a7d9c07b04162b9e076805915ce014273ac2171b0a0ed455985a71a522ade00f807b01da093c0288225004601bc37c86ed0ede01741a5811b07c23e12559c02b1b1903a60748fc69563014477d8254955f007c5588ab71b0a2e345578ab3076a39d27bdc01f230139d62698d999ef63c8a55cc65f1b21134e1da801f1dfe06441e5419b89a64a748c641918322066c8244ab18056007c6c28ab71b322e346968ab515622abc55983b51e461bb43b7805d069a0d2c08d84c307c248dc0eb854d0436080c1178e74956f08346c28fb3076a0834015801f15722e3c55b865b8aca3c8a26ec76d0eee395c37490b089a7169c1d3918d09a613741f9c54d074e10bc2ba865b0bae3d4c1f98e6f08be0eb424683caa16345bc85888029ba3058c5784501877e0ee41da8e090a0237428aac3bf085205cc8aa518b82de42aa25ec20b25263e340e9924b0bfa13bc2e483430b9a12f47f5821b010608bc8c549e39cae4a1a015c02b25091e8e02a87a300b100ae1108d8513c600aa2c9c4f10b254abe81186210bde0762942d28500551b5e7cb86d6a55b44546c7528b84ca4a2a942d2851f194a7e30686090a7d4a4e13081d2a50f3ce40b190aaa43f0f841ef51579e2a3c048ab520b826204dc5a651f3826e04e45c4502b9cd218842f884649e83020c90549f584c24a1a27ed02b0df100ae01584fd13e900ae27e802b1bdd1f6e8218f6c89fb00ac27e8f410fb63d0400f92931e522f6a7a0c221171a007c90f44fd805613f400f87db23e601cc7948f411ad908c633c82309e83017c37687890dd6)))) (q (q (ReplayFast.packedGroup 6 0x3dfa118c3c50461324e7af8ac4990b04b473f4c2182ce42aa2b3c0610de61bc43e78e711f62159a25bc3f9096d1b0e0aa80751f89188615d85ef0d86188258bc1c505720c348cc804b049d061634a818484db0a8404b826c9623181425a925e961b30845f2812917ed2bee14a828501f52b6e7948d8e95af009c1d790c107992b1619e83a122312aae555916d18252aae5558c5702623302555c13502722fba543c4eb03ad0ace0eb82b3040e3e2c92e4a6982aa413a532c12d00b9297601290a4948f17c43104a0fa21a03aa2c2c3710b0927f68b587871cae0ed4145894300e6283c50c8cc3044a200c4fe4a0f941e28fe1128a1984c60862507c33d22d61e1c72b83b504ca2b5c0374a07876a200a500c14d190927de2a383a7223127b61d2814b00cd250e66e8b0492631e243ee492f9eae06921c1c49d0042457c1f3838322951f9e1d7915e8bab01a41c8821c8b8b17542e282611d06339427781da85172a1c66e8cc305151e363c491430f0d0a2e3c681670516047c8f78a0683230ed400b8eff22fe0f2c0c88e7e8f1b2994661828b1a12046c3f386eb0dda395c3c48a07076a00948f7906502c61e348678b0c8fcf046c73f8061143208844fb478d84c6099494445d1844a0862145ccc30ba20ed4132828b0f1a008c01680250fce28023c6ce5704c60994036806f02c608947a3811885170a2c53245d18f1a28ac14586e30f0e17444978d0914c924be78a8a69141e053c0129051148d17463c3876d0f1a28ac14583b50ba2171403b8cb114ca342408d814f0cd6424c497894312622a0c56d4943950628fa498c49d0f4e1c741da826122be297454c81a30ca2293c04b8942925f098458b8a47158a00848dd834d1622130c10b81d88f1b28ac1458c9314c911361d4909085173534515828b051a04040bf8167076a113403f892f23721c4c3c690ce925f0474046816702023d2c507807702be247a226c167076a17442e2826304c209942268077101224c44978015004601b472b87871e2a19ac6a78aaa889b113452390db13d911360b383b515f6283c24e8123084e34bc38e87a70346113406a83e125152bee86d8afa9a9f0b6c49b4d4d94560ea40348263232e4a4a6a1c23d043134be72b870f03353426145828d04c6099408890bb20ad33a685e86ea9593098427581da94bb098c132816302ce05bc52e8f4515912c36131826514d23d145864ce5841a4a4a66ec263229d330e1059292996719444a74cb184ca1fba649c153190b10cc82b4c7f81620ad405a4bb7874e40dc33085708a830834270907303aa1504330902e976339448444b8b97162e22527c13b149d2ea6258910a974f0dbc5c744bf897e141a249cdfd092638025c7c4e50fe12df616781a096a345943c34b25956e2f62285c50b239e075a591ce6d20712c662758354962b3c6c71e84e506fd2c2e8ae8a12960f009c3ee8affa19a4142576c2b520312bae8888c4c95d31e243c3878b0ea21dbc8804ad987423e6c8c984c309b615842179104957312747814ab786fe401a559c65f220d2ac626191ae8f6305a483c84290f612abe2a69028813f0f9c04f900494b3192492a438987123f62528c2ad03f5293e32884529497047c02e86ed0f124812524c4a1079d29161cb838b206528e625889da94431c04844444388860d2250dca2314420a6a3d8c7110f6211da4fccc230242304a4eac12519c91cde75d812b028631ca13cc01f0dda1dbc02e834d0696046c13c4735826204e409b8c8e8e4b1274825449f893e37da37bc5c71d4115a690587371695156e4e889cf0a2a26822abd23116c204945a6451fa3ae333a27ec4fd0256050c68a44fd99d204b46ca44c5a4fe33a409b8cdc811f023c2ad441b804a41421f9c1571ca9073e85d811682ef082c7cf8f8c81af0f9c708408f811e155c0bb89d5027a2aca047c17700be00ac0478a1b178502468d18cbc811f00ac5e1801f0122017437687890dde1b9c3758e572076131419c8ee10056009483f90530a3e07e40fb916b07e6023c06b8aeb1e52073c7048729077e08a440143f3803e414c0c5802b14a23ca466783bf09b9024620d809107e604f46c243f3805632ca048c02b01220fcc4fc40918056007c09e917706720d341a584c501210fce08d801f14a6293c649812b18f23ca42188213199e472410182239f2e48ba0f2c3bf209102460128091012a1bdc82986e5001a079411187250e69080e1048203053505de02f850f02ee0d1425e4177805605dc27e4213845e47620cdc167042646e20bbc17700560fcc0cd85658aca04dc0a18d628acb34bc09c8d9487e72dfc09b8b8e833700ac0bb927f0336361409b8d4e8337009400f83b50336337479c8163134e01b40fa827d8aca1be20bbc05f0a1e0d147d9805f005605dc13e83f309fb15a45e143f3805637e46c2427d80be05dc0158bb7004a15a4015801f04fa13f41f94569a0763e6483f43f39b0a04ac6848f291e7238240b190ac84fb48e40ab8d8515da04ac684843103ae020c84091c904063eda0bbc02b1ef605dc1f9802b003e2f347948e2d245e130c93191cc82ef00ac6c68bc3160e2c140958d0d1e523ce40bb8b0b1c3a44446eb419b803e499202fc27d00be066c51c856923a6155a2b4d16b0f121bb42b44a39803e0f54658427d8336017c52c8def076a) (q (ReplayFast.packedGroup 6 0x12046848393242200e4023855b160525568fe830b03d2254c119810f12aa182c3048ff904e20ae433586c7047e086c0c38397090125567ca8481030d12260eb8f8d0911254e15a8f0b014e3802224cf8d01e908ce11981e9045a3fe43848969225908ce15a830b03d20ae48fe80d513ea1bdc2de912d04e63c2c79c8e8d07320e3c1ce843904364844035823f046e008c0eb84c307ba08cc24686bd1a5611244a98a25145e28a451a816f0ca225e24a9c95320da2a2a4a9d06d152a29ec495c2210ca225fa224c3dd1b1228c45878b1f044219442b3423380d60f7430586090b7a183c36389270cd63ff411943dd87ba2894517813b14510f761ee8aad026e2a2a1eec139028629ea119ca8f14622c3c5729157159507a618581c5038206bc0db9015014611244a983dd046607a4493892b13ea0194518492b9b1247f40e281af206606dc0e08969225a18e40328c5512aa409c4954955909e2624908865103de3a5c62f4953861612144bb803713e907a622481af202a028c0e082b5061607a44fa86f7225a3d3451641e9889247f40e281af202a40cc07681b7038225a4896863900ca1c240f481ef03ae484419e8c4912a6138491a495392a6300c4aa8bf692a704bc60f4449a3fa07140d790152066028c0db805b0892254c4ac803712ee25d47b7896992d23a324bbce8f12ee3eec89649779d1e477a4bac1c5038206bc0db901512a625644b48e8d225a1c240f78807242125a61cc839d242207bc10d4959861627d42428b0092a711248fe81c5035e405481981b703820c2c23483dd0466249c0a1895315fa27d24a9c9270256050c138895303de40fc4c882f112b224dc237896892a748441cc8e8d1a150f7680a81b7035e0c2c30783dd13e9249e4938953130a11cc4c5495388de11b44c3492792ee25d4235897a889307140d7901523fa40cc6c3892723fa07140d79015206609c40db81c106162aa44fa903103de40fc495844508922492493d1fd038a06bc80a903304e206dc0e0830b155227d481881ef124e254c225892b207f18e474b866aa0673ce49468639225940c605191fd2422479440c8807088e361a813c44512492556328892b925625542238958a0331514792501586160ad413985bf0b7a44b42fe8261202a004c15980faa02b06bc0db82b504e60c2c2de89f50b7e44b408989a901f50f760518037083a173c1ee8e8d22593fe615a82731c0303d457dc5fd1f1908ce15882610c161a0c1198f3e83d70ad4130829b040e2bec0f59210877b006c1de907f1486017437786e70dd6395c00b8e009fcb1f747e5c77d13053bbe2148df69983109c777848f1f9512ee66084ba9fb7005c77f4a21944244523d8c15b1e2100a61da83390f6219c40144fd9805a443a21dc54d229e15cc2ba84e909b2140431c8f530bae10ec1cf4fc7876a059c7dbc06d1cae1e1c78a4fb1876a1db43b88e570ef21e2c855898308da0f2a7c0cd851f023ec47db802d22d61e1c3bc8f631e5235f27dbcd851f0200ac7d883af0ab249b459b91bb004212f45f24fb19aea00ac60e4f819af600ac611463b8c7619ea75ec21b0e120e442aa8e959f5a41dc2eb8e7b8bfe076a36dc25d04be1b6a736c49d2196433a562cbb100c118f61c890f881933aa418d8181030e18f406481168c87190c7f545d382de34621bec33f067a0df22e0c5d30b820ffa525c0c3030711f40c149e1867a42bc83a49c9829e01aa4dbd0af21f926d61da819b1e2926ce1d78f80936342ac37f81de8fff005c7f284668ce7151c1e290288aa7154c562462d803e292a2bfc02d1f210c1e0a5806a823b28848de40db804e39b2014c167076a01fc08e849720f21fcc92487b1208a1c4c38e862d060e15fc37e81a30ce6419406d80290ffd061628b8184865b07840fd43298c0a0a940f18e7a84eb0cb413a8328932b0bb416e89b693270b2c75e46b18d621a024c8c9911362264c23989b4932326cc4c8846b132926ce236846f136526e616882e905c226e24e3c9c9138e27844e544bb80660dc47ed80551d2a12ec3ef4f9fa04607526c5cd8b00be445c6bb4f91a0ca1bfc902470d87421c327c7c3710066015a4e4c66f139136661d38d989ef3007494b4f2183163c827afc49d22e527b603a89ec862b020c18a45c59d161712136c5eb04d93d3e21a907c81a700bc069447b819e11ea75fcebf2275396e03d8e5a9e8f395c6104f4588660fe479c8e9103623eba7a0c1631efd3c8e03c92809dbb00b433c83c50b2e164411284f11db93c4e1de8e570ea200248324eed825a0efc0b38fa70dd643ac0008003151905f60be82c91e0d3bae2a683a720613b967a8911283371e240cd87869dc316a432f8d2b1b313aee24e801901b239b2752c3cd219a414a750cf79223939d624e919c9cdb0ebc8744e558ba61704201447b88f63fe2221c4cb0a8a0ce477e876f0ea6110c92a4e51a04602ba04fc021013d38de2c683190cf9382604b8c989393271c4e489e18d1e27824e4c6871391278634a89e09c0b04d484f4041804a0104700c4dd20a537e621791309bef00747768ee5252d2a260418a889b33197c81f4d958296413a6a7c4c30e0535360a091509a5f088409e8f129a1310e419f921499cb055478e419b8e22395c0cd4cc1878200cc1b484bb00a90f7e1fa83de8e1b0fe43864cb182f6) (ReplayFast.packedGroup 6 0x123c8e18f0312f125fe8ba801b0dce1dc44bed16f1f320d324bcc7870f16395c373804092d314042ba495da156395c3c3916a8d5715341d5839e8cfb1aac33e495b8c560ae24a9ce53231d12fe25f836492571db43b891530f1612340ef4929a002076a493c54d0746453c275901e924b006c7e6916e92433d841e4484b80ee212a428c0c101f10dd61ba8b8e9097057c7e24041876a01020f7c3a303de3d3c237484384b20bf4420ce630e6d0fb605e84b10956062c21f83ec8fd71d6c3a285de8f8f0aa42ee819315023ab476c47858576187a3a5c5dd07a61e9239bc5e505ca09a237bc5f1243509b61368ead223d03462f9902e81970344065441787b2105a31dc63b1da215d235ecf1d075213ac7fe90dd08b615da32dc21723b518f61f08d4e8b9715b456084c5898a250a2e2c45507fd16de2a283bf0f09131656f828b00e6330c26289e7004a28fc88e44c5898a0a2a2ccce5914b915b62b689fd15bd15b6515826304c23a0c10c823903a514ee131929304760862262c0790b89128e5d88f328913209c347882288ff11fc18d80cf0cfe173c20e4487860a02ec753446f89ce2782062c02501890b1618082c482532fe4615812917cd100e2e5840287bb1fa43f187af0fd613442db83e886fb0ed4752430d82ce1e32184c17322990b1e11f8e9685730c0c163427188de0c248f84233909600520f7c3a306b107ae156832c838319446bb415d89462732088c4891b19043e6c28141025e31ba07ecb69167a04ac5c440fb87160e3c24340f59b22362424a8d8481470c340f789f4809f044430880fb0146043c07a82710ada47f415a804f03a2057400a895d008e03f43e38e45065e2484051823f03de07ac49c860f090a249c580415d908221340e085dd12b6397c0f18850809f03ec138856d056a09840ae81d7041a013c1be921082bb011c0eb80fd065e05720e0c84310821dac426411184e20444311852f0a76075a088c10f01ea09c408881c1125105761068b030405044615a80fd009624a207dc2b501f60ad457d8272821f043c13881b7014e057c088815d0752012c03441af8bfa075a088c2b50ded043e08781110146029c0d74111856a03e415a82730bfa16f413083dc81eb15b415a82610236044407a82b904e608cc55585bd0bfa0f76197830f8406075a15cc925057103d615c811b04e2043c15a80650382012c07a80a3061e480a15cc111023609c42b682b5057201940e0804b12d243dc07a42b9822209c42b68977038a0cbc0e082b9014603b41be863d03d62ad4537812b146507ae4fa81eb2532093a15cc11b15da073a14bc13702563352119c2b515da071407c4111821e196c106811b04e2043c15a81d70bfa14bc270827309ca044414985c70c1608cc1ee866b0d8e166415c92030382019414b846100e613f2230ca9b02862b1a14bc297052628bc50d812f14510f7615a820d03ae17f413981110466171c05184e1023609c48fe84610cca0cd41ee892b00290f761c6839908bd08ce149811b04e247f415a81c50e96257415c90b924221af41ee838d07321192088c2b5041a075c2fe827309aa046c13891fd04c204442178233049e0c344fa81ef24220e347a9845f08ca196458b4489898a1222088c20d056a075c2fe827309ca0444119c10f1a850446051811b04e2043c127830d046604440768378839f073c4a98737027e27524a9c1cf161924ae02380fc924b046c08780a3035d248e0f08e5e92432484492892312521dae0f08a51055a17744dd465b847e0862138c63d04e106be90181af061d18f611f876a889304fc64443318722196a138c261056a0cc42de85fd04e218f4224832f13ea080c116824e8c7b0ad40e0817701e90cc6087914f056a0cc40e08273066a408c4bc810f1e1606bc9018065065e028c2b6863d0cd21dac11b895313ea2c4c5378a33025a24aa4a9c1ef03ae3d6c4a980148c7b0cc40878f0b038a47f431e4979841a14fc4ad824e8c7b18f410e497792ee27e4600497792ee339c09b8cda92ef04ac08f8d2c92eb182430586c68f471e8c6bf8d8c8f4719343258db886630cc43d1496992d234b467381231b2525a64b48cdb025e35823d1c2b9061a1daa198c2b50662082c07e43318ada0cc494f8b0286630ad4130833104e6043c82a8d430f4525a609d81211a25044603281108adb143c311856c822304445fa4953867a13ba2b6c10f1a8615b2187c30f12a515b6087856d04312576023874a92b3119425949398c160c444fa456d92b215b411f895b127214544ae495b861a18340f889f492b31dac11f896092a704440bf476b821e08623a5c1c501f91bde0db80a701e915b60e88243048a256c0878f97046e0862251c76b139d0c2e18589108913300c0908c14839f073c2448be3025e2faa244c1270e95073e09e87368223073c088430b8a2e21da119c2b504c20cfc833921083d3005c7b9410f856a0c2c08786f7045a1c22087c30b03d2254c1198187061607a415c856d021e1b1415a89531ff212240e884a301fa42e41ee8959008e214c90849598c12183429f8b0312ab25f44c6898e92572c4c5198b2712562ad22b6c2b5061607a47fc827112a608cc1308f5324223e2c3e3410f861607a44a98233021e182c30482970c1a3fe424481d1225a0ae44aa85a90a9a138436381870ada))) (q (q (ReplayFast.packedGroup 6 0x66c54143e5805a3e441cc83930eda1ddc3b8892b1cae1ba43c58bd72156077c0ca9188869b031489c8e8b03da0cfc2ac839b071a0d0c19e834d0696130c2f38ff70ae6169c12382490a0a0dec6c888bd10e6236418f81e3096a144c87d41ed867e19041cd838d1a8a2e0c00d802503da0d342618ff70ae635cc2d3910f1add07b6320833f1a8a0e641c98fb1125635a2062c38d067a0cfc4be806900d601dc0628da1174207b40a9815b19f63d2c65241ed974236f45288a83029e1e2c65286e7083503166c8838d00d6046c034807712fa0cfc0628a8107063c543c487870f163d0c3b786e707ca053c6688cab16be295452b81ec87cb3c543c586e70f121dbc7a18787076a066c6928d0316e629cc53a81eda36e0f92062c38d00d201dc035897d02a6056c19f80c5175a2dcc0aec16712b903161da833f06860cf400d80c50986076c0eb80d103ea083412381ed134e0dec0b3815d1a41031600d80c5069a03643b68c7d1e8e32aa540c33f07320e4c7178de117a20ebc016801b24da3e447158e25041a24ac55d4a5197420b766de90db19f50b4616e82d105aa222a16ec88105ba233243ec87d11020b5c44d487d85a20b3c43e49f9873608724bec641067e3514016897c8dc7006c1d791cb1f32095a320c641005a1b8c4bec39b1d41190651586e30c8225fc54046e3945627e43208c4700ea2eec00d833f1ba60e6c78b86f90df61dbc373897c890f121c39581fa8c8327e41cd833f00f61b8c1da8a510c822eb2528c33d067e27e403d8a2b00be143c1bd8a51067a0cfc4fc807b1456017c287837b10e6091c46d46e3867a0cfc4fc807b1456017c287837b003e0e6c1c98dd3177629448b78e6b10e61b8c705824719052946287801f03ea074c0eb8eb1098623741a685151f7d1ffe83f87ff0a2640ea4fcca2b14a2143c02f89f91d16314a4fcc38d00d227e2545c5ff080927e619e89f8950b0f9c89e4a81871a0cf419f8c3f175a36847c18d9514d237846818cab013a3642537c33d067e0de440a4a51902a291619f833d06ed28fe7f6911294630cf491a4a2d919a229c16788b8813b049c010809c94570cf46da4a25909222ac16f88cc88df0e8c2374a1b80ee053c03249f99b6a023c62949f59cae3c5a1fbc42d067a0fdc1f8898c93cf117405684628fd3138462647d780362be237fc6ff222909961328089238919d63eb8ed71935131e2638da28b5f16bc33a469f8c6617b434f866483d7145c0f545b58abe178428b86130fd21f8c3d78783099e16d454249e18c7219aa44bc283050a0a0414482872019225644b86951129083e1078059056a074a4ebc02f24b9038e15780e313ad276602f8c0c93af177430b49d581760bf475342ef8bb21a4c30a42698bca09a487f832c85430a8404985e505de3aba4e7c0bd223d27368c18060828b47dc0a287170eb926ee833836c828f05140928146889f040c227482b81320254415499198e230a22efc0951971039e3a185de809f039c02745978a560dda0f8c59103e2165a4c7c3a309d615ca4c6d0991ecd262e1d183528a133d6c2844989876a066c1e749878b4a195c2b74985876a3c124c0c9d713b21a544e14125824a04f467149798c1e18341b2492980e636323ebc125027e342a3c9c2870506061a339d0af0ce51dce49481d68cbb195c32e8f528e0b0e1c2b046f58bf209ca04ec07f084e0f9c802876d0ee61c3c3828e7101390f961da87792362009472b806f00360f948da834d0afa3ad22a9c14f1e3914962928e408a07079c2c087b4889f0c0c77a81750e361d721b3c3b51f6d099e7a187532206113a053c48f0842435204fc48f08422602028cd8500822e1c1b38c1f00ee2aa485c8e8304160f5404f8051006600bc0eb81d306ee14ac12780a304a9027e1b38c1f1b0a01045c3807700d20ea46c390b91d0635dc10581d301aa046c13380a7013e32321eac20b1f1a01640e985fd1e150d9e6c2805b06ce362a1e1c23d1d2d0dce2478f0280af00cc1b9805686cf0d9c6c0802d221e2b6a1b3cc1f06ce35dc00f804107aa2e1a1b3c041170e0d9c8048d8c875b2914737436780822e1c60f83671b1e0eb469483710066082c83483c31b0e3c6c7cd908303a50f0e2a283b500822e1c7768ab919c640f464643ad86e22cb21b3c041170e0dc401983670dea34a21b3c041170e0dc41e191d10a0600cc1b38aa9154a0eb46c383a10fe2434c2fd83d90f2637e21d6c041170e307c1da8139219e2ae43c68c8d02ce40f467140418aa634a41d68d8712fe35dc0208c1f074a3c543c586e7004a436c8288ce3139232322a9c041183e01e40208c1f12fe3a0c6bb43ad875a34a40208c1f12fe35dc1da8025079a1e2c37387b120a232321d6c97f1aee01040ac8c1e808301043768789222a363c3eb897f1aee0f341d885531b11010602083ad072e19061e68787004a395c5ee4041804a0ed400b87d712fe35dc5548aa715462a948b591cd0f0e1e2c77f81f51cae1b9c694804100da3de40b18ce31efe045421981d7011244c43208fac8faf0ed46c387d719c6460c64247d7a1e234a44bc8d89130a123424d8d91130e1f5c9564987802e1e243c586ed0dce0174532811b19c605ec19a81cb01aa414a4c2c9791b1243c469480171e060f2c64687891d1e1bb45328ce292f343c400b8aa71546) (ReplayFast.packedGroup 6 0x1db41628a811c6e086a162c2c7067a031415f81af068613bc2fa83eb0d2a0b120d7c1db02cb0afc1f582d1059e25b416380c5067a24043b68db10bd221c40d781650d2a192c54089b3110a146c48385131af5146e1a1833d1541059615f82c7059e0b441f589010bd205920d7c5e9035e146a2f4c2c7067a031415f82cf05a20fac4808db103a20b1434a89070abe222228dc50f058e0cf406282bf12da0b3c16883eb12021db46d88343068221c415281d70a36059444286950c8e078c54088891d3e22dc0fd872b0eb2393a1f4c37912550afe16382bf07d23e7c294c343067a17bc29484ee87d30fac16882cf058e03141f484590d3e21321f4c2bf12da0b1c0628343067a0fa40ec85ef156a13ba1f4c0c507d60f941cd834306820fa215fc3eb018a0e6c1a1834103ea3a1442a83e5057e0fa62f98aa2857f031474283eb03ea21541f2853105a210fc16782bf0d2e228c47d89050bd2190422b872f0e92239c478879707a60fa2480c0c508b217e47638856918f23ec440c6991221215e42b89010d1e23f242bc6990d22246242aca8f10ed213648a869111f5211e47b8699120d20a619e833f0a6a0dda1f5c96d10522314163833d07d623346d8855f11011e5625a84d087d720a4168843f059e25b422c845b118622fc464896d118a0fac3ca897d11951e562f3896d058e031434688cf0c6626cc33288c70bf2144444d83dd14050fae4b688c50bce0b1c062850f07d6232c34688cf07ba18cc50186650bf2226a1f5c50f118a179c766852103b2231c06884b5011a13443ca83ea90530b44167896d058e03141a1833d105211642fa8665118613bc31988cf0d1a232429488ca905325b416380c5119a0cf46d8864b1aed0b46168896d10521f1c46642d1867a031416387a305a11cbe1a0833f12190b463e38847058b031448b868f123625b43b6839b1099059606289170d1e246c30582a90c0225b43b6853b155223fc1638343067a0d0443d81d703a617f42778f531d3e143c28d86271172221412d82f905a2078c0fd872b0e5e1d6475387671dea0b14191843b02ca16344d68868909b086c1cd8e370c7e0872423c7c7057d211620488de907f17c41ff42bf858e0d0c19e82bf0bde13bc2948912857f0cf40099023114e076415f8a4711d620fc41d80b31c1120fe73e853712251f1e1638668859f0b3c16387c7059e20a616380c5067a1e8a3e3c66910ad0b3e4b68849018a0e6419e801316262c5c42a86990d1e213c42c885308aa182c35186330a762134089883f1ea6392c2fc8847108a0b3c66f87c702ce20a440381c31a4d2c5e4b6884916260b1c0628b17109e1a4434f8858962f25b44248b131daa20a422a884d002602c419e90231c122112589c0c507320e3419e83410026215c232869510aa1bdc81185f1161f02bc2024b0d922224543438912960717dc2024b018bea4a9257ec38d00d509b605d826c843f163410f4afb88fa3aa24b6c96d15cb0e6c11f821a93670d0c19f89b295bf09f440f496d90420e6c4b64675920a157c489430b86162412094c67502512b6e8909234958f0cf419f83788b1700ec1bc427786860cfc2c58e428403040c66f41fd840209dc0fe4abb83c607fa55cc8bd155a14bc3b64ab5955a1db429788da955b14ac294892a95572aac48d869111fd2aae34b868b12012aa634b8699122d295652a89170d3223fa553c33d1af52a9619e8d7695473a7c10e4a8f857e39a22e2c5f70b892a0648c868b122d29d60628a550d2a1a2c4d6891894e7031446688cb0d0e1a4c46789ad1185295e34988c294ab1a5434b88fc945720e434a882e93eb08dc74b49b38b1214124becea303ad243623c8414912b25f4488488d8a2621da445c60b10db18cc7a94737919614444624641853a1cda28ac33d067e01341bd44f5867a0cfc55f84f515a110ee44a888c858f10ec4d98a2b087627d42b5833f0c820d0c4868505018a0cf489b82c710e214546bd82d110da29544408695111529561a1834114ae22e446682e10d1e229c52a891a94af0d0c1a082ed05d21a1c44d88ab119e29562fe8e9e90db2954444451590da294428a8a5490e321c443d4a55922e0ba4465427d84fa202a528c33d067e35d427a8d7c945710ec4fa856b067e19041a1890d0a0a3a5c062823b047e44dc44249f58876075c4d9c23b1d2d10ee2e5838d0c8224344d98393087526ce19f83430a0a0cf455f8acf24f22b424d3c911121625f628a8876921b19042cf833d067e0ddc46d4885921a243a436c889110a14544364879a2d627d43c3487190e21a5443c490d921a1a54463492b917a237434a88de8eef2454488868f11911db648989110d2a2322374c8fb12261a4c488464187360e347f743e5922a1a2c489434d825a337a0f6c16f20c1031619f8ddb018a314c19e8db503da364409b89b31be90b76008801323c909f628a8822846b005c11a40c5818a28ac16e833f1ba60e6c03b8bbb0036086c112823904fa397216ec38d00d107b63208d5c8337226c16d88aa818b190419e80c51e3a44e40cd8d3f174207b46528f4b01b233ec9288dbd003239d20f6d0f7029e0b720cdc0c5227207b419f83b503362eb400d834d0eda1ddc3b88e570dd21e2c27f9053032a0f2a0cdc3b5018a44e40f68f1d07ca0d3400d802116be43dc0a78bd116e6)) (q (ReplayFast.packedGroup 6 0x31403381b31d9a14a40ec41b3909a2322033c0670f8e115404a8ed50bda0a5c0948165023625b41638399067a004c3328639022e0a040d98e68850332246368121190106ce08d80130732045c77982c480cf1f1c04a85ed052e18240b2811b07320e3419e8013036640ac03382811ea618e408b82cf859e049460d812717f10b3e6448c6d02562f9a0d9c7c7012a17b414b81290c12059408d896d07320e3419e8ed508aa06cc81582811ea618e464c82c58236004c1cc8113067a25ac268852d1132024c4164297825202540b2811b00260a5a10fc129012a059408d8013043e0a5e05a86f7015d087e4b68297043e233404a816502360b1c062833d057e1e8a14bc09502ca046c1638399071a17b4319888b0cc60a04815421f812a059408d82c707320e3419e821f0dee119414b8165023604a40098095043e1bdc05a833d114e0fac475421f843e059408d80950252004c05782bf058e0cf414bc2971b610afe1cc838d067a0d0423285f108090a5e0b282eb067a35fa10fc165023604a400980af067a20ec45380930f2d0806489869711f504a6811809582ca087c1008095116e0b4c5524095840204a404a82970bd209842fc888a812b08040628695025202544b6833d067e1db44d98885057e1444484859712550afe1008165043e22e41698095154d0806094801302ca046c1cc821f022e02544b682c7018a0d0c19e833f119622ac300825b057e1db44668a251b6226cc2ec86470d262214461820110ba29cc18d847f08fa15ec2c688c10cfe10ec2df81e709de231439b84b50f6a367c6df87c1081a1e9215fc96d119604a42f9888b0bf21a8a14bc12902ca046c19e8013052e02d42fb8ac1111504a6009816502360e6410f811712da031419e82c51196233c34388cd059e0afc16c86df02510b664b682c5057e226c46580c5119e1a1c466845f02ca046c0098455016a0b6215fc0c512da0b1416788cb119e1a1c4668297057d0b3e3c08164858b03140b2821f067a0b1434788bb05a635da162c0c505a225b422f8165043e22dc169816502360b1c19e80130cd20b1422a88a5016a0f74474421f82ca046c4b682c7018a0cf4009821f08be1a7c1688639059e26bc05a85e911d20fac452479785c6322234fc0c512da087c22f816502360b1c00988cb119e1a1c4668639059e26bc44d80b50d3d117e42b87d2843f25b4062834306823a7c10f845f14aa232c52b88cc88bf059408d82c707320e342fb845f0cd1087e0b2811b07da392a04ac165023625b406280950f2e232c46686870d26233c46183ed1c96059408d896d0f2e031404a88cd11961a4c4618687119e0fb4163833d0eda36c4325839b0402217410f8a72840322ac19e82008f2f059408d80c5012a295416883ed1c96059408d80c5012a295416883ed12da1db43cb85a113591e5e19e87970d2a22dc29688668f2f0cf445c852d10d10fb61cc8013022e2bec08942d195021a54347891a835f2a2c232409582ca046c16380c507320cf400981af0d4609842fc82cf022e222c14b83ed0d1e215c3c0812905a2115441e88ed012a32623c0c11b15f90fb60b2811b071a01ac15fc96d018a09842fc888b119e1a34461801302ca046c1cc82c7059e045c19e8341067e04a44c882d108aa129441788bf082a0abc2ee809507da230214bc2c7059e05944b680c50cd209842fc888b0026046c1cc8117057e233c455868d1186115405888c302360e34035833d0f02070c14b8c0b02422fe20e1c1c310251e0619e8cdf1836040c08f885d0362349a15fc2610bf2222c009811b0732045c1c6833d0d1e215c45d845505a602c466f852d057e21aa351c165023625b406280130d4602d42fb86df08aa1e0434c885711f61e5630586330a763d4a3c0c33d11861a345608ac310da233a36fc1650236004c05a85f7067a0d041ff46a392da0b1c2f4889b0d3f19a416cc0c512da05942f982d9119e1a344618455117e026419e8c988be714ec46442d98c66182c08d8399071a0cf40098f530bee22fc22f80990d46322408982d91c9622aa2f4c0c5067a0d043478b030f8e059408d80c507320e3419e845f0bd2322419082e305a632044548899094a3aa22f4c11b07320cf400984470d46044c72584d10a5a226404c88ae8a5b0b4c10044d190b60264430444791da026445441af82ca046c4b680c5067a004c46581af0f8e115447482c5114a02d41f5c2e307bb026464442c5818a05944b688cb035e115447482c7067a0b3c45b82d3058a0b4441c809519110b462fc9082858b046c00982c501610b3e2fc8f0c858b06bc08d8399071a0cf40098117116e0b4c66f810310ce0afe0d88d2700d6047c60d41af82360e641c6833d0026215c47e860b0c66220429d8f530bee17e422f80b511d222942238099193505964b680c5059e0b441f582bf02ca06bc162845910ae182c31983dd11fa220429d8f53041a2c021eec0c512da0b3c16883eb057e05940d782c508b2215c319845b0a1e10fc154869911f6238c2ee8ec1108e0f7430b42c58eda295422b82c5155a0762162c76d0a1e0d0c19f852d1d66221416287bd0f021b7c3f184d1114a190448b44d18d2a280c45342c5858a1a544758909096a177426842c5920e245c2f08794835f0afc1f5896d058e03141cd8343067a06bc27785bf0bea) (ReplayFast.packedGroup 6 0x51404988cf018a1db405589aa8227031434981bf0236062c1cc8013036a071c0e281131012209c40281d91c9620420ecc0bb0622208412d862b05be0c0c15c844f0eb611a44d5926f2246163440f81e7101906fe0ec81bf038e201a0ecc0110026213c0dd91e48333024c46580c503b208043744145812603143378145161a066434381dd119508060e3882283bb031434381d98492208a0ccc14501262334062866f161a09244124165867a0d043dc4145a04603140b28199013218840a288da8333244c34488fa82cb026415d821e8133024c46488291179024e06280930cde1a2c16883e51052237a049c31d018a024c48d81650eda245c0cc89090132143c28889b311090266049891b018a059418e89170552066448485db01323e8c0d740998126246c062816514aa0c7448b82a90332242439788f50bb618044d690a110d222e417e825b017e02643a641af8eda15ec2c68589087622140f387b48333031418e816512560594062831d0eda0cf419f859682cb024c0b2818f122505960498165122504a619e834100261bdc2f88a4702520adc58741658126059429a88de82cb024c75888df028b10240ec40af8a6a4822049c0c50d2e02bc0a280931556080471b85bf1df20592049c145012602bc0ee8199035e20a413b88e10e5e38dc2df86270c7e486c77c887311a2235c41888d3115a236415281e30bc602f430383d304b60be43a741af833203141a1833f07ca239c482872f0b1e178c46d88f11216102430383d3111a12d481188a304b219043a087470dc21ebc32384ce8333031418e834306820cfc29885ef0a3a486c0c783e511ce21dc41b890b0e5e3a7c2f182a50c0a078c47888b5017a096c17c82d51d4e1d0476c88a3156a3ac20a2c093015e03140a2819903ba06bc13483e510522382134c39b07260cfc3978afb135a0254313826d04d214740c7859484db0e4c52288290a4e1542134c57b11b621cc46888d711a622b42c485e307a6096c58888d8835f102447080950b7e3be446d4199818a1a5c0d74165833205920a2c0af018a1a5c0a281af84023a140d7816582ca063c47b41af818a08040ccc53511a905962618e38828b02bc0b28e85015e05940a2818f05d220a40cc850f0a4206bc4488875054a09a481188a0835f17842af81ae83bb0cf41a085f102522c4c1ff41af90e6223c46c82a503c212d487d419982ca0514057818f105239f4758920903320ba44708873111e22744d982a504d2144c46c419991ca218c41a88a1032609b20c7c531226d059605780c507ca224c432872f11e2181c05f88db081221dc81182a503c2210c4514145815e20a44414129867a0d0422b883e816b1c6c39e40af818a1a5418e876d05a202bc45b863f1c6e0e6c10d40af87360b0c10e40ab813216242c6888503ce10ea04cc1dd018a1db41a1833f0a1a22140f381e3087608ec4384093818a1a5418e801302360bac049808d015e1db452a82d107da02ac41c90410162392c0cc88b705f202d4433831b08fa448c04c40b5867a0d040818145087e0ffa055c11b018a02bc52a82d107da023417586950252219c0c780b505fa02ac452829d04d61d0c3b28322816b063c04682eb11d2392c22588b705f2040c0a240af8236004c05786f7204602d2057c11b0026394204cc8850132181408d80c514aa0b441f6831d0eda0234175869506860d0421f83fb1d3e22dc12d82f9015e02ac41c82a703320514081886714ea11ec2c688f3087602f40f387270eb63a72057c08d05d6046c00988a5015e0a7413587410eb2256c4338129863606c452540998c0a03141688a55063a1db434a833d06820ffc74085ff224a38dc45288f30876096414e826b05f6079c3a08ea7017e219c04ac31b240d024e04981af0502031434a80950252026445241298236031452a82d107da0c743b682eb0d2a0d0c19e8341067e096414e826b0e820a5c515854f11e6101430385bf1c6e10ec17d812910e23acc15e888502ca079c7534297818a1a5452a82d1067a0d040cc8405224a23cc05e82a08503046c06282eb0d2a0e641c6846511d2112c64741af8126408c08d82bf012a0cf419f81af06ee0bac062869711aa227446888e11cfa0a74135872f10621d2446981990dba273a0d7c09302360afc04a82eb035e112c473853511a106be08d82bf191d024e04990230236031418e838d067a0cfc52a82d107da026449583790966413c0e741838bfe101a04cc11b07320e3419e8341035d024e175811b018a1a5418e8399071a0d0c19e8341067e02642318465057e1db416888a507da096414e80931456153c47984050c0e16fc71b843b05f604a44388eb3057a22140f3884102cb02e405f80f90362219a094c2fb0c0e0a7412c81e10c821d043a18ea70eca02e405f832310ce062c18d81828133031404c809502520594160821f9d0a4aba04cc695067a229404c840111d10596415889f012620ca094c8e70132228a04ac33d0801019e062833d058e059408d8095043e04a414b8067057e36c4140891b0c92326c2008446850303140338281067a059414b81290d16229c17182c51076024c64442c5812a019c1608845255d0a060b2811b012a019c14b82bf025225b416380c5067a233444d8db10c92326c0498099105e1bdc45f40678252087c04a896d058e))))) (q (q (q (ReplayFast.packedGroup 6 0x61435788da830b237c04a80ad028a061412486c6830b1b0446d40ad91b602b41008872815b071446e82ad015a061446f80950bb21a1436286ad117a238417f86150fda3adc19281dd85d2220a0c2c1450a761ae42fa80c5111623843478249117902b60e288dd11ae0774056826911bd02b615680110026025434286c50d5a184c45e88e10fda061417f8eb7113a0c9405682eb046507760e288dd11ae077446f80950d0a1b1445e85b5110507760e288dd11a2235c28b86b9018a2b9445e868f11c244ac3b5888e838b07d435f9136828b20841358145038a20520a2c26d02890716410833d067e0ddc1bc803b0a72143c411881903ba202c2ee81c503fd077613e81dd0912031214ec56b0a5613ba13bc2610bf2175a0eec1dd028a1ae441041d985c221fa0a2c1dd028a17b413b80c50d6620820a2c013002247940a2881303ba0d0c19e88230d32031414e880f04c217e444586cf0b5216ac277881d0402176c0ec429d828a204c41182a90d3207748d487ed1d6e391c3b0880910224564403819d05c609d214bc9e104390a064a1865c815302a48d486150bba227a13fc8c7119109de13b881a84fb05144094277828a204c0ee869110421e5441342718bda222a136c1dd04d30cf41a085c4815302a42fb833d0682116c20342459d361eca0f5c3430682269c185860d03d617d438541eb86860cfc0e18504828b09140ee81eb028a20842bd81dd0c66182c0fa8343068214ec2c485d7103e17d42f685f904fa2074411880f0f76498450141eb904e20840ee8343067a07ac2fa856b09de14ac40a41eb84d6208c122833d067e207440a8517047e20340f5850304d2207a0f5c23f101a09ac4118245103a1f1439981ea84d720a440a42459016091441042698a460dda12cc33d067e16941bb41f188821d4a0cdc19b1459070e1cd80110726004c19f81f10a1216420cdc1c30335087e304860b0d91033e1a0833f019e1072049c093012a233210bc675110d07760ee821f042e29ba10fca3104160772100c39b0b0d077619e8011067e209404a88210b562b6a0ecc61110160d0c19f85a30a0a28c440f8adf00762aea0e2c343067e07840f1880d0b1e207a0e1c2e505aa22620dfc2f905aa0c920d8cc0f0ca23022081c28d020506be2a58986835b0a94196419995921af20c6c3ab0aed060e174899482cb1a24138414786221ac20a2c3111d310256322809482530984159411987723b72089c5a70a81040e143841281cf0e9c77040e5826a0e0a05cc3b3149102ce50083f2815f00cc948409986760eda04bc13b247d025604c8145122a025404b8311066e025415888a300a20bb4443409995ca025604c8094815705cc66b40958126025406288cb0d26230c04b84b0812b024c06288cb0d26230c04a889b054609640a288cf012e11a423c847d1182217405f80af115618ac16d80ab01661ecc45f8457096502ce04988cb01ce1e6a057c0bf0126232c30080c50eda05144678343068218fc74f90a11c6e15ec2c4843b110a0c140f3872904fe1f0c3d091330f6623142fd88be8157024c42e88cb012a226c42487eb057102560a28093119e182c06283430682098481188cb0bb21a4c4618095109202bc7a98e9f0c4e22ac51280b3118202e4234847d10ba02ac15c80bf031a1d6c417879d02ca1ecc45f40b98126051446780972046232c2ec80c50d26230c04a83ed0172060442e40b986820d0c0a28093119e02bc74f80972046232c2ec80c50d26230c04a884907320e340b180ab031a20bc0b28465095d02ce1a08343028a024c46780af1d3e408c46585d9018a1a4c461809510920cfc23c847f1c7e2174055818d105d02be04980972046232c2ec80c50d26230c04a8399071a17fc4ac4095812603140a288cf067a0cfc05688bf12561cbc46080af0b7e17f404a88c510ba02fc1bb8093119603143b68145119e143c29c8871055a185c3cc87e108d21efc0d7867a815f232c495872f118218043b682610c160d0c1a08f531d3e189c455825b148a143c55c85390a4623144388885096a0ab43a591dc815b0cf41a080ad08ae060a04bc09301ca02e446480971d6214d445e4097812602e40728103118623240578113012d02be16088bd0a6a189204bc89b1192004c41780af117e02cc22280971971044e04980e50172040c4648399071a1174057c0af1179040e04980e50206039404980b9025222fc1cc838d1092119422581c3109222fc009882f0162177a072c14515ca245419780b905763ca42bc867c8173031405c80e503321a4c0a2811305b9039612481c70dd102e606281990d2618040a2809306860cf43b688cf118606c441782af01ca22ac12d811914e606b418d847d012a15ec2c685890b42167c1f681890b7e10ec44284ef01720c040f388c50e521f0c8994119812606640628693118606c4417811901cb051404988cf018a1db40c5863f1d52428457d8e3708d211e42c4885d087623040a3888501760c140f380e4836303140cc86930126230c0a288cf031606c40dc83ed1c9602aa072c601055e03943838e9b0b723a9a0a3c33d067e00ec1f44119831602ac081c1bd102502ae00983990232024c42e88ab0c560cf44248a250572040c3ad875d0e8a1c5c0a3843f089622fc055882f02ca226c20082a3011a09aa055c30304b6) (q (ReplayFast.packedGroup 6 0x19c1cd838d009a031402680c303ea00440098067067a0d040e78657112a4a4c2708acf2389031612c8574809b013406b8910809b030c02681e30026019c34282ad019e07ea061c0c3018a035e00882330a560592062c011028a21dc29985148187030c008801300ce0e6c1c6833d018a15d443b8533159a2b3c32e40c58022004c12c8066818700440098067009a0964287801300ce0e6c1c68343067a0d041c988950aea17d40e880c322e2070c32e86a51d3e076454c40c38026019c0a284f514a21974131824303b101362878011028a0cf40b2804d070102b609b822100c1024e09c81ec8027051400981c5009a0042009c96d0026067c049819b0d9a02b40d980c3018a186c1c6839b031e15bc10f8399067e250c7a9867701ae11746eb8e111c2a37c424789b081af0d0c009896d0126030c062861b0682067c0cd86cd1d3e06cc1c6839b031e15bc1cc833d07fe10144f380d71b19066e19f838d0736063c009819f0ade06cc6eb848d015a26c46f840ad8366030c009896d0126031430d838d0736063c0cf856f06860d0405686cd1d3e066c0df887b10de0b546c6419b837a066c05681b3002625b41c6839b031e067c2b788c308da38520dfc2a5037a02fc0cd8343002625b404980c3018a186c1a0819f015a1b3474f80110a4e06cc10f8685098a3d4c31381df04b6092416a81ff037e17843b441ff85fa063c009896d01261a1447b81ff1205092617e801312da024c342890f11fe07fe0cb832883bf0bf405f838d0736063c009819f0ade25b40498685116222cc0cb846d163a0ca20dec341067e066c20a819f11e1066e4b68013033e024c05686cd02c6030c062861b043e0e641a08393067e120c33b8419051a3d4a056c01312da024c06286a9015a058c0d980c30c360e341cd818f033e15bc1cc833d06820e4c0de840b0916385423988ed07fe12a413040ad815a066c0dec48d067e0e341cd818f0026067c2b781b31bae37c47e581de833702b41f0801307320e3422e896d033e024c36681b30186031430d839b031e15bc10f8341067e38445828f530cee105447a844511dd02b60b181b300260e341cd818f033e15bc1cc8393081602b42418e1508da23ea056c1bd087e102c0b181b3002625b404980c5071a0e6c0c7819f0ade05141cc83930d52122c70a8473015a112c0cd8858837b102c1f081630366004c4b68093018a0e341cd818f033e15bc0a28399072607fc12486a9091606f4130cd5902de3852124c1b300260e341cd818f033e15bc1cc845d1c2107fe1f081b300260e341cd818f033e15bc1cc84651c2106ce0c7819f0026085a062c0c30a1e067c0c7801312da024c1a1833f0d9214f42c780c51212241c43a88910bb207840d981fe818b0cfc1a1819f002625b404986c90186063c29e858f0a1e03142f088771126248c48841eb875e077c3be836083670cfc008833d0b1503160cf80c4835f379c6b58e310afe380a0cfc33d067e00441bb801312da16ac049418f8186063c2958010833706f4256418f8686004c4b680930186004429786c90682063c2fe819e831f0044061853303a5035e4b6801303350316009891281872914008404b81ae32f2009c011035e004c4b6804b018a117c0d98ecd0a6a063c71c404b92da004c02584cd0186156414040c3802206bc009804b12da030c0a28ac7009a17b40eb8343067a14bc27741dd84c618e40ee41cf8bea07aa054cb6f179a26d45bf40958266048463a404b80220cf419f85ab06ed004e1008aef002206bc10080950492004c025826901623b3c1c6806b0bf20e643bb80c504e60a2405486390cb2045c0e742498bf207ac123c1d70467051429c851483d70d0c19e829c812b025435a86b9040217e422c811b07360a5c1308011028a0e6c1c6833d067e15cc261903b09c207441bd81eb00ee1fa2100c011067a0cfc1bc8145002201340e941cf839e214a0eec6090bda3d4a0d7c1af0c1618cc054801103ba14cc0ed41d990fa22ac0ec889883bb182c31980a903a5071656380108097051419e833f00960de20d7c60b0c6600440a28515035e2c047a941af867a250c2ac9258833f0e6c551419d89c206ba0c2c5e50c821fdc32941658a36074a067c7330fda1862061c27f0d9e0312056c91b11ea11cc43440a986860d0413b4095828a06f48fc4011815a235404a88bd11b6030c46e86990552031405486a111be033c00887670fca0bba008c011002606fc13a8e47115a0bac42f863f059a08ca067c8df117a237415486990022004c0ce81970466217c17787ed1d6e06fc456863f059902a645e88d50186237434c80c50552004400986cb019e06740cb819f0466217c41886d522b2227405488ad1d961d82067c8e105fe235446e8699018a0aa429d814506860cf419587670fca42fc46885f7019e183c32e82470b5613bc0eb40cf8ec61fe43b387e511ba234c23585af0c29030e45e80cf11c21a4406180c50d66077446f40cf8a761a9c138809281871a4406286b311be033c4008eb70ffa1e0c3148011002619544688165064e062c0ce8197033e08cc42f88310582030c77b4165854a0a9c43988310a6e277a067ca0d02ca11a4235885f019e234a04ac095030a236c29d888b0bea17e40ed4185812a02b446a88e111b61aec062868d0d6e237204ac8df012a) (ReplayFast.packedGroup 6 0xe941549117031a00b44da8d1d1d0601dc0358bd9029e2a0c57f8cca831b0ebc78e84eb1ffa046c1f08e6d0c8a15340c642ad875e433c3c586e717be348c013905106ce3e44667816321ea38d2154c1af1c1e403c70841af855a0acc16281af001a0aa42bf82b0858b003487282b7058a15fc6e042c5875e0cec3f38a830f0e395c3bc802d136a0d9c7c88e5d08ce34640b18cc90afa422c87942b3855a003415990e50afe387a159c57f1c410ab600682ad05660b141548dc705821f9c4da8ccb14363472154d139001a2e6c3f382a8858f37243f389b5199a053c68f42c5801a43941608a830f0e395c03b806907223c5a160c49d173a26c43f38163015243d45ad42b3855a0b04713913917950ab6234800d004e0b1454181f30f161b9c82882b321ca0ab2162ce0f0583439470842b183e636fa14cc6510e0a0ac2149c3af0676366c9278ce682ff0a64149817f1e610afe6028f3917e50af621982748577128424b8c6283e7006c0f991ca81bf15141d791150f1e1f542c1801b244a037a15ccf1b09be0dfa159c9b506ce058c15942b7805a12746e687e713623e444da8ccf02c638d487a8d228567328467b90f51b810ac63288f3c81c31814303835c81bf00b488a8787223a395c07090aa81b70cec00d80db236a073c06f91aa855f44e461442ad993e436c2a98cf485532d644da855316d902fe05f8e22854f036406d42a58276048c5b040bf82c6059c87a8d16817b0f1413e400d9a82003479480bc810b02141ef40bd9aae3f646ad400da22e0032053c545005a0ebc19d911504b2447405387890f0e08a404c8e570ef2108c855835f017e02f2008c01113ad0a8e008898c819b004406640dd80220372065c01101950a860088850853b004435540c18022030214bc01124210a36008905c8253004409442818022421213fc0110c6909f6008909884ef00443ab4275802239ba138c011073d028600880a0802b004400a425d8f0e470a006c25d001a00ac699426d82ee092a135cf5f1acd09a613c893084c74074375425f9fb2017a12eca3f1ab100360068c0c83c742441c891391436078c00880650baa01a4925839104363fac18985bf0b9a3e2c85980a11fba13ba118c5a3046100360068d4104b700b4124425996a24452124d11d044a091e9359090848b01dc006423380fe3f3a10bd01d0f0d07fe3f987868233151c08c41fb8c9a126c0fcc7cb232104662ce811883c7171c7f541dd8c860872089c4c30ee500360068b7681d715344b4404d8cf203aa021c37f234d00366a081e3008600340268f29004e443c60b90c9044234c2006cf291a82009c01d800d03c60774887811283bb2adc6b54113956e35c2026c7dd0f161b9c3c38e57141e18141d78c131522451a021cf291a82078c00683a500d607740fd80270226443c54b81ff098645a44ae8305141e13dc013910f0fba1e2c373878f0db21814026822b03f21ce402189ab0a3107fe0f1800d007642d2089ca0f0c0a1f743c3833b1ada044c0ad814f1ac2459466b41fb804e35ac8878d7083bb078c0ee800c82271f743c38e571522321c72e81132155078e88b800c8227006407040eb804e395c3bc91870b2603aa070ca0f03ce472c1be82ab090d02f60898174801b350401380bd046602f400681ff1a820ebc070808f182a46ec60940e1801a07fc6a08559048902f605e800d181629f453f850f1a820ebc79387dc817b003428789d8801b350401380bd001a08cc1d7801b1ab246ec6ab400d842e350428790f724a2335c0708c81003201fc013833b0fba283c8e5837d0f12078c155800d03f612e4369872c81c308340708d40842f350405e8027042e1b8c119c2331a71085e1d787dd0f0e1de489f8e57004e0cec10680e11a6a34ec7948d3d0a8a459488e90ab014e1d4411480bf02ea108c089c7190f3a103a070c3af0036077a05ec0110ab23504013803b017a085c87b824519023c74928811b19ae01fc4a98d3713ee34f40708379022509161d7825714821f7456b8a0f239612d42f3878b03c61b9c87d82ab231102f62ac8d41004e439405e8ad70467443c7948d3c817b358469c801b0179087e7cd84e51c7a1dca10bc01b003243dc6404201875e0cec88a854515d107fe00b801b181503868878d38817b0ebc3ee9087075e1f748e582571482283c3c3878b0bce0f9c25a87790dce133c89f91890f7a02f415580e083e70ebc3ee82571482283c3c3878b0bce12d40f187790dce133c27d90e123121edc05e824483db050c73241df9f2e095a0eec03b156d07660089042839f097412f86d0838b00441d641c3891a15644a185a90cbe135c2738975074e10bc0dfc45d21ba15d20dec041170d06ce2a490290b81067e2fd8f688337109c773418f805a0ee4546800320c506167be80b882cb156c73c9166828f11a42bd8671028e274a0a2c2a713aa1f62033c3af00cd035e8b38eab0ab5033e08f80c5a0063082061c03103e501364ae8fe5222602fc1828f8680270b940c24011802201340ee89f8802301340088201002614d4311401384020134008801307360e3419e80c30a5e15bc10b8db08187188c026c013067a368c0268013067a0cfc6ce83af232a119a033d19506c1013602684f100ce030c106853c81870134123801080cf004419e833f1f1a0dea026c0110026))) (q (q (ReplayFast.packedGroup 6 0x3c8c006895d221e3e4405f4075823205540c68085005a443c1ad80bd0fba25747f2911300ce1e240b1840b044a13c47a18efd01a601d41d286c3001a12744da821700d6053c79f8cea80eb0894016835b00ea00341458f91136a07ac921814f01063cd474680f11352370c5658395073a0a6c18b859a83d73cfc67c40bd805a443c1d7835b03d60e94361800d219e26d43c38e571cba0894035814f1e7e348a042c02d031a443c0aa8247075e0d6c791800d051612748678f91136a1e243c38f431dfa1de44c1840b048a0e941aa8f11029e021410b837f1b12296c67591a7017a3f4a042c3a5055a346453880bd1f5a10d4042424586b63c8c006802d136a443c79480da83d700b48878ee51b99063602d835b1e4602620aac02d0232091c1d7835b0756063488781eb1e3a3a2c0aa814f048a433c7c889b50f0e07ec58c80da83f7151c2cf905b19060f1467941eb87560d6c53481af0019063602d835b0319046601681eb06b607ec8878119001a3e444ae80bf9dca02fa15bc02d221e3b94716411980ea04620f5c11903d60d1412383af06b600b40fd910f00ee01d4006849d219e26d43c48f431dfa42e40348a1b02360e2c1c88f8d0226130c15b829919d507ee08c805b06b6026403ac15500e907ae89c8118835f0ebc0d7411980b60ebc1ad81fb013207ac08c926d2376000488782c59e522f3a08cc1eb00b60d6c0fd809902322b5c5e641eb80b60d6c0fd8099001a04641d7849d219e1e243c3876f0ef2087c26591bb0692000488781eb06be13dc160d0cf0f0e395c1b3911d1f2247540b687b304561cec3cf421f80b60d6c04c800d075e433c8438345058200b47c88bd2816f02dc85b41fb805a087a08cc3ab06b6016c1d7802d19ca003404c85531f22443c0fd81191a2e0ace8c28c208233167c88d8ff7098617d408c8bc91a22059c7744119823202f433341fb805a443c7c883ab068a0ebc86789b5210e036c5b08b6b054a151c1e2811904e22dcc20f81fa856347247624293886e09c2123c02d00b60d6c2878099043f055410f407580ea019210fd11d04030894935806a831b339404c40d1843e03420becc2118f503461d4925121ee01a410681d703a6138c26a80d104e60a1c14282830072143400a808b0b9e3db410c824106f214fa04ccee50131044e10587870f22395c3918e5d044a092c18e81a701aa3cb4017803103ae074c75589390b35028e01780a303a50266006828b02fa044c0c68201093a31448de87891e863bf404c91171f1a130c14c8c22813312748de87871cae397411287890132107c3bc8f43005a3f1c1d7828b222e28cc6008b411d7a44fc044829308160f7a100c28b031a445c62b418d8ab206346288201185e1f9c06f8bef097a2d02100c247042212748de87871cae0ebc8ea85450f1e1f542c18789013210943bc876f1dfa3d0c3c8833b005a3e4410081eb130613e41588a4f05320f8c1a386da8563289c1f190171f19091e10682468493037c5838be6848f15141d7849d237a1e3c3ea8583005a1e1c72b91d50f12026421287791dfa3d0c7c8820101be07ac4c189e5166e13e41f18a4e8403306c7cb829883e72fe406f8b32831b00b462b8a2f18b630ac06f87dd223a2cf43c48787044a1dbc04c8e570ef23e3420f8c2113061c2426184e309aa2ff42058349031a175a089c00d051607cc10083a5005a383c24e8fc7048e46f43c487871e863bf404c8e570ef2107c72e90ab044a058c848849d0492096c1498a17171a3af414c85c302250a4e24e83af160e44fc5268c9108163af40c68a4e84b72db45838c76849312741d290f306aa130c14c8292848f0e9468f8e8300d601dc0a78bdb1d76333210bc2990c7a293a100c02d042e12747e38249237a1e1c72b8e5d044a091c24e91bd0f0e395c85581630a8a0ebc3c787d50b061e2404c841f0f161b9c0168fc7040243cc12d8b9b20a2327a12dc7e701be2d62100cb6d19ea29b41004249893a00b46e482c71a3e1f9c4d88f91199a058c79b8e32842f00b46db8e2901be09245e541f3801a445c01681f3093a3f1c10b91bd0f121e1c7a18efd0132395c20f8e5d215608940b1825b0562127410681d703a6130c2718a5905323b0c6c885ab04990ac6879820d03ae130c14c8cde84b712748de87871cae42ac0b18e5d044a0ebc8ea85450f1e1f542c187890132109420f87790ede00b47c88fc701be07ac4c184f9048e1f9c15890f313d6096a158c9ef04b70f8c106901703ad085e0f98a830f0e395c72e8225005a3f1c06d821100ee42e412783d50a563e32061d24b01862af48388cea81b700b406d8b9f19f22a0c7eb8f910f16058c6e186e7087241448798ca281b7127401687e7150607ac4d88f910f121e1c302816302d605b43b78e570ef239744c181e701b62dc45ae90f517a907ce1458e1304b600b40f98b97160e1f7488e8c9b0f0e089472b821b18420e444e48cf083e700b406f87dd223a28443c48787044a08343b780991cae1de40eb821b083e30844c184c309c63d645b4840b06920636044921e82fb0ebc006818d02fa445c6328c57035f085c867417d831a0034145817d0fd206bc617857f03e63e345a0417d946a3164618802d0fce3e444da8bf118be07cc6018b43010605f4154d24b1f1600520d7c18d0fd23e720c6c00d035e) (ReplayFast.packedGroup 6 0x3f6403a41fd80ea04fc81681eba43a019c0f5801d04c601720f5cf7b193d04fe033910f222a00047be4075928601d47948e1c80eb082c543820b00ce0d6c0fe8f29243a04fc0f9800d026e01d46be413f827e48740fe8f2900ce0d6c1248ad1194607ac098800c8493082c033835b04d21984947800d03ae074c2b58ec3238d04fe90e81fd1e5204fc105806706b603440f9800c827f019c1238dbb027e328a123c20b00e907f60338f291ef636ca0f9c07b01da3b7a080c13d1b19037e769813f2499034609c8100811704dc6c3407593fe019e0339117048d019e033808b008603440fe80df222a3f643c38e57215630840b181f31e72092403a41fd848e03440218253222a1e1c72b90ab02c6022c610802d223a0894105803b00ce07f45fd8f8d1e7214ac0bb824c848f091c06842538086094c90e8c4e84a703440168043221e31943f48f8c83fb022c0168f91221e3ca4033843f075e0cec88a8af5223a1e1c72b8779184247544c1846707ae1604207879f0f361cc421581fd0c6226844d1899f0b564282068cf2901a106be21683a104ee324c1f740db8866054479c8099862a036a033c08b0316010c1d7835b013200b479481af221e316c634849d219e1e240338fe51e8613dc61282c1149d06be794802d06b6022c0c580990086094c0d7808a84a7443c62d41878c9e13242b041298c06181c23a40f18252076a045cf290115037e0218a3f189d029e21392748117010c628818706b6003412380a7222a1e1c3bc808b00f600b488e8467044a1604129820d1f1a086412790a10a562542045c08b222a1e1c3bc8e570a1e010c1d7911700ea009c89f840b223a42ac06f80f1044a058c61684a51e1e086a053c187014d091e0218fd9189909161f88ffc830f061c068421fa05a3e4a0f5c35b00f6082c8908efb2432092a0c3d0e506b6003402181eb15d6061a0f5c04306b601ec105850b205a0ddc0eb894d0fd106fe31c914e830f010c7ec8b4082fb392c24541758a960a4a05ac22b016a05d20aac3a30cbe12a46958975037d044e0a1809e820304dc6cb40a78086313c0538c4881e30ebc19d8a0f0fba1e1c72b87791cba42ac89f857d08da11c486a40db819a061a068c04318a1022e0218c4e80eb2cec021c04307524254068404380b60d6c0898043010a42e403b80991d060f5428783768087016c1ad8113010a02643ee87870ef2475c006804300ea3ca40f58b07179d021603c804d82960192021c0852172013402d835b0086052c04c850f041644e4016815d22390216026807500b60ebc1ad80850116003404c849d0796010c3c381011cae1de407880e5043e421c1d5918b23ae2d5c14680da81e30ebc24e83cb0f0e1de472b810100ea462c8eb80db01e2091465081551939022e03c8065029605f2042c04d00b60d6c042809900861f743c387791cae04041ad8085001a0ebc016806f23ae089479f80da810b156403a835b00f201940a5808a809b016c1ad804d010a091c04c800d04b60ebc24e83cb0f0e1de472b802d00de08948eb8f3f1c39096e7f38f1c848f27b40be4085809a016c1ad8fc901320e940358fc9075e0d6c006849d07961e1c3bc8085048a3ca47f391d717bd021603a83a500d60ebc1ad8fc9001a12741e587870ef23ca47f3851e809b0e9484883a500ea016c1d7835b048e003404c850f0fba010c3c487871e863bf472b8779010a01ac1bf811b234e462c016806d1fca475c1f08d8902c6102c85384391b2201341228b91078a426a026cb4d192a168c0264247874a0c1c02142158842123c3e591c283f7052c03c8fc482ab0eac14640f19b620eac1469139173103460aa811300ea0d6c01681fb1f120034068910f22d22c1c07840d186b6044c7c4800d03f600ec0aa80751e52034412d41fb805a055408983a906b601a403b8f2916e2443c0688b6c82bb08940eb81d324ae086a0aac35b02ba3e24089c17d02260e9403a815483d72d548888cc482fb3f24089c04302260d6c678817d02bb0574006417d82fa156410a417d8226010c9008db8808701d402d835b03d607ec00680991096010c1d790cf0f0e1de472b807502fa091488991d7048d05f65a491111e5205f2021c07503d607ec1d7835b001a433c3c48f4300b60264287849d1096010a0fdcfc903d7044c02d83af06b607ec0068099219e1e1c72b8779136a39748eb81ea83f707ec10ac07506b6022e03c80690722019410d8feb045a173c2df85cd0ee613bc10681d31e1609cc1438215011614ac00a8f77007107ee089807500b60ebc1ad82a7055a3f240068099219e1e1c72b87790566009c122911102fa3e440fd42b386b63f240068559128644e41d589f1005a3e448eb80bd16e219cc7fb42ada27201d41ad8c6d16c60914900800c854f0d6c90089b50019091e7a88b7083d708940f5424580321274153418d893a00320aac15f00d504660ff91c28227044c08c805b06b602641d7800d02aa00848dd8a3f056d055603a83af056631ca089c05b06b6046404c800d075e433c3f39087075e433c3c387791cae1274287807506b600b47c889b523ae05f463a8b49078a01dc85c806902360e44089411980f201a41c8887881e33d4463d40bf950a2d2205ecb6b2272346203ad0f700e9021624e82168087494c1f0804280eb0d6c0168075031a)) (q (ReplayFast.packedGroup 6 0x271c341818301ea12ac4c041e19b22449c0c140b7849a08bc794857109b2093431b91f5238e13a427584c31a5618744e38d9103d607848a7822d01de0ac494180b683c3087c0f041eb823607ac05281d31fe20052065c2091c82080c06589ba856f255c4b0868d12c9070621f81c0807f016c01f40b1a3fe02c2159c3a701d5035e28780d682cb143c0b242a98b9e0aa2068c0d12465067e307819e83bb0e740ee41038782040a156c43520f500a624b802885570e841fb42a98b8e264a153c3510975062650c8ebc819b03340c44293875615ca0dfc1bf0ccd0a3660e8ce1025a360a02ac055041e3e2a009c94f127e25444a286290d16004a13fcc3b00be367a136c01f15f109ae0798e4d2069073e0e7826b04da127c6a5427780ea34dc0b38cf28043006c010801f1661073e0e784931aa109b624c84911a9109ae2508f5f092a357a0f5c1eb03c1029605281d284d3251c170894084cf251c4b0868f12c9098e00f8ff284bf1bd40ed4253810600dc76242478c1e44ba122c083087a045a0f0cc471bfa32dc8268daa80cf019c621418383c226940c189bd05ae26fa0f5c1eb207637146de8ca507620dca10fc22b043e2552115cc6700be372a10fccc703d7318c61a8c5d0fae2d1a0f3c7890f0e1bb472b91870002009402e8b3683c30c744dc89a4839f1c9413541c1893a47020cec0d9004a38120c7c0251f21061e09d8141169505e60a09148828b1274934413183260512092c16f026e02aa078c3b11db60f2a076cfb51e9d03a624e8c0c81c31c7c38e87111cae458206fc49d131233ba062c0e90535030e3c991e68157126491e408984ce1c7a03ac16f0155018e00e806280cf017c6d340439d62074a018c4eb124e453c16480f0805f17dc13f8666804f0ebc0138031005e0d6c0218b150fba030c018804307423ca403389fd005e0d6c3c487870dda395c72e90ab044a058c03a801d1e32430c02e821b001a088409287090aaa3dfc4fd80891d29030e1ad802f0062010c0238bc280873ca403389fd006200bc1d7833b008603143c4878701863bf472b87791cba42ac070898308ce0894182840b222e086c3848543073a15543a983d701be3f6450b8ebd1f6a408206fc1e7179e28741158bdb084a1cfc27981870b750316794802f24cd030e0218f29006200bc03387890dda01d4861914104422e2203acb5d1fb2445c5ac4043806200bc1ad80431fb2445c592404380ce0ebc06183cb00ea3ca44fe802f179e010c5ef40c380ea3ca403389fd006200bc1ad87870ef2119c27880c317be3f6488b8bd88187401c2758ffd07460dfc1fa83fd041a169c871407580ea1f72021c031005e0d6c24d804281632d340a18b5480eb1e1c72b8e5d044a1e24376802f00ce01d48a08e97179901d63c38e571cba08940178e9716b5011e7cd856d09d63e4c122820d0b4e2c8c7ef404387463ff4275835507ea0ff45058bc7178a13040ce85d6807f2d9c09680fc806300c41d78027879a019c00b8027075e0cec3c3878b1cae1de40e786e71cba42ac0708f2f007e078405d8305228e0aac394911120dd00c60188067147e023a018cb95005f010c88b80470086330c033807500560d6c058800d0fa245140078031005e0314061811b01be01440958ac302f233ba06fc06700ea00ac021835b0162003402387d1228a03b400780c50186091c08d9041041601ec7c2802f0062330c230805107fe3e9409583db062a33c2062ccc3041608840eb8a9b0a563f0a061d1eb00cd02c603380750056087c023806700ea00ac0588051044202b406286eb13c633ba058cf8d0162019c03a802b1b5902c6261804700ce01d4015849d031e02c40e085668163330c1108a9b19be016610980830551011e021820b01be019c02381af008e4694033404780ce01d40158c988087082c033804306b607ac129811b0262030c02c811b031604e409b89771b26020c1fc8f1b0162011c00a40c38262094c08d81eb04160d6c02c87dd0f0e1de423384f100ce444c1128fe5081625747ec813104a604dc0614059801a01ec0768f8500b20d447c6413184a6019c09881af827a0142098ccbb005a094c0f58cc30416019c1ad8fd91fca444c20582250262003403d826c826304c409b873518d63e449478a3b1f3606bc6c4425b9986084c7c581d884a701d403383af139a034e11080508187058c0698cc30416059c79480c30431092687780ac83d707ac03a8559097907ae03380750056082c021835b049207ac03d91211f020b3c007813d0286326c7a0895c83d709240338075005607aa124c06700ea010c1ad8f81044247aa123c1431aed087e09b8d7683fb04dc0988c8c83e7130c56241eb86b600340988c9881bf13940eb407583d6445c06f80751fb238620f5c06701be04fe0478db081bf037c0f5835b243a082c82c81f3001a01d4033813f026e3f6402f8d7a827f037c0f5921d20b201d4033813f00be07f20f5d21d01be012403a806703d607f47ec8db7028635ea0fec0df00ea250c09f8acf1d2e08bc116924b1f160a6c040801483d7097c0334049a00e249c543804903b1037e03a80df03fa40b41ad857b243a082c03381eb02620494006843300f644840078cb1078e09d20fec35b00ea487406f8247043e3f6464f41eb827e07aa06fc1fd0492487406f80668493) (ReplayFast.packedGroup 6 0x50c2244245848a35e40958cf0848b050c1a6424399d20182001c48f0842452c0018cc0847b0ba40d241cf8272125c1d891e312de08542ae81ce846f18341b5422b81b23262108c4971a65015e1088056843f075c0e981d9165507b66a687ab200907ae0138dd683c3125c6ac41d58b7a100a0e8c0271ba9073e0028b0a837f1c0c1f089208377009c61b41a1804e329a0c2ca891e71060e24b8b7682cb0e2c86940cb828639cc0f640b78596091204bce67175d02567e88e7b080d022615390d280cf19ac74984ed06b1008e34289db24de3b440c189808037008c05b8089074e006c87b80671a9632bc6c48321212a352c6c4813322722ecc06c8f291bfe341c04a81a102ce352a04ac71d1cae030a033c01b01120e9c0118f2900ce425425090f7227236241908095012e128405c87910e46069c0d280cb01a3059c5b540cb81b2436463a4097a272025a00dc023003637b2061c3bf212d006e04480231e52030c0338d890196385c068813702662fb4041908d09860ecc0138c3900361fbc59f401b8036095a068c02300ce3ca404480c31b12032c0688e1681970c842508c2d1b8604dc05c81850f2200743918c9d21524902061c023016e3ca46aa84a11b120c8406180cb01a204dc0908bfe81a3034462541258942059c49780b881a3007c0c240cb98c2346c8cd86f10e42059c92040c3864212846168dc301721e4439182772481025e68d90d917a9022603380b70d0a12bc0e780231b120c844e183c312ad019e05b8d550047025c0448499004602dc3428f291b0a0c840339139018619c41d390f7212a36147948f6500ea06040b280d0818743dc5dc8cb502660492033cf290046022404b8067016e3614061867106421a141d38f290c7605bc0654165874e18ec4bd84592451034603a818101a249bc4cb40d180ea06044cd40c3836a3112033c685016e12c401180890d0a12647948da90ce236141908066812f02240118d85064202dc34284af09323ca406883ab0c76025c6fd8671138a05bc061899a812f1a147948d850642126404b813b22723ca40928bb881a3034404480231b0a37ac0b283bb0ce21264210813b0dae1e9c3aa816f08ed059624c8f291bf63114210813b0c9a098a068c089004636146d2813b01a244e45c9812582de483483580aa81a3369409d8c270dae1eb43918124812f19c40334089816e351c011c089074e125405b86851e52008c31d8ba921ee44e41d383b1092a025c1e787870f22395c39180d102de4834055813316b903469068b90812f025c5c040238112034405b8685092a3ca40118671074e06fa011c3b1092a305c1e78f9102de1e440118723184a02ac099812117e6076460240cb933a030c4e54097a1ae425403a408981a202dc3428f29095e12543428097011219c40654089892a23e40b2849511f202220b2cc171aca44e45c0801b16160bcc2a184c30525025e24a828b0d0a06ec33889db0d0219ec8fa831b0b7e2664154827681130744044913918b630940b7813b02ca025a0e8c3b1092a0f2c3c38e57241902261d8849517222d145e7832102760eac210816f011206920ddc3b1186636ec69e816f22722e7c27f86fd0e42025c6be40d181a202dc0dd8671074e12543428f29037f18ec51c41bb892a3ca40dd801f076212547948d5b12de04dc02841bb876234f41e7816f0f1a04dc6be41b5824a04dc75f40d1892a02dc3428f29095e034433889db24de3b444c090730305034605b8f291b660ec424a8f29003e03444b741658f521b5a0a5c2f105ce1a6a065c06713b60c747689135130102de34285591286004a033c9db24de270a027c5991e65004e00983ab1e3a052c07540438dea0752009c0431526010c1068013254e06fa021c04f211a004c02780b700ce0e9c79484c31d2e08b4117843101d6010c0a691c901960ccc14d8ad3146e2bdc597801f245d032e0a68431239208bc26191c70456032c0fa81e10405032e1c08164816f13ac7fe83f11c7a2edc144825e80cf004c02783a71e523b4474b80eb0086019c199823d046e40d415b81b51e71019e8e3838100cd010e751804280cf27044e8868f13a5013e009804f1b22453c74b86391d723b240ea8237047209a449d404f9e52004c768914f1d2e18e402782371d723b240ea404fa29e18e474b8eb90cce3b242f681d50472099a009d1ad00260e9c91440138026013c74581bb1e39013e794801324de013c2b884eb09d2473c3c280671e5215c48e784eb098602dc0658dd31c16485c70340cb804e378461f8da104da379205bc4ab056d019e121807b06f6156c0334013816e013c2b884eb1e5215648e3837b0196095412881d123ea004a065c57109d6471c1bd80cb1e52473c033855b04723a5a033c27f004e019a065ce770ae1013e02780b7875648a2027c04f006601ec105826a809f02dc74380cb078627d402741e195a6249450f404f8512171c6958f2924de074c81a804f229e44b47de8faf036a0f8415b8a3716362bdc59081131b21032e2b884d90b6602dc79481e1065e032a0f0c57109b213ac2d98f29016e0ccc197906707020da431b83c3049d02de05b86090c16271c51b8b1b15ee2c846c883b50286123c4b7809f003e0f847fe8ad283071a0433d82830b7e187a05bc57109d213642d98f29016e3bc40e880cb03c2)))) (q (q (ReplayFast.packedGroup 6 0x4a54627813d1979019e07683d0806b04ec0978cd6805f00d4017804080cb395c033405b804e2eaa020c027174500be01a8065005e3ca45e2402f805e0ecc2e5805b016e3f24020817102ea0f3c3c48f431dfa045a0bacb75136a2d8208bc217022d05c65bf89b516dd02de01785cb00b607ec02080b68293061c5ba8135169902de0de83b3079e1e2477e8f43016d045e0538cd68227051421f83cf0f123d0c04a811316ea2e2c09a92228227050404f84530ca22f4a05bcb77042e2f0a04acb4d16ae2d2c8db8b5a80b710fc7e48f1d012a02dc0af8a0b00b502de12680959e3a046c1d984eb037e2efa033c16f012a0aa2017c5cb005d010624e8b76801f003c1b6403f82ce066a017c02f1676010401f8bc280830ecc02083c116a63c0c505849b016e26dc5574041887e02c4089402f805e0ecc21f8b3b00ce40644fd8b7523e6073c8678d8903ce07dc020406781b22f0a017c02f167600fe80c81bc805f00bc5e183a300ce262c7b883e107ea2cec01f83c112f211ba05bc5a9178d00fe21f803f016d019e1d183b3087e2cec01f81131ffa0ff41fa8351222a1e24376805d000a019c19a84a70b52133481b4113850602da033c3c1074610fc0ba8fe31f8215dc0338543218a27c205bc09f177d00be0178bc2812b2b548bc402f82923a3c1d18ffd07c200bc7b88095170e044c5df409589ae3ff41fa83fd13d202dc84e402f8292020c7fe83a3087e0d448c685a9012a00bc8094095872a3b8c08b86391fc500d603280350129019e1d1817503de06cc7da405b874a0f040ba81ef07fa0fd481c909d0aee15cc2d48fe2806b019c02d8f3b006903b63808560806b172c02d8067006a03b2020c225031100d602d8fc90766172c01a849d219e1e247a18efd042e010201ac3a500d610fc0b8815f0af645a488a82250f121c2410d82191dfa0e5c2aa810d006e141c01a8e49234e067c1b24035874a01ac21f815f0432043400a821b073a1c241b1818d06a2075401a418d874a1c0c1f784c320ee49543288a7a82e30e94035811b076602340a78171093a433c3c48f431dfa085c028417199ae151401283b3222a447412c87890f1e1e1c1138229000a1c443ea8fa7239a0df47fa858302e2467a076cf3b1f9200941d283b30af610fc03580d901da057c6ac90cf1f221e1c3c58e570dce01bc20d822514a6332410c8035043606241e0810d0b620f6401b8351097d03b61d2814f03ba35644da8fd714e2174c06fc3c104fa3d747da8f4f1d29019e2e5805b031a019c00b83b301be2a748848a7914ee07c2033c07d0252445c2a28559004a15ec21f9115223a1e243c582251dfa1b9c10d87090722155403382010ca206c45148f9120a206246c480ed17c90806012911d044a086c2aa83910ac2258c2618c4d03ae0d6429289dd12be14444b3418d80b6172c06f828b037a194401285450766445488e87890f0e08947a18efd1cae158403684c302c6063410d81d703b60e4410482730bfe0d620c6c18d025e086c3848391073a15541ac8fbd14463ed20c6c651042a06342468c4b090a06240fbc3f51e9d0636328845307c249ac1ac40df81be04a662780d98a9a13ac74b80d9131d037e14981bc81b308ec0eb40b58dd6395c13d405b816a016c06c911707660034867878b0dce1e2477e8f43004e063486d8129074a085c670841b01bd04a601283b3001a433c3c38e57230e08940138559087e01f410d8709183a0e44033837f196503660138fc9186d016e1d98017221202d400691150f121e1c3768e571cfe45040138017153a016c1d9843f004a200c036822502c6322c146917b1f7902d605a837f200e07aa05ad00f03d50256032809501b23ca45848c510316445c70d80b503e2123c2108128816b005c01283b522d645a43c4878706fa47343768e5703ee32140368305017602d2065c2210195036604a8f2901b2356a0f8c017004a0ed48b58fe106fa1e243c386ed1cae450426e40d9876a43c462840959f92025486d8af2812b025406c8f291a1d03660f88af30032127406c919c83e33ca41d281f10aa632fa0f8c9c9199d037e4e48c8a812b2bcc0de849d1e2a1e247a18efd042d01965ca8289048a037c04a8085076601e49008f2300d2019467b8ca10722046c0128232812b0214012854500f20ecc21f8f2300d20e4410d8feb044a173c2df9187012a1dcc37c8e5709863bf43c38561237a07c4222881681bf34cc2e582450512037c69982010562154c6d842b1840236c464c8025004e04d406c909f1b3a09346d7420185620804699814f044a009c1d9849d219e1e243c58f431dfa1b9c20d8c97147a322414c84c3006b0864109810d002a00d4187420184020ac601283b3230e395c3c390cf1a650aa62108f12849b0eac2a68d088467109c11942458b9609346148b95048a127487686ed0f1246f41444245848a0a22149c14325290916013843f222a1e243768e7f028609142308d271aea0764109803504a509366148289172a093494a428b802e2a7402042899e5236ca132cfa90dd5081e8a782cb0022099410381d6814b019400a80a502bd06fe2478421037d0a0e1f08ffc82cb0dc40198f2b0fbe105c0b2427f878209f2136d16b1e022982135c2cb043909a63ba834e84cf0ed4830426385560d4a12fc0271bb109468ad9114849b) (q (ReplayFast.packedGroup 6 0x2fe05f8f23076a050424d83c90f123d0c3b780a7200a2d220a0c141013a2dc41188b7282832d741188b5e817f3c8c05f412f825e05045a440bf87660ce412c80be82872dbc04e8f2316b504764948b3681fb001400780b101d7023c59d40b1a402003c00285cb01d603f459d8f291e3e007c02f811d14222f3c7ec825701622e942619237229e0b2483381d8823b06f47948143023903f60758f2901f9051e0a18050823b44ec12886ed179e284c5ea40fd9d1e2cec058c0b101f9045e3f98bd482231fcc5e440eb81d62d9a07ed22704a23daa076c027167209445d540eb9e5203ac5e28251167503ae07e812d025e2cda022c1430779010674b824101d500be1d3801a801f25fc002c00f000a2e52007c00500823ca402285cb005e00145de80ed001e2f0c5058198801f2f140ac92511f361dcc1d2806b037a130c5bb843102363e6c5d38a0b16ce059c080848d03062efc1e0800f055639e422e821922b205f2080c545237a04743c487911dfa1c8c11e856081db011401780050f622ef2022cf290089018e1108062808b172c002802f177a04440768b3b008a0ed45e1877b022d03b659d804516a604045df801d076a2f0c0768bc7092a06bc4b74101803a1dec08091808223172c002802f177a0114088807d16760ed40a3811796a6007408b856912dd051e505819a822f060c5df41118b96011459d8bc5022e04440a684332392084c5a98a0b037a04f4101822103e6075a088cbbf16ce10a40b98df716a5026e08f830c808b2cec04d80c3008a044482c8bdf16fe2dbc5e99115023e07fa088c0c3076a1dec5ef8b7f16de044418691148137011404d870d1e8a0ed482c8bdf16de2f4c6c68173222a04ac3c6409b87f23ff45a14045813601f459d8045018705440c24045818615641da8e3b07f206048b587890dda011403a81830f1a2bc449a8933023608942d686b90662086a061c3c1085a0ed471e84c32262150c8b587891dfa051c2b1811b02a208843c68b6102ce2dd204dd16b0f123bf40ab8f4507f20e840ee8465028e150c280404596d6297c6c440059e520014017809b008a07441d2909502b200343d881a1004e3d2c67e409b800a00bc06180459b5a43dc1d483b51f1234cc115806b24a2046c64c8d7719de00640b3909700fe1be437e80450e221c8404d8b7d0209030e0618f1f02aa06243d8818d24a205720c6d251004a3e4488a87870f16395c3739097083631d20c4cf891ab63e249288cd7222a1e1c72b918f1aa9055606181551c263c848de87871cae483470640c381861ec40c6925102ba3e241e0842d24a206220c6c42d1f1249446ad83c1031305fc88a87871cae0ecc012911d09fe08940b1817d8782062410c841102f9030e7e48d530186384c88a878b0dce106c65c40c3874a07dc4e48e13222a1e1c72b8025223a030c1128a6b031105766878f4b197d05567e48d52800b3ca4002401b8cbe16a49144005800a36cc00d8005185205541d98e97044a1bfc4014155a22a1e1c72b8017239a07d40ae8a06812349140eb401b805e00146d98dad0122169c0aa801b1dd636d20aac0270ef63672048cc291b6208340eb8051098608842514047804e30f2011c3b312dd0016017800503a2008c02381ea804706ec12f9117004e0dfc3f884c3094608846c04005805e00140aa80230b96063c048877b1c39024621683a107821dec0c88f9b022e01f454a80910335045e7cd8117085a0e841e08f5d0e1a129424082ab0336003c91681ab0c6e06320c8cfdb2229063e0aa8023031e0364716418f804a0ed406c911503221e1c6b18e57140e01b4112818e83373e6c5d3842d07420f047ae819b001d05560aa8022801f10b41d083c105560a8c208800f0559066e720863703a63b0c1254155876a05520c7c163031b0f0410d8219073a3cc40c484111e1e122c25390a08047008c1da85cb1892314421680250782151488a911d0f121e1c1128efd1cae01b40b18f3103120aac10c841121462b6208bc3c106de25e41b783a10782098a08ac17b0229008e0118c48812307dc151402387820a046274005805e172c00281bb004607440488027008e378a048c02703a202440dd8027002e074478f896f008e2c540808ca8812312546eb81171bb5001601780050121051e1d083f91c7a2ac42324005800a008e78f8154800b06340cd818f1896314478f819f18a6008c5d38c530ab216b40a38004804719c424a8559174e16b4011419f8ab23c7c1b785ad000a0c7462984950ce2008c0e39270800b00941e687871cae463c88e82250ab216b42a28005091a067c5f480192541067e71e8f4509862fdc603864b00cd066e62580251f2230320c7cf1f18960cd42548005804a0f343c38e5700da058c8c7818f039603541be800500320afc57a841f1d222fa20c7c14d17f5063678f8c4902ab005c06990c68253183c11b4117891a197c2d481c3201625d486e8ab2816f052c02840919e3e024405b8129002e0364088818712dd02de0488f1f0252005c06c8d8d022e05542468d8d08623a4405b415592de04ac6864117802e388427e8d15004a05cc13340ed8b520552048c0ed022e024406c818783c23852048c0171e3e25bc08d80d9012206142b241718576304424a8c18822f036460a818f18bd03b606c8d8d1c223d1405bcc4f1c3a) (ReplayFast.packedGroup 6 0x12a46e881cc80cb02546eb8095000a424c00283b3009230dc032808d1c7a130c88a8a2104422a7c04d809e80cb00147c684c301a6019204ac00500920e848699221054e01ec033406583fa2b12029c00506ea012602981d100ca00147fe803100920752036c027000a44e461b406580a6097c02981eb00a60194006800500f63a0c0138053186e4064028406580ca014c12f406580a601b404a8027014e378c032825c814f009c1d9849d237a1e1c0328c3904923622036c06d012b424c002406d80a60ecc24e83cf0f0e395c0138005136a01b478181390f1a44240b1800100de089410581d304360e5c1ce8f31013e406465480951a01027e10581d319c2322c04ac26f04b501b61d9849d079e1e2477e8f43004e001461e8f8d09860a6460e405380a601b203ec2850541014e0028371006604a472d8cc300f6014c7a48fab05220a3c0b28ffb1c8239541ab406d800a019e1b8803320d2082c01981d301820ad414b80f880b703a4624404d842236ba01bc3c104fe12142418f5d08223a52014ce11091e3852011c43302a2020c18a803718fe1fec336829a80432fa41f38c488027009c7948dd8801f384c5218cbe800b008401192511e52009c009800f000a00a45c2802716720034036805a805300840118013001e00140268b770052362424b8b9107662cdc00f896f01b615a2014c005001e0134009802100462ddc0758433038a01f404a8b45167e2d1c0b8816f0ce202e4033878f023600a43bf8e8d0192052c49e409580da2f540da8be080db04dc128404d8042003c002877b01d500a609b81331661008e7948005001e004c0108023004e00a40268ba2805300a45b3406781723d5c0554029a1ee2ddc5e28b53177e28145048028809b172c002800f002600840118b67170e0f040268b77178a43dc0b383b502420f041d4842d04e205fc5a98bc324b62f0410681d703a6130c271827302020a8c779848d08223c3a026c42d0539008e79480270026003c0028023001a47ec5b28b39170a04ac8cd801f02ce1bac1338e570e1e001c0388105044a0b0c10c4023800a003c00980210046023c03e8b33166a2d145a183b502ce44543c487870ede395c036800122fa2d0488a87871cae08340388225006b1c2410c912d0495008e3bd8023006a2dd2011cf1f030201f40118b33166a2cfc090842902d2125c02680e1126624b40d2845905d224da011c0cd22761bac033809516e2008c5b54095a2761bac128811680cf335c3f98b7a806b2d8459b862d1b11008e24b83b3003e03344b74021801e2ef479480350042004c007800516ee008c0338f1f0132433c089878907ce3d0c04a4099829e01ac1c7809921e5019e002800f0026008401a8b7700ce2e4404f80e516b9027e1da813b21ea058c04f4067804600140078013004200d45bb80a700a20ecc24e80e5219e2d6c3c486510a8a019c22184c31f3a2d62053cb77037a04ec87a81630766027e24e90cf0f121e443b787230346035492383e1069600041b34023800a003c0098021006a2ddc2a981490aa60eac013854d004634240728b4e8047008c7b5809f17a9008e072802316ae01943c34035801e2ef4009800f000a3ca45bb803522ae2d1201acb3b0766437a010c00f002600840538035015202dc0a2920f02ea19440fc40a7817e029a05bcb7916d22f2408887872409029e01a8161009b01f40c0891f00ea03445bd4023828a470c93d83ca8043003c0098005004202a405b8f29006a01340e080230c9249dc0ba87890f1e1e1c3c88f430ede1dfc72b872308a63dd4053900519ae2dc419091d50886069c071869c816f08c405b4035806a2e245bc812116d100d601a82a516e902de5de80b7067209645b34021804202fe1d580411d1502de5b889b5170101365c48b7916d22f3c5e883210249008e5c189b516e50086009800f000a2fd47948b6700422cf44da8b34804309445e791571701004e02680bf029a10cc076800f000a3e240098d89023a2cdc1d88f291b32007c5c88d9101ea19c401183cf130a1e3c3bf80b680270014007804d017e172c07680eb029a10cc8e48f291b32153413a826b078e19ec74b80130426089411f824101ce03bc59d802104da2d72010c0212552094409e82e712962d7a077cdd11e71039e59f8a1517aa094c5ab813d04a102fe0268f8901da01340078005017e04747948b9116c236242148b3702e63bbc5a6815701ce364407a867101e103360958b66817f003c00280fd01da013400780050b9602fc5a18b33074e033400d8b46819b3ca45a28b3f076212541e487870eaa455205fc0cd017e023c1d3854d0a0247a42bb40cd82ae023c74b82b30a9a08b4117823f04823fac06681c90b8e03ba076c04d0b9601440768e8f029a10b48e4811502f60b2425284850406074c0eb85fd15da3b0c8f640ed809a3e2400280ed001e03f60398b3a81db01347c4800f1786013400780051e521dec05880ed017f155c5998127166102c62a683a702ae1404784404d80a203f4058800f000a013404280bf17922da45e683b106723c8c0b98b55024e3fa42a282c4817f02fc791812f00f204645a481ed16d50466328814102322d5a05fcbd316de123c791830916b5013607e8079009a003c058800501fa2ef405f814282830f9c21384510f4e1c3c4f982c30ba9))) (q (q (ReplayFast.packedGroup 6 0x46041914f1d2e0b24008924b01b9029e09a80a681530e044b840a7824600aa052d0ed0de239c437786e70dd6395c379875f0272005c01282210ca23c941c283871faa46fc8ea80cb08a2065c0ca82f7007a17ac14f40a3884e059c1c4409d89d6026c7fe4089813a2c52040c7ef24960204044405986fe469c07f8972806b082c02c80348143431437c90d0813f02ec098408999ba022204ecf450185026e0eb8fff03b5025e096826514c902462a2822119b102262a68e97208e3ee2043ce8f016101f622683a900d6054c0ad804d00ca3d2c00d4035a49600d4117822d018901d63f7914f0592081a038c0892441000600084c680df000404b406d8002043a032c0011a0901760008ae280b700046f84057800237b202ac0011725014e0008da2809b0004656404b800237ca024c0011be9011e0008adc80870004570403b800233b2015c00118dd009e0008bb4804700046f740218002373a00dc001175d004e0008deb0002351c7c48002801f00046f540058002351a001cc410003006c0008f29000a00848ab8e1300260014010800f003600041da80030ab2250c794916b0f12026c376876f227646cc09b83e1157a008c675400fa2d61e2400d80011e521bb4947913a800b004c01080050066000479480270056006c0008f29001d009e002803300023ca4013802b8fa2356a013c0011e52356c00180050416006c00f8033076a01ec079916b04ae1e24261804304f1004e000801280430004053401b8006001489c8f2918a200060028003243a000401580030042006c02383b500763fb40134047809204e409b8d78807700ac024901b1b59009e3c487870dda395c3fa805c80370084015801b00922b3c0138d9f076a000c2ac8943000a453c74b822f0fde0b0c112820723c233d200dc0210056000c013818b0092001474b8225003600cc3bd804d15e23a240b7827703b2327200dc049157e006a010c021000344543c38e57076a000c0028e971f1a0894261806f000248ba00dc04906ee000c1d38005041615644a18e971f1a006c117822d1cee015412080d680570014105802b0076007c111403b809234cc015800504160ed401d801f03bd00ee01d800500f60194057403b8006001403d921d04160282015c003000a44e4015807b181900ae002803b000644e40158c0c807701b4001402b800a00cc02940218092008400240298756153478e8d0902bd00861578002801b059c83040038042023c015800500060034013805b0052143c01d89b500ae01dc32d8ca91436340201dcc5900ee00ea014c005008e00cc001800d1b1a00a409d8f150f221c8c0388c4f00ee3cb406a804a80e30034002805b005601c403e8a1b197901c6002800d005601240384047800a0034024804706ee028a02dc005001a1134627404b831600340c38261034500ee6ef865b1c4d00ae001802101ca00a60068005189e113470840038042023c00680571ab200346c68f23010a001484883a92172046c010800d0076012c02d8029005601d463c8003199101d604e8179084202f202dc005014a016a038c4bd17e1015e0068c4e805700140068d5924fa313a010c00d009236c2006c00d005600140108057014e4454006857b013e062c002820b0042330c1da80490f121e1c3768e571e3202b43f78091015217242aa80ab043602040438225193a01d403840a9800a082c01983c1048e02a4055c0050416012404885550436411c117829b24963222053cf29016d027e01080491a660014019807b00a71f4405c404d831601240264021801a00ac057400d800a014c03b80210cb6027c05f80a7001a125c0b7800500ee42441d484ad126602ac0c040bf813e0084029800521220ea403b865b014e00340138ddd015626d467f40ab800a286c06040a7804202ac02940218042001466180770092078c05f40a180922b9c002409f814e014c002807700d20e3c1c590b9013e029405080c1800a025603b8094817f001403b804901460ddc032c0331e5a019400240a194360282051d0b900ee0f52050c3d5041605fc0af8f8d0a56095412780a301423cb2055c005014b01dc7918094813f001485c820b00ee01241ea837700663cb410f807d800a01dc02490b907aa0ddc019805b0416029202dc00500ee01a41c590b90416330c0248f2307aa0ddc01982471e5a225c0dc81b7035201f4951824b063203ea029c053017e029c02d802080af015c055806480b7312402d800503760ed41e587890ede40140558be88043029c029809f004102fe0138005017e2ca461b40bf80a6001405380210fa200cc0dd4021804231342659177069102e60328f2c816f01246d940af804e01246ce40a985220a540818ffb03ad029e002844d000a029c054809f0157082c05781d28153029c00283b500a602a403280568153313492d8be8814f001422681ba813f001402484bc812b082c7c6806502ee39847bb407d9f1a2cac102406584163e3459581d280a730a4024cf29004e01f40298049000a02541ba820b00ca37a204ac07d00a6009c00280490a1e082c6ec80658742423c9108f8f09b6019203ec00500f6161412f8053804e0364029406586e2019466980c7050a141c0b240658fbe01f47fd4053800a0254032800d00f6014c024820b096e3e340e98177238e092c59585ad044a) (ReplayFast.packedGroup 5 0x13400f80ab077e00b400b800f0ef6021c002800d0572014a00bc02100ca004400d8017005e007a010c01100360074026801f01560efc0168e8f000a008400780b521d90086008802d003a0134747800500a204dc00d801f0ef6022401080530ffe017a017c0ab077e02d4532400d823e003200fc01100ba172c017802d003e10b404780530742037c58a401f81560efc008802d003a010c023805b001e006c0268545004a005c0188005027243b47768fd50de61bac377806502c605ac0b6875f1cae1b9c783880300a20b0c11386510442029400f40318156004400d80170a8a007402683bf005a3a3c0328a65012e1bac1618e570ba2200a00fc2f5063e027c753803d0e5606b2008c0ab003a0134008807b00ba330c01a40118022014c02e801f01a600c402d401f8022014c031801f00b6001400e804d019e0194028813700c2090c37981630f9e3ce4048800e803f0044056400d803e0032008c011006600740268345097a00fc010805d003a0204026403f803a013400f834520c63ecc002401199860074026805d00ca004404740338a1e017a016c01b015615ec016802f007e00cc022805707f20efc00b8025003a3ccc0f486eb0dde035472b86e70ff64044832916f14ce298c26e4045804a36bc79986eb1cae02bc80881631e7233ba019c03f006602ac02d8f330de61f3c007809100a100fe01980d300b500ce06c8053005b015c019818b011e0424016800f008601140284033811e00b4055803f0066022c6a94033802e00941df8093006500fe89d86eb1cae3fb48124033828e354a016c057005a058c0b9802f1e720192017c01d009900b600e804d01560efc7ea804f00a202ac2bd8221025604dc002805b00ba019415e80b3078d008e2658268803b0074029808f00660014011800f007e019478c86eb1cae3ca402583bf00ba172c7f688031cba006c03a8020804700cc002801d00a63c6437587791e52012c1d3854d005e00840168f631fde008a017c77b00ae00bc02881b50091007606c8f29003a012a031c067004100ce055806300660076028801d011a016c2a28d2f153a130c007809b232500ce7f6803280c700cc7f6813f00e6014a019c03301560efc40186f90dda01c402d806300a101c6794804b00660efc038808d013a014a057c4ff14ba0efc70b4071803a200c11a86f90dda1dbc3ed913a8067006c0388033015b40b40294071806602ac02d8053003601ec02880630dd61de42a2857b003a2a74697800f09860e8403891630042475c01140ab9e52012a019c01b041601cc02d807b068a023426980ab06ee01ec01980f3206902ae03d820f2069)) (q (ReplayFast.packedGroup 4 0x1944034839100da08741618feb0b7e1dcc26185610f921f347d487710029000600280090002001c05583bf014e002c008842700fe059c08387130dfa13fc00d401180020192005c001000e002405583bf087e44e4425805b0a8a002c051806480170ce40294009800e0132000c0070012000402640098012001c21f80108003002421c8001212600740028051000e10fc02d80f700de194402c80ab2126006c00c83a50b96106c0f286e502c63d0c77e8217091a00da004c00121260014003804d00ae067400d4001803a01440028007001600240038005003a10fc07b806f08020004054400b809a19442ac843f001642e403b820b002d002e32880ab00161514013802300a90076003801d012a006a00ec005000e445c026800b9f42014a004d13900b5001e00280ab0016001c0328009003a02ac1df808301323cd40b184ff0df21bec3b786e700d60e9404180251eaa014a00ed0b90035002e00e805a8013053c032801d0156016c003c00700120efc0058006803b3a2c2a983ab0081001e2138545077e02842db80070e2a18ba005c00b1519005e2ea81d703a6042c2fe8b2b1d86278448e8949032624da00ac02b069e00ea008cf1d02be3a2c2a6821b229e44e4014822d0472043481a8015050e00e2006c02100ca004400d8025003a) (ReplayFast.packedGroup 1 0x800f000a003400140058002003403e801280030034001800524020002002c05b015615140008079077e3f24791808500a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25481 : (runProg 6 (evenMask 217) (s25481,get4 s25481 0) p25481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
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
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h36 h38 h44 h56 h66 h71 h82 h85 h88 h94 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u88 (R u85 (R u82 Z1122 82) 85) 88)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s25481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1015 u18 18) u24 24),Z5994,(R (R Z1015 u18 18) u24 24),(R (R Z1015 u18 18) u24 24)⟩,⟨(R Z2165 u108 108),Z6928,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7811 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4328 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1378 91),Z6313,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2429,Z7192,Z2429,Z2429⟩,Z3262⟩,⟨⟨Z618,Z4672,Z618,Z618⟩,⟨(R u27 Z1564 27),(R (R Z6636 u44 44) u108 108),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2626,Z7367,Z2626,Z2626⟩,Z3413⟩,⟨⟨(R Z772 u71 71),Z5116,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6791,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2824,(R (R (R Z7698 u44 44) u94 94) u108 108),Z2824,Z2824⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4036 u8 8) u56 56),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1115,Z6038,Z1115,Z1115⟩,⟨(R u37 Z2278 37),(R Z6986 u94 94),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3101 u108 108),Z7834,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z486,Z4448,Z486,Z486⟩,⟨(R u27 Z1397 27),(R (R Z6501 u94 94) u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2455,Z7254,Z2455,Z2455⟩,Z3292⟩,⟨⟨Z674,(R Z4752 u8 8),Z674,Z674⟩,⟨Z1622,Z6688,Z1622,Z1622⟩,⟨Z2678,Z7394,Z2678,Z2678⟩,Z3472⟩,⟨⟨(R Z798 u8 8),(R (R Z5378 u36 36) u56 56),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 Z1936 101),Z6847,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u88 Z2892 88),Z7740,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4128,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u88 Z1237 88),(R Z6201 u104 104),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2332,(R (R (R Z7009 u44 44) u104 104) u108 108),Z2332,Z2332⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z541 91),Z4524,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1430 91),(R (R Z6542 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2537 u81 81),Z7279,(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3308⟩,⟨⟨Z690,(R (R Z4834 u8 8) u56 56),Z690,Z690⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6727,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2699,(R (R Z7454 u44 44) u108 108),Z2699,Z2699⟩,Z3563⟩,⟨⟨Z820,(R (R Z5713 u36 36) u56 56),Z820,Z820⟩,⟨(R u101 Z1995 101),(R (R Z6865 u44 44) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2932 121),Z7760,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3786⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4220,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6261 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2378,Z7029,Z2378,Z2378⟩,Z3201⟩,⟨⟨(R Z588 u44 44),(R Z4588 u36 36),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1511,(R (R (R Z6603 u44 44) u104 104) u108 108),Z1511,Z1511⟩,⟨(R u82 Z2580 82),(R Z7344 u94 94),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3341⟩,⟨⟨(R Z721 u94 94),(R (R Z4898 u8 8) u56 56),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1788 u36 36),(R Z6768 u94 94),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7475,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3613⟩,⟨⟨(R u27 Z941 27),(R Z5871 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2117,Z6883,Z2117,Z2117⟩,⟨(R u57 Z2951 57),Z7786,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3984 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 (R u82 Z1026 82) 88),(R (R Z6003 u44 44) u108 108),(R u88 (R u82 Z1026 82) 88),(R u88 (R u82 Z1026 82) 88)⟩,⟨(R Z2169 u108 108),(R Z6935 u94 94),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7815 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4360 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1382 91),Z6325,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2433,(R Z7238 u94 94),Z2433,Z2433⟩,Z3267⟩,⟨⟨(R Z643 u5 5),Z4688,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1572 27),(R (R Z6645 u44 44) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2644,(R Z7374 u104 104),Z2644,Z2644⟩,Z3433⟩,⟨⟨(R Z776 u71 71),Z5176,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6833 u94 94),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2837,(R (R (R Z7713 u44 44) u94 94) u108 108),Z2837,Z2837⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4052,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1168 7),(R Z6060 u94 94),(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u37 Z2291 37),(R (R Z6994 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3106 57),Z7838,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z498,Z4468,Z498,Z498⟩,⟨(R u27 Z1401 27),(R (R (R Z6508 u44 44) u94 94) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2477,Z7262,Z2477,Z2477⟩,Z3296⟩,⟨⟨Z678,(R Z4765 u8 8),Z678,Z678⟩,⟨(R Z1630 u24 24),Z6695,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2684,(R (R (R Z7437 u44 44) u94 94) u108 108),Z2684,Z2684⟩,Z3483⟩,⟨⟨Z804,(R Z5441 u86 86),Z804,Z804⟩,⟨(R u101 Z1940 101),Z6853,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u88 Z2900 88),(R Z7746 u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3743⟩⟩,⟨⟨⟨Z177,Z4148,Z177,Z177⟩,⟨(R u88 Z1247 88),Z6211,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2345,(R (R Z7016 u44 44) u108 108),Z2345,Z2345⟩,Z3172⟩,⟨⟨(R u91 Z550 91),(R Z4540 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1487 85),Z6550,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2552,Z7284,Z2552,Z2552⟩,Z3312⟩,⟨⟨Z698,(R Z4857 u8 8),Z698,Z698⟩,⟨(R (R Z1733 u36 36) u38 38),Z6748,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u101 Z2732 101),(R Z7462 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3569⟩,⟨⟨Z824,(R Z5748 u56 56),Z824,Z824⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6869,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2936 121),Z7764,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3810⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z4248,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨(R Z1329 u18 18),Z6270,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2382,Z7034,Z2382,Z2382⟩,(R Z3208 u94 94)⟩,⟨⟨Z593,Z4612,Z593,Z593⟩,⟨Z1515,(R Z6615 u104 104),Z1515,Z1515⟩,⟨(R u82 Z2585 82),(R Z7350 u94 94),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3359⟩,⟨⟨Z728,(R Z4903 u8 8),Z728,Z728⟩,⟨Z1814,Z6773,Z1814,Z1814⟩,⟨Z2781,Z7482,Z2781,Z2781⟩,Z3619⟩,⟨⟨(R u91 Z967 91),Z5956,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z2138 u44 44),(R (R Z6910 u44 44) u108 108),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2955 57),Z7792,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4004 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z1031 82),Z6008,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z2207,Z6941,Z2207,Z2207⟩,⟨Z3052,(R (R Z7820 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z466,Z4400,Z466,Z466⟩,⟨(R u91 Z1388 91),Z6333,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2438,(R Z7244 u94 94),Z2438,Z2438⟩,Z3274⟩,⟨⟨(R Z665 u69 69),(R Z4712 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1586 91),Z6658,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2649,Z7383,Z2649,Z2649⟩,Z3443⟩,⟨⟨Z781,(R Z5214 u86 86),Z781,Z781⟩,⟨(R u101 Z1892 101),(R Z6837 u94 94),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2853,(R (R (R Z7717 u44 44) u94 94) u108 108),Z2853,Z2853⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4084 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u85 Z1178 85) 88),Z6084,(R u88 (R u85 Z1178 85) 88),(R u88 (R u85 Z1178 85) 88)⟩,⟨(R u101 Z2310 101),Z6998,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3124 57),Z7843,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z507 u66 66),Z4488,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u91 Z1421 91),(R Z6518 u94 94),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7268 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3300⟩,⟨⟨Z682,(R Z4772 u8 8),Z682,Z682⟩,⟨(R u88 Z1641 88),Z6714,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2688,(R Z7442 u94 94),Z2688,Z2688⟩,Z3512⟩,⟨⟨Z810,(R Z5481 u86 86),Z810,Z810⟩,⟨(R u37 Z1960 37),(R Z6857 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2917 57),(R (R Z7751 u44 44) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3752⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4172,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u88 (R Z1251 u86 86) 88),Z6223,(R u88 (R Z1251 u86 86) 88),(R u88 (R Z1251 u86 86) 88)⟩,⟨(R Z2354 u38 38),(R (R Z7020 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3178⟩,⟨⟨(R u91 Z558 91),(R Z4556 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1502,Z6564,Z1502,Z1502⟩,⟨(R Z2565 u18 18),Z7291,(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3317⟩,⟨⟨Z704,(R (R Z4867 u8 8) u36 36),Z704,Z704⟩,⟨Z1752,(R Z6756 u104 104),Z1752,Z1752⟩,⟨(R u101 Z2740 101),(R Z7467 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3575⟩,⟨⟨(R u82 Z924 82),(R (R Z5783 u36 36) u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6873,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2941 121),(R Z7773 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3817⟩⟩,⟨⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z4272,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u82 Z1353 82),Z6284,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2395,(R (R Z7181 u44 44) u108 108),Z2395,Z2395⟩,Z3219⟩,⟨⟨Z605,(R Z4636 u56 56),Z605,Z605⟩,⟨Z1520,(R Z6624 u104 104),Z1520,Z1520⟩,⟨Z2594,Z7356,Z2594,Z2594⟩,Z3376⟩,⟨⟨(R u7 Z735 7),(R Z5012 u36 36),(R u7 Z735 7),(R u7 Z735 7)⟩,⟨Z1848,Z6777,Z1848,Z1848⟩,⟨(R Z2801 u86 86),Z7486,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3635⟩,⟨⟨(R u91 Z980 91),Z5968,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2148,Z6914,Z2148,Z2148⟩,⟨(R u121 Z2975 121),(R (R (R Z7800 u44 44) u104 104) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4016 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),Z6018,(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86)⟩,⟨(R Z2220 u108 108),Z6945,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z3077 u44 44),(R (R Z7827 u44 44) u108 108),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z478,Z4424,Z478,Z478⟩,⟨(R u91 Z1392 91),(R Z6494 u94 94),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2445,(R (R Z7250 u44 44) u108 108),Z2445,Z2445⟩,Z3283⟩,⟨⟨(R Z670 u69 69),Z4728,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1597 91),Z6663,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7389,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3463⟩,⟨⟨Z789,(R Z5294 u56 56),Z789,Z789⟩,⟨(R u101 Z1898 101),Z6843,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2857,(R Z7727 u94 94),Z2857,Z2857⟩,Z3716⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4112,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u88 Z1233 88),Z6175,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u101 Z2317 101),Z7004,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3138 121),Z7851,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z512,Z4508,Z512,Z512⟩,⟨(R u91 Z1426 91),(R Z6523 u94 94),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2503 57),(R (R Z7272 u44 44) u108 108),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3304⟩,⟨⟨Z686,(R (R Z4795 u8 8) u56 56),Z686,Z686⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6722,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2692,Z7449,Z2692,Z2692⟩,Z3539⟩,⟨⟨Z816,Z5596,Z816,Z816⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z6861 u104 104),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R u57 Z2928 57),Z7756,(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3776⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4188,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6250 u94 94),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2371,Z7024,Z2371,Z2371⟩,Z3187⟩,⟨⟨Z576,(R Z4572 u36 36),Z576,Z576⟩,⟨Z1506,Z6588,Z1506,Z1506⟩,⟨(R u82 Z2574 82),Z7301,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3326⟩,⟨⟨Z712,(R Z4887 u8 8),Z712,Z712⟩,⟨(R Z1763 u66 66),Z6760,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2753,(R (R Z7471 u44 44) u108 108),Z2753,Z2753⟩,Z3589⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),(R Z5848 u56 56),(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R u121 Z2093 121),Z6878,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2947 57),(R (R Z7780 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3833⟩⟩,⟨⟨⟨(R u88 Z393 88),Z4304,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u27 Z1366 27),(R Z6307 u94 94),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2414,Z7185,Z2414,Z2414⟩,Z3245⟩,⟨⟨(R Z614 u108 108),(R Z4659 u56 56),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1554 27),(R (R Z6629 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2606,Z7360,Z2606,Z2606⟩,Z3384⟩,⟨⟨Z753,Z5071,Z753,Z753⟩,⟨(R (R Z1866 u104 104) u108 108),Z6787,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2805 u86 86),(R Z7691 u94 94),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3642⟩,⟨⟨Z1009,(R Z5987 u94 94),Z1009,Z1009⟩,⟨Z2161,Z6922,Z2161,Z2161⟩,⟨(R u121 Z2979 121),(R Z7805 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3891,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u82 Z1016 82) 88),(R Z5997 u104 104),(R u88 (R u82 Z1016 82) 88),(R u88 (R u82 Z1016 82) 88)⟩,⟨(R Z2166 u108 108),Z6929,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7812 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4332 u36 36) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1379 91),(R Z6317 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2430,(R (R Z7195 u44 44) u108 108),Z2430,Z2430⟩,Z3263⟩,⟨⟨Z621,Z4676,Z621,Z621⟩,⟨(R u27 Z1565 27),(R (R Z6640 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2632,Z7369,Z2632,Z2632⟩,Z3415⟩,⟨⟨Z773,Z5139,Z773,Z773⟩,⟨(R u37 Z1879 37),Z6792,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2827 u56 56),(R Z7699 u94 94),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3666⟩⟩,⟨⟨⟨Z88,(R Z4040 u8 8),Z88,Z88⟩,⟨(R (R (R Z1117 u18 18) u21 21) u24 24),Z6040,(R (R (R Z1117 u18 18) u21 21) u24 24),(R (R (R Z1117 u18 18) u21 21) u24 24)⟩,⟨(R u37 Z2281 37),(R Z6988 u94 94),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3102 u108 108),Z7835,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z488,(R Z4456 u56 56),Z488,Z488⟩,⟨(R u27 Z1398 27),(R (R (R Z6505 u44 44) u94 94) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2464,Z7255,Z2464,Z2464⟩,Z3293⟩,⟨⟨Z675,(R Z4754 u8 8),Z675,Z675⟩,⟨(R Z1627 u24 24),Z6689,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2679,Z7395,Z2679,Z2679⟩,Z3475⟩,⟨⟨(R Z799 u8 8),(R Z5381 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z1937 101),(R (R Z6849 u44 44) u108 108),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u88 Z2894 88),(R (R (R Z7741 u44 44) u104 104) u108 108),(R u88 Z2894 88),(R u88 Z2894 88)⟩,Z3724⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4136,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u88 Z1244 88),(R (R Z6205 u44 44) u108 108),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2335,(R Z7012 u104 104),Z2335,Z2335⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z544 91),Z4528,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1447,(R (R Z6544 u44 44) u108 108),Z1447,Z1447⟩,⟨Z2541,Z7280,Z2541,Z2541⟩,Z3309⟩,⟨⟨Z691,(R Z4836 u8 8),Z691,Z691⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6728,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2700,Z7458,Z2700,Z2700⟩,Z3564⟩,⟨⟨Z821,(R Z5734 u56 56),Z821,Z821⟩,⟨(R u101 Z1996 101),(R (R Z6866 u44 44) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2933 121),Z7761,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3789⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z4232,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6265 u44 44) u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2379,Z7030,Z2379,Z2379⟩,Z3205⟩,⟨⟨(R Z589 u44 44),Z4596,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1512,(R (R (R Z6604 u44 44) u104 104) u108 108),Z1512,Z1512⟩,⟨(R u82 Z2582 82),(R (R (R Z7346 u44 44) u94 94) u108 108),(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3351⟩,⟨⟨Z724,(R (R Z4899 u8 8) u56 56),Z724,Z724⟩,⟨Z1800,Z6769,Z1800,Z1800⟩,⟨(R (R Z2776 u38 38) u56 56),Z7476,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3614⟩,⟨⟨(R u27 Z945 27),Z5918,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2122,Z6901,Z2122,Z2122⟩,⟨(R u57 Z2952 57),Z7788,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3988 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 (R u82 Z1027 82) 88),(R (R Z6004 u44 44) u108 108),(R u88 (R u82 Z1027 82) 88),(R u88 (R u82 Z1027 82) 88)⟩,⟨Z2170,Z6936,Z2170,Z2170⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7817 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z455,(R Z4364 u86 86),Z455,Z455⟩,⟨(R u91 Z1383 91),Z6328,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2434,(R Z7239 u94 94),Z2434,Z2434⟩,Z3268⟩,⟨⟨Z647,(R Z4696 u56 56),Z647,Z647⟩,⟨(R u91 Z1580 91),(R (R Z6647 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2645,(R (R Z7377 u44 44) u108 108),Z2645,Z2645⟩,Z3437⟩,⟨⟨Z777,Z5177,Z777,Z777⟩,⟨(R u101 Z1889 101),(R Z6834 u94 94),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2839,(R (R (R Z7714 u44 44) u94 94) u108 108),Z2839,Z2839⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4072,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1170 u21 21) u24 24),(R (R Z6074 u44 44) u108 108),(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨Z2299,Z6995,Z2299,Z2299⟩,⟨(R u57 Z3112 57),Z7839,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z501,Z4472,Z501,Z501⟩,⟨(R u27 Z1402 27),(R Z6510 u94 94),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7264,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3297⟩,⟨⟨Z679,(R Z4766 u8 8),Z679,Z679⟩,⟨(R Z1631 u24 24),Z6697,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2685,(R Z7438 u94 94),Z2685,Z2685⟩,Z3508⟩,⟨⟨Z805,(R Z5443 u86 86),Z805,Z805⟩,⟨(R u101 Z1941 101),Z6854,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u88 Z2903 88),(R Z7747 u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3746⟩⟩,⟨⟨⟨Z185,(R Z4152 u36 36),Z185,Z185⟩,⟨(R u88 (R Z1248 u86 86) 88),Z6219,(R u88 (R Z1248 u86 86) 88),(R u88 (R Z1248 u86 86) 88)⟩,⟨Z2348,(R (R Z7017 u44 44) u108 108),Z2348,Z2348⟩,Z3173⟩,⟨⟨(R u91 Z554 91),Z4544,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1493 85),Z6552,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2553,Z7287,Z2553,Z2553⟩,Z3313⟩,⟨⟨Z699,(R Z4858 u8 8),Z699,Z699⟩,⟨(R (R Z1734 u36 36) u38 38),Z6749,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u101 Z2734 101),(R Z7463 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3570⟩,⟨⟨Z826,(R Z5749 u56 56),Z826,Z826⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6870,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2937 121),Z7765,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3811⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z4252,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨Z1330,Z6272,Z1330,Z1330⟩,⟨Z2388,(R Z7177 u94 94),Z2388,Z2388⟩,(R Z3209 u94 94)⟩,⟨⟨Z596,Z4616,Z596,Z596⟩,⟨Z1516,(R Z6619 u104 104),Z1516,Z1516⟩,⟨(R u82 Z2586 82),(R Z7351 u94 94),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3372⟩,⟨⟨(R u7 Z729 7),Z4910,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨Z1815,Z6774,Z1815,Z1815⟩,⟨Z2790,Z7483,Z2790,Z2790⟩,Z3620⟩,⟨⟨(R u91 Z970 91),Z5961,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z2139 u44 44),Z6911,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u57 Z2956 57),(R (R (R Z7797 u44 44) u104 104) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4008 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1032 88),Z6009,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2214,Z6942,Z2214,Z2214⟩,⟨Z3074,(R (R Z7821 u44 44) u108 108),Z3074,Z3074⟩⟩,⟨⟨Z471,(R Z4408 u56 56),Z471,Z471⟩,⟨(R u91 Z1389 91),Z6336,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2439,(R Z7245 u94 94),Z2439,Z2439⟩,Z3276⟩,⟨⟨(R Z666 u69 69),(R Z4716 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1590 91),Z6660,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2651,Z7384,Z2651,Z2651⟩,Z3446⟩,⟨⟨Z783,(R Z5215 u86 86),Z783,Z783⟩,⟨(R u101 Z1894 101),(R Z6840 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2854,(R Z7719 u94 94),Z2854,Z2854⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4088,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1187 85),Z6088,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z2311 101),Z6999,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3132 121),Z7844,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z509 u66 66),Z4496,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u91 Z1422 91),(R Z6519 u94 94),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7269 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3301⟩,⟨⟨Z683,(R Z4777 u8 8),Z683,Z683⟩,⟨(R u88 Z1649 88),Z6715,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2689,(R (R Z7446 u44 44) u108 108),Z2689,Z2689⟩,Z3515⟩,⟨⟨Z812,(R Z5487 u86 86),Z812,Z812⟩,⟨(R u37 Z1961 37),(R Z6858 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2918 57),(R (R Z7752 u44 44) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3756⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4176 u56 56),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u88 Z1252 88),Z6224,(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R Z2355 u38 38),(R (R Z7021 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3180⟩,⟨⟨Z560,(R Z4560 u36 36),Z560,Z560⟩,⟨Z1503,Z6568,Z1503,Z1503⟩,⟨Z2568,(R Z7296 u94 94),Z2568,Z2568⟩,Z3319⟩,⟨⟨Z706,(R Z4869 u8 8),Z706,Z706⟩,⟨(R Z1760 u66 66),(R (R Z6757 u44 44) u108 108),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7468 u44 44) u108 108),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3577⟩,⟨⟨(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86),(R (R Z5785 u36 36) u56 56),(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86)⟩,⟨(R u57 Z2067 57),Z6875,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2942 121),(R Z7775 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R Z326 u5 5) 7),(R Z4276 u36 36),(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R Z1356 u94 94),Z6289,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2401,Z7182,Z2401,Z2401⟩,Z3233⟩,⟨⟨Z608,Z4640,Z608,Z608⟩,⟨Z1523,(R Z6625 u104 104),Z1523,Z1523⟩,⟨Z2597,Z7357,Z2597,Z2597⟩,Z3378⟩,⟨⟨(R u7 Z739 7),(R Z5019 u36 36),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1854,Z6778,Z1854,Z1854⟩,⟨(R Z2802 u86 86),Z7488,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3637⟩,⟨⟨(R Z985 u81 81),Z5969,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z2150,Z6915,Z2150,Z2150⟩,⟨(R u121 Z2976 121),(R (R (R Z7801 u44 44) u104 104) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4024 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),Z6020,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86)⟩,⟨(R Z2221 u108 108),(R Z6982 u94 94),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3089,(R (R Z7828 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z480,Z4428,Z480,Z480⟩,⟨(R u91 Z1393 91),(R Z6496 u94 94),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2449,Z7251,Z2449,Z2449⟩,(R Z3288 u56 56)⟩,⟨⟨Z671,Z4732,Z671,Z671⟩,⟨(R u91 Z1598 91),Z6672,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2674,Z7390,Z2674,Z2674⟩,Z3465⟩,⟨⟨Z790,Z5297,Z790,Z790⟩,⟨(R u101 Z1899 101),Z6844,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2858,(R Z7728 u94 94),Z2858,Z2858⟩,Z3718⟩⟩,⟨⟨⟨Z141,Z4116,Z141,Z141⟩,⟨(R u88 Z1234 88),(R Z6192 u94 94),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u101 Z2320 101),Z7005,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u27 Z518 27),Z4512,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1427 91),(R Z6527 u94 94),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2516 121),(R (R Z7274 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3305⟩,⟨⟨Z687,(R (R (R Z4809 u8 8) u56 56) u86 86),Z687,Z687⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6724 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2693,Z7450,Z2693,Z2693⟩,Z3540⟩,⟨⟨Z817,Z5599,Z817,Z817⟩,⟨(R u37 Z1972 37),(R Z6862 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2929 57),Z7757,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3780⟩⟩,⟨⟨⟨Z247,Z4204,Z247,Z247⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6252 u94 94),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2374,Z7025,Z2374,Z2374⟩,Z3192⟩,⟨⟨Z577,(R (R Z4576 u36 36) u56 56),Z577,Z577⟩,⟨Z1507,Z6590,Z1507,Z1507⟩,⟨(R u82 Z2577 82),Z7303,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3327⟩,⟨⟨Z715,(R (R Z4890 u8 8) u56 56),Z715,Z715⟩,⟨Z1765,Z6761,Z1765,Z1765⟩,⟨Z2760,(R (R Z7472 u44 44) u108 108),Z2760,Z2760⟩,Z3593⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86),(R Z5849 u56 56),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86)⟩,⟨(R u121 Z2096 121),Z6879,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2948 57),(R (R Z7781 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3835⟩⟩,⟨⟨⟨(R u88 Z396 88),Z4308,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u27 Z1369 27),(R Z6308 u94 94),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2415,Z7186,Z2415,Z2415⟩,Z3258⟩,⟨⟨(R Z615 u108 108),(R Z4660 u56 56),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1558 27),(R (R Z6630 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2616,Z7361,Z2616,Z2616⟩,Z3385⟩,⟨⟨Z754,Z5072,Z754,Z754⟩,⟨(R Z1867 u104 104),Z6788,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2806,(R Z7693 u94 94),Z2806,Z2806⟩,Z3644⟩,⟨⟨(R (R Z1011 u18 18) u24 24),(R Z5988 u94 94),(R (R Z1011 u18 18) u24 24),(R (R Z1011 u18 18) u24 24)⟩,⟨Z2162,(R (R Z6925 u44 44) u108 108),Z2162,Z2162⟩,⟨(R u121 Z2980 121),(R Z7806 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3976 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z1018 82),(R (R Z6001 u44 44) u108 108),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z2167 u108 108),Z6930,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7813 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4352 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1380 91),(R (R Z6321 u44 44) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2431,Z7196,Z2431,Z2431⟩,Z3264⟩,⟨⟨(R Z639 u5 5),(R Z4680 u56 56),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1570 27),(R (R Z6642 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2641,(R (R (R Z7370 u44 44) u104 104) u108 108),Z2641,Z2641⟩,Z3417⟩,⟨⟨(R Z774 u71 71),Z5165,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u37 Z1880 37),(R Z6830 u94 94),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2829 u56 56),(R (R (R (R Z7705 u44 44) u94 94) u104 104) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4044 u8 8),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1148,Z6044,Z1148,Z1148⟩,⟨(R u37 Z2284 37),(R Z6990 u94 94),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3103 u108 108),Z7836,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z491,Z4460,Z491,Z491⟩,⟨(R u27 Z1399 27),(R (R (R Z6506 u44 44) u94 94) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2465,Z7256,Z2465,Z2465⟩,Z3294⟩,⟨⟨Z676,(R Z4759 u8 8),Z676,Z676⟩,⟨(R Z1628 u24 24),Z6691,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2680,Z7396,Z2680,Z2680⟩,Z3477⟩,⟨⟨(R Z801 u8 8),(R Z5431 u86 86),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 Z1938 101),Z6850,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2896,(R Z7742 u104 104),Z2896,Z2896⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4140,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u88 Z1245 88),(R (R Z6207 u44 44) u108 108),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2341,(R Z7014 u104 104),Z2341,Z2341⟩,Z3158⟩,⟨⟨(R u91 Z546 91),Z4532,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1469 u21 21),Z6546,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2544,Z7281,Z2544,Z2544⟩,Z3310⟩,⟨⟨Z694,(R (R Z4849 u8 8) u36 36),Z694,Z694⟩,⟨Z1712,Z6729,Z1712,Z1712⟩,⟨(R u37 Z2703 37),Z7460,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3566⟩,⟨⟨Z822,Z5737,Z822,Z822⟩,⟨(R u101 Z1998 101),(R (R Z6867 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2934 121),Z7762,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3792⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),(R Z4240 u56 56),(R (R (R Z294 u66 66) u69 69) u86 86),(R (R (R Z294 u66 66) u69 69) u86 86)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6266 u44 44) u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2380,Z7031,Z2380,Z2380⟩,(R Z3206 u94 94)⟩,⟨⟨(R Z590 u44 44),Z4600,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1513,(R Z6612 u104 104),Z1513,Z1513⟩,⟨(R u82 Z2583 82),(R Z7347 u94 94),(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3352⟩,⟨⟨Z725,(R (R Z4900 u8 8) u56 56),Z725,Z725⟩,⟨Z1812,Z6770,Z1812,Z1812⟩,⟨(R (R Z2777 u38 38) u56 56),Z7477,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3615⟩,⟨⟨(R u27 Z947 27),Z5953,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z2134,(R Z6906 u94 94),Z2134,Z2134⟩,⟨(R u57 Z2953 57),Z7790,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3996 u8 8),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u88 (R u82 Z1028 82) 88),Z6005,(R u88 (R u82 Z1028 82) 88),(R u88 (R u82 Z1028 82) 88)⟩,⟨Z2181,(R (R Z6939 u44 44) u108 108),Z2181,Z2181⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7818 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z459,Z4380,Z459,Z459⟩,⟨(R u91 Z1385 91),Z6329,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2435,(R (R (R Z7241 u44 44) u94 94) u108 108),Z2435,Z2435⟩,Z3270⟩,⟨⟨Z650,Z4700,Z650,Z650⟩,⟨(R u91 Z1584 91),Z6654,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2646,(R (R Z7380 u44 44) u108 108),Z2646,Z2646⟩,Z3439⟩,⟨⟨Z778,(R Z5183 u56 56),Z778,Z778⟩,⟨(R u101 Z1890 101),(R Z6835 u94 94),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2841,(R (R (R Z7715 u44 44) u94 94) u108 108),Z2841,Z2841⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4076,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u88 (R u85 Z1175 85) 88),(R (R Z6076 u44 44) u108 108),(R u88 (R u85 Z1175 85) 88),(R u88 (R u85 Z1175 85) 88)⟩,⟨(R u101 Z2304 101),Z6996,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3116 57),Z7840,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z504,(R Z4476 u36 36),Z504,Z504⟩,⟨(R u27 Z1403 27),(R Z6512 u94 94),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R (R Z7265 u44 44) u104 104) u108 108),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3298⟩,⟨⟨Z680,(R (R Z4769 u8 8) u86 86),Z680,Z680⟩,⟨(R Z1632 u24 24),Z6699,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2686,(R Z7440 u94 94),Z2686,Z2686⟩,Z3509⟩,⟨⟨Z807,(R Z5452 u86 86),Z807,Z807⟩,⟨Z1958,Z6855,Z1958,Z1958⟩,⟨(R Z2906 u104 104),(R (R Z7748 u44 44) u108 108),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3749⟩⟩,⟨⟨⟨Z186,Z4156,Z186,Z186⟩,⟨(R u88 (R Z1249 u86 86) 88),Z6220,(R u88 (R Z1249 u86 86) 88),(R u88 (R Z1249 u86 86) 88)⟩,⟨(R Z2351 u38 38),(R (R Z7018 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3174⟩,⟨⟨(R u91 Z555 91),Z4548,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1496 u94 94),Z6554,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2558,Z7288,Z2558,Z2558⟩,Z3314⟩,⟨⟨Z701,(R (R Z4863 u8 8) u36 36),Z701,Z701⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6753 u94 94),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7464 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3572⟩,⟨⟨Z828,(R (R Z5775 u36 36) u56 56),Z828,Z828⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6871,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2939 121),Z7766,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3813⟩⟩,⟨⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R Z4256 u86 86),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R Z1331 u18 18),Z6277,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2389,Z7178,Z2389,Z2389⟩,(R Z3210 u94 94)⟩,⟨⟨Z602,Z4620,Z602,Z602⟩,⟨Z1518,(R Z6620 u104 104),Z1518,Z1518⟩,⟨(R u82 Z2587 82),(R Z7354 u104 104),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3373⟩,⟨⟨(R u7 Z732 7),Z4980,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨Z1817,Z6775,Z1817,Z1817⟩,⟨Z2796,Z7484,Z2796,Z2796⟩,Z3632⟩,⟨⟨(R u91 Z971 91),Z5962,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2140 u44 44),Z6912,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2973 121),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R Z4012 u8 8) u36 36),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u88 Z1033 88),Z6012,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z2217 u108 108),Z6943,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3075 u44 44),(R (R Z7824 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z472,Z4412,Z472,Z472⟩,⟨(R u91 Z1390 91),Z6340,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2443,(R Z7246 u94 94),Z2443,Z2443⟩,Z3277⟩,⟨⟨(R Z668 u69 69),(R Z4720 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1591 91),Z6661,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2656,Z7385,Z2656,Z2656⟩,Z3449⟩,⟨⟨Z784,(R Z5221 u86 86),Z784,Z784⟩,⟨(R u101 Z1895 101),(R (R Z6841 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2855,(R Z7720 u94 94),Z2855,Z2855⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4100,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1189 85),Z6092,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z2313 101),Z7000,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3136 121),Z7846,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z510 u66 66),(R Z4500 u56 56),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u91 Z1423 91),(R Z6520 u94 94),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u57 Z2490 57),(R Z7270 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3302⟩,⟨⟨Z684,(R (R Z4780 u8 8) u56 56),Z684,Z684⟩,⟨(R u88 Z1652 88),Z6716,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2690,Z7447,Z2690,Z2690⟩,Z3527⟩,⟨⟨Z813,(R Z5493 u86 86),Z813,Z813⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z6859 u104 104),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R u57 Z2923 57),(R (R Z7753 u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3763⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4180,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u88 (R Z1253 u86 86) 88),Z6229,(R u88 (R Z1253 u86 86) 88),(R u88 (R Z1253 u86 86) 88)⟩,⟨Z2367,Z7022,Z2367,Z2367⟩,Z3181⟩,⟨⟨Z565,(R Z4564 u36 36),Z565,Z565⟩,⟨Z1504,Z6577,Z1504,Z1504⟩,⟨(R u82 Z2571 82),Z7297,(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3321⟩,⟨⟨Z708,(R Z4874 u8 8),Z708,Z708⟩,⟨(R Z1761 u66 66),Z6758,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7469 u44 44) u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3578⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u86 86),(R Z5788 u36 36),(R (R u82 (R Z931 u81 81) 82) u86 86),(R (R u82 (R Z931 u81 81) 82) u86 86)⟩,⟨(R u57 Z2070 57),Z6876,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2943 121),(R (R Z7776 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3824⟩⟩,⟨⟨⟨Z390,Z4292,Z390,Z390⟩,⟨(R u27 Z1363 27),Z6291,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2403,Z7183,Z2403,Z2403⟩,Z3234⟩,⟨⟨Z612,Z4644,Z612,Z612⟩,⟨Z1524,(R Z6627 u104 104),Z1524,Z1524⟩,⟨Z2600,Z7358,Z2600,Z2600⟩,Z3380⟩,⟨⟨Z747,Z5065,Z747,Z747⟩,⟨Z1860,(R Z6782 u94 94),Z1860,Z1860⟩,⟨(R Z2803 u86 86),(R Z7688 u94 94),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3639⟩,⟨⟨Z989,(R Z5985 u94 94),Z989,Z989⟩,⟨Z2152,Z6917,Z2152,Z2152⟩,⟨(R u121 Z2977 121),(R (R (R Z7802 u44 44) u104 104) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4028 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),Z6021,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86)⟩,⟨Z2222,(R Z6983 u94 94),Z2222,Z2222⟩,⟨(R Z3099 u108 108),(R (R Z7830 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z484,(R Z4432 u36 36),Z484,Z484⟩,⟨(R u27 Z1395 27),(R Z6497 u94 94),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2450,Z7252,Z2450,Z2450⟩,(R Z3290 u56 56)⟩,⟨⟨Z672,(R Z4749 u8 8),Z672,Z672⟩,⟨Z1606,Z6677,Z1606,Z1606⟩,⟨Z2675,Z7392,Z2675,Z2675⟩,Z3469⟩,⟨⟨Z793,(R Z5309 u56 56),Z793,Z793⟩,⟨(R u101 Z1901 101),Z6845,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2887,(R (R Z7734 u44 44) u108 108),Z2887,Z2887⟩,Z3719⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4120,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1235 88),Z6196,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u101 Z2322 101),Z7006,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u27 Z522 27),(R Z4516 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1428 91),(R Z6528 u94 94),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2519 121),(R (R Z7275 u44 44) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3306⟩,⟨⟨Z688,(R (R Z4812 u8 8) u86 86),Z688,Z688⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6725,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2695,Z7451,Z2695,Z2695⟩,Z3542⟩,⟨⟨Z818,Z5606,Z818,Z818⟩,⟨(R u37 (R u7 Z1973 7) 37),(R (R Z6863 u44 44) u108 108),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R u121 Z2930 121),Z7758,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3783⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4212,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6254,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2376,Z7026,Z2376,Z2376⟩,Z3195⟩,⟨⟨Z579,(R Z4580 u36 36),Z579,Z579⟩,⟨Z1509,(R (R (R Z6601 u44 44) u104 104) u108 108),Z1509,Z1509⟩,⟨Z2578,Z7304,Z2578,Z2578⟩,Z3337⟩,⟨⟨(R Z718 u94 94),(R (R Z4894 u8 8) u56 56),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1786 u36 36),Z6762,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2762,(R (R Z7473 u44 44) u108 108),Z2762,Z2762⟩,Z3595⟩,⟨⟨Z936,(R Z5869 u56 56),Z936,Z936⟩,⟨(R u121 Z2102 121),Z6880,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2949 57),Z7782,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3841⟩⟩,⟨⟨⟨(R (R Z401 u71 71) u104 104),(R Z4320 u86 86),(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u27 Z1375 27),Z6309,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨Z2418,Z7187,Z2418,Z2418⟩,Z3259⟩,⟨⟨(R Z616 u108 108),Z4664,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1559 27),(R (R Z6632 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2618,(R (R Z7363 u44 44) u108 108),Z2618,Z2618⟩,Z3386⟩,⟨⟨Z766,(R Z5084 u56 56),Z766,Z766⟩,⟨(R Z1868 u108 108),Z6789,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2819,(R Z7695 u94 94),Z2819,Z2819⟩,Z3645⟩,⟨⟨(R (R Z1012 u18 18) u24 24),Z5990,(R (R Z1012 u18 18) u24 24),(R (R Z1012 u18 18) u24 24)⟩,⟨Z2163,Z6926,Z2163,Z2163⟩,⟨(R u121 Z2981 121),(R Z7807 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3980 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1021 88),(R (R Z6002 u44 44) u108 108),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2168,Z6931,Z2168,Z2168⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7814 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4356 u56 56) u86 86),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1381 91),(R (R Z6322 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2432,Z7198,Z2432,Z2432⟩,Z3265⟩,⟨⟨(R Z640 u5 5),Z4684,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1571 27),(R (R Z6644 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2642,(R Z7372 u104 104),Z2642,Z2642⟩,Z3432⟩,⟨⟨(R Z775 u71 71),Z5171,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u37 Z1885 37),(R (R (R Z6832 u44 44) u94 94) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2830 u56 56),(R (R (R Z7712 u44 44) u94 94) u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4048 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u7 Z1167 7),(R Z6057 u94 94),(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u37 Z2285 37),(R Z6993 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3105,Z7837,Z3105,Z3105⟩⟩,⟨⟨Z497,Z4464,Z497,Z497⟩,⟨(R u27 Z1400 27),(R (R (R Z6507 u44 44) u94 94) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2471,(R (R Z7258 u44 44) u108 108),Z2471,Z2471⟩,Z3295⟩,⟨⟨Z677,(R Z4761 u8 8),Z677,Z677⟩,⟨Z1629,Z6692,Z1629,Z1629⟩,⟨Z2681,(R Z7434 u94 94),Z2681,Z2681⟩,Z3479⟩,⟨⟨(R Z803 u8 8),(R Z5432 u86 86),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1939 101),Z6852,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u88 Z2898 88),(R Z7744 u104 104),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3742⟩⟩,⟨⟨⟨Z176,Z4144,Z176,Z176⟩,⟨(R u88 Z1246 88),Z6210,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2342,(R Z7015 u104 104),Z2342,Z2342⟩,Z3160⟩,⟨⟨(R u91 Z548 91),Z4536,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1470,Z6548,Z1470,Z1470⟩,⟨Z2547,Z7282,Z2547,Z2547⟩,Z3311⟩,⟨⟨Z695,(R (R Z4855 u8 8) u56 56),Z695,Z695⟩,⟨Z1732,Z6730,Z1732,Z1732⟩,⟨(R u101 Z2729 101),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3568⟩,⟨⟨Z823,(R Z5747 u56 56),Z823,Z823⟩,⟨(R (R Z2009 u71 71) u104 104),(R (R Z6868 u44 44) u108 108),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u121 Z2935 121),Z7763,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4244,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1307,(R (R Z6267 u44 44) u108 108),Z1307,Z1307⟩,⟨Z2381,Z7033,Z2381,Z2381⟩,(R Z3207 u94 94)⟩,⟨⟨Z592,(R Z4608 u56 56),Z592,Z592⟩,⟨Z1514,(R Z6613 u104 104),Z1514,Z1514⟩,⟨Z2584,(R Z7349 u94 94),Z2584,Z2584⟩,Z3353⟩,⟨⟨(R u7 Z726 7),(R Z4901 u8 8),(R u7 Z726 7),(R u7 Z726 7)⟩,⟨Z1813,(R (R Z6772 u44 44) u108 108),Z1813,Z1813⟩,⟨(R Z2778 u38 38),Z7478,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3616⟩,⟨⟨(R u27 Z954 27),Z5954,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2135,Z6907,Z2135,Z2135⟩,⟨(R u57 Z2954 57),Z7791,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4000 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1029 82),Z6006,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z2193 u44 44),Z6940,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7819 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z463,(R Z4384 u36 36),Z463,Z463⟩,⟨(R u91 Z1387 91),Z6332,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2437,(R Z7242 u94 94),Z2437,Z2437⟩,Z3271⟩,⟨⟨Z660,Z4704,Z660,Z660⟩,⟨(R u91 Z1585 91),Z6656,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2647,(R (R Z7381 u44 44) u108 108),Z2647,Z2647⟩,Z3441⟩,⟨⟨Z780,(R Z5187 u56 56),Z780,Z780⟩,⟨(R u101 Z1891 101),(R Z6836 u94 94),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2850,(R (R (R Z7716 u44 44) u94 94) u108 108),Z2850,Z2850⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4080,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u85 Z1176 85) 88),Z6080,(R u88 (R u85 Z1176 85) 88),(R u88 (R u85 Z1176 85) 88)⟩,⟨(R u101 Z2307 101),Z6997,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3117 57),Z7841,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z506 u66 66),Z4480,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u27 Z1404 27),(R Z6517 u94 94),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2485 u104 104),(R Z7267 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3299⟩,⟨⟨Z681,(R Z4771 u8 8),Z681,Z681⟩,⟨(R u88 Z1640 88),Z6712,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2687,(R Z7441 u94 94),Z2687,Z2687⟩,Z3510⟩,⟨⟨Z809,(R Z5462 u86 86),Z809,Z809⟩,⟨(R u37 Z1959 37),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2915 57),(R (R Z7749 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3750⟩⟩,⟨⟨⟨Z187,Z4164,Z187,Z187⟩,⟨(R u88 (R Z1250 u86 86) 88),Z6222,(R u88 (R Z1250 u86 86) 88),(R u88 (R Z1250 u86 86) 88)⟩,⟨(R Z2353 u38 38),(R (R Z7019 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3175⟩,⟨⟨(R u91 Z557 91),Z4552,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1501,Z6556,Z1501,Z1501⟩,⟨(R Z2563 u18 18),Z7290,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3315⟩,⟨⟨Z702,(R (R Z4866 u8 8) u36 36),Z702,Z702⟩,⟨(R Z1737 u38 38),Z6755,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2738 101),(R Z7465 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3574⟩,⟨⟨(R (R Z852 u18 18) u21 21),(R (R Z5779 u36 36) u56 56),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6872,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2940 121),(R (R (R Z7769 u44 44) u104 104) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3816⟩⟩,⟨⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z4268,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u82 Z1347 82),Z6280,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2392,(R Z7180 u104 104),Z2392,Z2392⟩,Z3211⟩,⟨⟨Z603,Z4624,Z603,Z603⟩,⟨Z1519,(R Z6622 u104 104),Z1519,Z1519⟩,⟨Z2588,(R (R Z7355 u44 44) u108 108),Z2588,Z2588⟩,Z3375⟩,⟨⟨(R u7 Z733 7),Z5003,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨Z1847,Z6776,Z1847,Z1847⟩,⟨Z2800,Z7485,Z2800,Z2800⟩,Z3633⟩,⟨⟨(R u91 Z979 91),Z5965,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z2143 u44 44),Z6913,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2974 121),(R (R (R Z7799 u44 44) u104 104) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4015 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1034 88),Z6016,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z2219 u108 108),Z6944,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z3076 u44 44),(R (R Z7825 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z475,Z4416,Z475,Z475⟩,⟨(R u91 Z1391 91),Z6341,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2444,Z7248,Z2444,Z2444⟩,Z3280⟩,⟨⟨(R Z669 u69 69),Z4724,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1592 91),Z6662,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2662,Z7386,Z2662,Z2662⟩,Z3456⟩,⟨⟨Z787,Z5261,Z787,Z787⟩,⟨(R u101 Z1896 101),Z6842,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2856,(R Z7721 u94 94),Z2856,Z2856⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4108 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1232 88),Z6100,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u101 Z2316 101),(R (R Z7002 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3137 121),Z7849,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z511 u66 66),Z4504,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u91 Z1424 91),(R Z6521 u94 94),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u57 Z2497 57),(R Z7271 u104 104),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3303⟩,⟨⟨Z685,(R Z4782 u8 8),Z685,Z685⟩,⟨(R Z1655 u94 94),(R Z6720 u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2691,Z7448,Z2691,Z2691⟩,Z3528⟩,⟨⟨Z815,Z5587,Z815,Z815⟩,⟨(R u37 Z1970 37),(R Z6860 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2926 57),Z7755,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3775⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4184,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1254,Z6231,Z1254,Z1254⟩,⟨Z2368,Z7023,Z2368,Z2368⟩,Z3186⟩,⟨⟨Z567,(R Z4568 u36 36),Z567,Z567⟩,⟨Z1505,Z6581,Z1505,Z1505⟩,⟨Z2573,(R (R Z7300 u44 44) u108 108),Z2573,Z2573⟩,Z3322⟩,⟨⟨Z710,(R (R Z4885 u8 8) u56 56),Z710,Z710⟩,⟨(R Z1762 u66 66),Z6759,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7470 u44 44) u108 108),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3579⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86),(R Z5847 u56 56),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86)⟩,⟨(R u57 Z2076 57),Z6877,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2945 121),(R (R Z7779 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3830⟩⟩,⟨⟨⟨(R u88 Z391 88),(R Z4300 u56 56),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u27 Z1364 27),(R Z6305 u94 94),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2406,Z7184,Z2406,Z2406⟩,Z3240⟩,⟨⟨(R Z613 u108 108),Z4652,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1526,(R Z6628 u104 104),Z1526,Z1526⟩,⟨Z2604,Z7359,Z2604,Z2604⟩,Z3382⟩,⟨⟨Z751,Z5066,Z751,Z751⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6786 u44 44) u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2804 u86 86),(R (R (R Z7690 u44 44) u94 94) u108 108),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3641⟩,⟨⟨Z999,(R Z5986 u94 94),Z999,Z999⟩,⟨Z2160,(R Z6921 u94 94),Z2160,Z2160⟩,⟨(R u121 Z2978 121),(R Z7803 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4032 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z6028,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z2276,(R (R (R Z6985 u44 44) u94 94) u108 108),Z2276,Z2276⟩,⟨Z3100,Z7833,Z3100,Z3100⟩⟩,⟨⟨Z485,Z4436,Z485,Z485⟩,⟨(R u27 Z1396 27),(R Z6500 u94 94),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2451,Z7253,Z2451,Z2451⟩,Z3291⟩,⟨⟨Z673,(R Z4751 u8 8),Z673,Z673⟩,⟨Z1618,Z6680,Z1618,Z1618⟩,⟨Z2677,Z7393,Z2677,Z2677⟩,Z3470⟩,⟨⟨Z796,(R Z5353 u36 36),Z796,Z796⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6846,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u88 Z2889 88),Z7737,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3721⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4124,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u88 Z1236 88),Z6198,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2329,Z7008,Z2329,Z2329⟩,(R u121 Z3144 121)⟩,⟨⟨(R u27 Z531 27),Z4520,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1429 91),Z6536,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2525 121),(R (R Z7276 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3307⟩,⟨⟨Z689,(R (R Z4828 u8 8) u36 36),Z689,Z689⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6726,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2698,Z7452,Z2698,Z2698⟩,Z3543⟩,⟨⟨Z819,Z5661,Z819,Z819⟩,⟨(R u37 (R u7 Z1974 7) 37),(R (R Z6864 u44 44) u108 108),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R u121 Z2931 121),Z7759,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3784⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4216 u36 36),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6257,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2377,Z7028,Z2377,Z2377⟩,Z3198⟩,⟨⟨Z582,(R Z4584 u36 36),Z582,Z582⟩,⟨Z1510,(R (R (R Z6602 u44 44) u104 104) u108 108),Z1510,Z1510⟩,⟨Z2579,(R Z7343 u94 94),Z2579,Z2579⟩,Z3339⟩,⟨⟨(R Z720 u94 94),(R Z4896 u8 8),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1787 u36 36),Z6763,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2771,Z7474,Z2771,Z2771⟩,Z3603⟩,⟨⟨(R u27 Z938 27),(R Z5870 u56 56),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z2112,Z6881,Z2112,Z2112⟩,⟨(R u57 Z2950 57),Z7784,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z4324 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1377 27),Z6311,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2427,(R Z7191 u94 94),Z2427,Z2427⟩,Z3260⟩,⟨⟨(R Z617 u108 108),Z4668,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1560 27),(R (R Z6633 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2621,Z7365,Z2621,Z2621⟩,Z3390⟩,⟨⟨(R Z771 u71 71),(R Z5100 u86 86),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6790,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2821,(R Z7696 u94 94),Z2821,Z2821⟩,Z3661⟩,⟨⟨(R Z1014 u24 24),Z5993,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z2164 u108 108),Z6927,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2982 121),(R Z7810 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25481 ok25481)
