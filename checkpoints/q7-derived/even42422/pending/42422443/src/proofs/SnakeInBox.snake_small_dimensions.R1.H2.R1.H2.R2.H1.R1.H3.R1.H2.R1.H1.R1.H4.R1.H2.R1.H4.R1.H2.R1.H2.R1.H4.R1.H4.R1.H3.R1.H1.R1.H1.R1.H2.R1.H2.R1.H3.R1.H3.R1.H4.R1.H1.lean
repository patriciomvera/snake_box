import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s38787 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 8707755000186771390490) (lf 57349)) (node (lf 15235063971) (lf 954855489308098600) (lf 15235063971) (lf 15235063971)) (node (lf 680003) (lf 6862963500321660567580) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 936847138716516372) (lf 15369543845) (lf 15369543845))) (node (node (lf 1122313) (lf 3277117) (lf 8191291226307494019142) (lf 1122313)) (node (lf 7181131811) (lf 954870335466537012) (lf 7181131811) (lf 7181131811)) (node (lf 1794253) (lf 9150422816960100646942) (lf 1794253) (lf 1794253)) (node (lf 68727060930667) (lf 1062958370958917683) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 83418980840616371454885892) (lf 3260781) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9002857885867424759956) (lf 1144024269602144328) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8043744303020015894674) (lf 1008908583192444980) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958547) (lf 78074720927756) (lf 958547) (lf 958547))) (node (node (lf 1946378253) (lf 711654512359882780) (lf 1946378253) (lf 1946378253)) (node (lf 35738221977645) (lf 1135043458626453624) (lf 35738221977645) (lf 35738221977645)) (node (lf 1126021967331868826) (lf 9372063014101892137072) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17114816699) (lf 8191237152325639897102) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1138823) (lf 3277077) (lf 8707709969688055742500) (lf 1138823)) (node (lf 99517145063587) (lf 783720902490964012) (lf 99517145063587) (lf 99517145063587)) (node (lf 8412670170696942895236) (lf 1008905283046899740) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 891811143516471332) (lf 16040911015) (lf 16040911015))) (node (node (lf 147337511018500) (lf 3342663) (lf 147337511018500) (lf 147337511018500)) (node (lf 103915460010125) (lf 900827140340645946) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480325) (lf 9150368779262130241576) (lf 15906480325) (lf 15906480325)) (node (lf 139104127590605) (lf 7305541231908302716936) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14429642899) (lf 3408249) (lf 14429642899) (lf 14429642899)) (node (lf 1564823) (lf 123159664746582) (lf 1564823) (lf 1564823)) (node (lf 12618104422856248672278) (lf 8486403096093294919738) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007157) (lf 7674539165976971395084) (lf 2007157) (lf 2007157))) (node (node (lf 103914386137229) (lf 963856091493089308) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916399665309) (lf 9297861658262689251352) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202833862875) (lf 891787497708085256) (lf 140202833862875) (lf 140202833862875)) (node (lf 139105000128700) (lf 8781343814799604269076) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 114362363281476) (lf 1409392645)) (node (lf 6912598055) (lf 1080971124496269356) (lf 6912598055) (lf 6912598055)) (node (lf 44535120453701) (lf 8855337961075482624028) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175112393) (lf 13959299123) (lf 16175112393) (lf 16175112393))) (node (node (lf 11745353871) (lf 3490133) (lf 11745353871) (lf 11745353871)) (node (lf 131404458745999) (lf 954870336271843392) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966989007) (lf 8412499018511429255212) (lf 14966989007) (lf 14966989007)) (node (lf 69826438291503) (lf 7231817306008113594376) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893321) (lf 131950724382787) (lf 10268893321) (lf 10268893321)) (node (lf 12416622761) (lf 136354475368568) (lf 12416622761) (lf 12416622761)) (node (lf 16711950551) (lf 9371900858127027437632) (lf 16711950551) (lf 16711950551)) (node (lf 16980549845) (lf 7305793435686459179020) (lf 16980549845) (lf 16980549845))) (node (node (lf 14966579351) (lf 878296495940796446) (lf 14966579351) (lf 14966579351)) (node (lf 9298023808194401697948) (lf 8486313005409049673752) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1843409) (lf 9396215820) (lf 1843409) (lf 1843409)) (node (lf 9408965512754617893054) (lf 7305757411287486660628) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1105927) (lf 3375413) (lf 14899216478) (lf 1105927)) (node (lf 1333096278779019272) (lf 123156980391982) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 14027399365) (lf 9298239962830412316700) (lf 14027399365) (lf 14027399365)) (node (lf 7449976939) (lf 1048627) (lf 7449976939) (lf 7449976939))) (node (node (lf 82814444134824463330082835) (lf 3318163) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1482805) (lf 1144021520621748288) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 8855337969871575646252) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762366017710) (lf 9127854088) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 50031738707987) (lf 954870333587488792) (lf 50031738707987) (lf 50031738707987)) (node (lf 855787295844221082) (lf 1144039659006836836) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1117015867253227672) (lf 9150666034429723279432) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1693419988264583224) (lf 7305604285601620901902) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1286297) (lf 1035935127282958366) (lf 1286297) (lf 1286297)) (node (lf 12819325103) (lf 9372026936926361485336) (lf 12819325103) (lf 12819325103)) (node (lf 13134604257418382426180) (lf 891811142040076302) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3227907) (lf 108861986488346) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155655) (lf 3293453) (lf 8707800036183045177370) (lf 155655)) (node (lf 55528357404707) (lf 123158389915688) (lf 55528357404707) (lf 55528357404707)) (node (lf 1859779) (lf 9297933718055750565916) (lf 1859779) (lf 1859779)) (node (lf 134705543946405) (lf 10335739930) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 9740205152083657170950) (lf 3408193) (lf 8707863110767084290118) (lf 9740205152083657170950)) (node (lf 1342130966965354530) (lf 1026927929504596020) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1794255) (lf 9298122870339612098590) (lf 1794255) (lf 1794255)) (node (lf 62129722662957) (lf 1071971072536854608) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 117110136348821) (lf 3211631) (lf 117110136348821) (lf 117110136348821)) (node (lf 466967) (lf 123159530987604) (lf 466967) (lf 466967)) (node (lf 5704818709) (lf 9297996781644673400884) (lf 5704818709) (lf 5704818709)) (node (lf 111830139851395718072385586) (lf 5682263784414951669772) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4093878293) (lf 878294296783290396) (lf 4093878293) (lf 4093878293)) (node (lf 68723839311917) (lf 1144052856904466556) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389304349) (lf 2023475) (lf 8389304349) (lf 8389304349)) (node (lf 2072701) (lf 8781541969884674048014) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1204363) (lf 3473689) (lf 8707745998485074772004) (lf 1204363)) (node (lf 125906229469349) (lf 878304193461829676) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687883271) (lf 9297969746852769595420) (lf 56630687883271) (lf 56630687883271)) (node (lf 9076870067985174806694) (lf 12616958003) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11610988677) (lf 3244363) (lf 11610988677) (lf 11610988677)) (node (lf 103365704188044) (lf 123158390063162) (lf 103365704188044) (lf 103365704188044)) (node (lf 1695823) (lf 8412553059507934543912) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167084) (lf 5682236760618164142088) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1253401) (lf 3506553) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 1080981571400237142) (lf 1515577) (lf 1515577)) (node (lf 14430134471) (lf 1080987068354396218) (lf 14430134471) (lf 14430134471)) (node (lf 8121131061) (lf 6936714439023520940044) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636696870927) (lf 1035935127148740636) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115557138605) (lf 6641584554839210524696) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699612319) (lf 999873890375589896) (lf 140202699612319) (lf 140202699612319)) (node (lf 2089087) (lf 7231862348601457147924) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3227941) (lf 13154385988) (lf 4630683653)) (node (lf 11745419427) (lf 1144008872681259052) (lf 11745419427) (lf 11745419427)) (node (lf 1477224663142154248) (lf 9298113862040845713436) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 15369576617) (lf 14898937907) (lf 15369576617) (lf 15369576617))) (node (node (lf 14026924173) (lf 3473751) (lf 14026924173) (lf 14026924173)) (node (lf 130854635823246) (lf 123158390112320) (lf 130854635823246) (lf 130854635823246)) (node (lf 13893165199) (lf 7379508371979579588652) (lf 13893165199) (lf 13893165199)) (node (lf 110621361578709332299202606) (lf 90169080578056) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1253525) (lf 878294296514854936) (lf 1253525) (lf 1253525)) (node (lf 12953526425) (lf 138553499082876) (lf 12953526425) (lf 12953526425)) (node (lf 16711868569) (lf 1144037463540351040) (lf 16711868569) (lf 16711868569)) (node (lf 16443416757) (lf 8707754992490189996044) (lf 16443416757) (lf 16443416757))) (node (node (lf 87421577519247) (lf 878300893987373086) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592315) (lf 1008908581313396760) (lf 4362592315) (lf 4362592315)) (node (lf 15772459235) (lf 936847138179645452) (lf 15772459235) (lf 15772459235)) (node (lf 70927023808625) (lf 891794098670321684) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 2617368583) (lf 3506485) (lf 7305793462074738245692) (lf 2617368583)) (node (lf 101716168319113) (lf 1035923581135798318) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490495625) (lf 8486258965512056012830) (lf 13490495625) (lf 13490495625)) (node (lf 7449960547) (lf 882808893070671932) (lf 7449960547) (lf 7449960547))) (node (node (lf 10403111059) (lf 3391845) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 123158724673603) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948553) (lf 1135030262943416364) (lf 16174948553) (lf 16174948553)) (node (lf 9372022478413690945710) (lf 7674728314962298044424) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10404369013426501148690) (lf 1026904287253135384) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1126004372998078618) (lf 1117019164512288870) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1794139) (lf 9372026969911710318676) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 7231862345302922264590) (lf 2056315) (lf 2056315))) (node (node (lf 1843357) (lf 1135014319085289502) (lf 1843357) (lf 1843357)) (node (lf 17114325167) (lf 6862900449926877265948) (lf 17114325167) (lf 17114325167)) (node (lf 13134604257418382180388) (lf 738671706172063764) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3318163) (lf 130852219371546) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3244303) (lf 107763145932836) (lf 548883)) (node (lf 55528894341157) (lf 1035935127954047016) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953868501719538221060) (lf 7895990175650529263644) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029808136231) (lf 891797393312735258) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 13490004101) (lf 3195205) (lf 8781650092559614853200) (lf 13490004101)) (node (lf 7315234853) (lf 1116991672963498036) (lf 7315234853) (lf 7315234853)) (node (lf 1925315) (lf 1135030262003892254) (lf 1925315) (lf 1925315)) (node (lf 13429788193594314407980) (lf 1071986465699643500) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7822230218758660702340) (lf 3342703) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564857) (lf 1035944475614822484) (lf 1564857) (lf 1564857)) (node (lf 117112149942421) (lf 9298122882434240004148) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007219) (lf 7231790286609372577804) (lf 2007219) (lf 2007219))) (node (node (lf 10537361549) (lf 878297595318222876) (lf 10537361549) (lf 10537361549)) (node (lf 68723570810909) (lf 6420169582758764707864) (lf 68723570810909) (lf 68723570810909)) (node (lf 1567320846086340636) (lf 806225706286743560) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 8658067565) (lf 6051225691885624573972) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 1597587) (lf 3195163) (lf 107764756545596) (lf 1597587)) (node (lf 8412490009117514285188) (lf 900827139401121836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 8412553052910864777244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504023721) (lf 13153894451) (lf 15504023721) (lf 15504023721))) (node (node (lf 1171471) (lf 3178833) (lf 1171471) (lf 1171471)) (node (lf 1062952877763625100) (lf 1080971125435793466) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465167) (lf 1035951070872649768) (lf 5436465167) (lf 5436465167)) (node (lf 9298240007367613317292) (lf 7231763262812585050120) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1261021641035644936) (lf 3416479) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8120639541) (lf 1144031962425442390) (lf 8120639541) (lf 8120639541)) (node (lf 14430036119) (lf 9298185936127558189114) (lf 14430036119) (lf 14430036119)) (node (lf 7852564565) (lf 107761535320076) (lf 7852564565) (lf 7852564565))) (node (node (lf 10551816850382935736334) (lf 1116999920441557020) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 139101174472877) (lf 9150341748868272947224) (lf 139101174472877) (lf 139101174472877)) (node (lf 8265145767599913156766) (lf 806222408020246540) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 140204578824415) (lf 103364025614356) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 11074084997) (lf 3457321) (lf 130855172161606) (lf 11074084997)) (node (lf 15503515783) (lf 878304193596047406) (lf 15503515783) (lf 15503515783)) (node (lf 13490512069) (lf 1117015863360159772) (lf 13490512069) (lf 13490512069)) (node (lf 16711753897) (lf 15838576691) (lf 16711753897) (lf 16711753897))) (node (node (lf 1155209) (lf 3195229) (lf 1155209) (lf 1155209)) (node (lf 434227) (lf 1035935129564659776) (lf 434227) (lf 434227)) (node (lf 8781650092566125265038) (lf 7084387488397454164012) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192058031) (lf 8707601867903835865096) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1253513) (lf 878300893584719896) (lf 1253513) (lf 1253513)) (node (lf 9150449853405299277976) (lf 1035953267949748324) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711852233) (lf 9298276011418640646208) (lf 16711852233) (lf 16711852233)) (node (lf 974951) (lf 5682263785514463297550) (lf 974951) (lf 974951))) (node (node (lf 122608365592719) (lf 900806796221415454) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341807) (lf 9298122867041077215256) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 1112518859728715788) (lf 1876069) (lf 1876069)) (node (lf 70926889590849) (lf 936830094944108564) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 8781541999571487998020) (lf 11208302727)) (node (lf 828755251310133384) (lf 1116999921649516590) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 745551) (lf 6862999530218191224862) (lf 745551) (lf 745551)) (node (lf 16040960235) (lf 891820490371940420) (lf 16040960235) (lf 16040960235))) (node (node (lf 46730922074131) (lf 3408231) (lf 46730922074131) (lf 46730922074131)) (node (lf 103916265447573) (lf 1035937874786959432) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 1035951071275302958) (lf 5839167571) (lf 5839167571)) (node (lf 70926084202577) (lf 8781541966586139164680) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 8043618172539944263818) (lf 1080947482781679640) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738222026781) (lf 1117024658312331376) (lf 35738222026781) (lf 35738222026781)) (node (lf 745499) (lf 1117024664016584816) (lf 745499) (lf 745499)) (node (lf 8523833403) (lf 114358739402766) (lf 8523833403) (lf 8523833403))) (node (node (lf 15101075609) (lf 878296496611885096) (lf 15101075609) (lf 15101075609)) (node (lf 1441187619047702584) (lf 9150296715071022415900) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 130307497681093) (lf 12013699092) (lf 130307497681093) (lf 130307497681093)) (node (lf 3482023) (lf 8707709964190497603610) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3358995) (lf 129753378816036) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 1116999921246863400) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377182341) (lf 6862999529118679597084) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012120989734) (lf 11006271524) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1171595) (lf 3342661) (lf 1171595) (lf 1171595)) (node (lf 33538124849165) (lf 1144021519816441908) (lf 33538124849165) (lf 33538124849165)) (node (lf 8634058124478226382986) (lf 9372026940224896368670) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 139104396091621) (lf 6051162634893771505672) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1677910035) (lf 3473779) (lf 1677910035) (lf 1677910035)) (node (lf 1564851) (lf 1117009268907638868) (lf 1564851) (lf 1564851)) (node (lf 134704470204565) (lf 9150620987438333214772) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056371) (lf 84671790792716) (lf 2056371) (lf 2056371))) (node (node (lf 103914386186381) (lf 864776899690758172) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187765) (lf 1008892088638734360) (lf 106115557187765) (lf 106115557187765)) (node (lf 12913288357382577635406) (lf 12013600776) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 139105067180221) (lf 7305604288900155785236) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 872488965) (lf 3326235) (lf 129754989428796) (lf 872488965)) (node (lf 1368103) (lf 1026915282369413164) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 7379562406379015110684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711999689) (lf 13288128563) (lf 16711999689) (lf 16711999689))) (node (node (lf 1216014783430647814) (lf 3293521) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 7449468943) (lf 1144021520219095098) (lf 7449468943) (lf 7449468943)) (node (lf 7449862223) (lf 8486529186987256873000) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574823) (lf 7305577260705321746440) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1261038683667202056) (lf 83572212391960) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 3825541145) (lf 126458870718566) (lf 3825541145) (lf 3825541145)) (node (lf 14430150857) (lf 1008916280579260480) (lf 14430150857) (lf 14430150857)) (node (lf 16712114405) (lf 129751768203276) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671579279) (lf 1144021518205829148) (lf 10671579279) (lf 10671579279)) (node (lf 139100905971869) (lf 6862999526919656341528) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371950412022486253726) (lf 806229005090111500) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 1148555360443678942) (lf 122055723565076) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221601413) (lf 3195179) (lf 130855843250256) (lf 13221601413)) (node (lf 31338833158153) (lf 900827139535339566) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614601) (lf 9150611967044938924060) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117019166727536808) (lf 15972810803) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 114358739894408) (lf 3342685) (lf 114358739894408) (lf 114358739894408)) (node (lf 1482931) (lf 1116999922857476160) (lf 1482931) (lf 1482931)) (node (lf 1513271052884099144) (lf 7379562415175108132908) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 140203773452495) (lf 114358336749576) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 32437673631771) (lf 878307490654584856) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124558541550665754) (lf 1117018061242564708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711950489) (lf 1080987069293920328) (lf 16711950489) (lf 16711950489)) (node (lf 2023655) (lf 8707529813608332689422) (lf 2023655) (lf 2023655))) (node (node (lf 1302681) (lf 123155906650142) (lf 1302681) (lf 1302681)) (node (lf 12953575611) (lf 1135030261601239064) (lf 12953575611) (lf 12953575611)) (node (lf 64328745918533) (lf 9529876494) (lf 64328745918533) (lf 64328745918533)) (node (lf 14167680482238421401664) (lf 7231862351899992031258) (lf 14167680482238421401664) (lf 14167680482238421401664)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 936856483223175236) (lf 13355835527)) (node (lf 7181017123) (lf 878304193998700596) (lf 7181017123) (lf 7181017123)) (node (lf 876635) (lf 9297969747952281223198) (lf 876635) (lf 876635)) (node (lf 16846282987) (lf 107764153057348) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801155093) (lf 3539303) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460773) (lf 1117002668079775816) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150867) (lf 9150620984139798331438) (lf 14430150867) (lf 14430150867)) (node (lf 16175194321) (lf 8781587002582412951560) (lf 16175194321) (lf 16175194321))) (node (node (lf 15944730714125) (lf 1134990678310223896) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860085) (lf 1144046256076603504) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846151899) (lf 1144050659827368056) (lf 16846151899) (lf 16846151899)) (node (lf 16980599003) (lf 9530507278) (lf 16980599003) (lf 16980599003))) (node (node (lf 303139) (lf 878300894658461736) (lf 303139) (lf 303139)) (node (lf 106115624304824) (lf 8412471988117571960860) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676933) (lf 882803943187972116) (lf 15906676933) (lf 15906676933)) (node (lf 3178761) (lf 8781532969282489057306) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3195149) (lf 8781541976481743814682) (lf 155653)) (node (lf 1017911383462019235) (lf 954870334661230632) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1614019) (lf 1008900885000323100) (lf 1614019) (lf 1614019)) (node (lf 134706081079493) (lf 1112503467102568468) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 40134926082057) (lf 3309885) (lf 8707800060372300988486) (lf 40134926082057)) (node (lf 1342104577880981538) (lf 123157383045172) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925325) (lf 9297996769550045495326) (lf 1925325) (lf 1925325)) (node (lf 68726792478821) (lf 1071965574978715718) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 99516339626131) (lf 3309933) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 963886877818667092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 8412553066105004310580) (lf 1744981) (lf 1744981)) (node (lf 958515) (lf 7231763265011608305676) (lf 958515) (lf 958515))) (node (node (lf 4093878299) (lf 711654507528044572) (lf 4093878299) (lf 4093878299)) (node (lf 35738221977629) (lf 1144050654123114616) (lf 35738221977629) (lf 35738221977629)) (node (lf 8389353557) (lf 9372081028500401651824) (lf 8389353557) (lf 8389353557)) (node (lf 16846250171) (lf 882783600880680974) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1204359) (lf 3375385) (lf 7305793448880598712356) (lf 1204359)) (node (lf 99517413499043) (lf 878297596391964716) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 8412526031313100505116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 936838887815667748) (lf 15503777959) (lf 15503777959))) (node (node (lf 147337511141389) (lf 3490121) (lf 147337511141389) (lf 147337511141389)) (node (lf 130304812884133) (lf 954870335869190202) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758931085) (lf 6862999535715749363752) (lf 13758931085) (lf 13758931085)) (node (lf 139104127590573) (lf 7674476113383164837896) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429708439) (lf 3424633) (lf 14429708439) (lf 14429708439)) (node (lf 2023615) (lf 123159665205334) (lf 2023615) (lf 2023615)) (node (lf 12618104419007622332438) (lf 9150485882748046737466) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389599349) (lf 8707556834106585333772) (lf 8389599349) (lf 8389599349))) (node (node (lf 846763051944411276) (lf 123155772432412) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 139100906021045) (lf 6198817661073102192664) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862871) (lf 891811141637423112) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105000063164) (lf 693635715065659412) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 122058944790596) (lf 2483134469)) (node (lf 6912532487) (lf 1116987274916986924) (lf 6912532487) (lf 6912532487)) (node (lf 40136939708425) (lf 9150485866255372320796) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175112361) (lf 13960110160) (lf 16175112361) (lf 16175112361))) (node (node (lf 7600842271574514024582) (lf 3359063) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 104465350049934) (lf 963875882702389312) (lf 104465350049934) (lf 104465350049934)) (node (lf 16040730831) (lf 9297942734051098345516) (lf 16040730831) (lf 16040730831)) (node (lf 110621361578709332567834702) (lf 7305604282303086018568) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1253527) (lf 702645114081869848) (lf 1253527) (lf 1253527)) (node (lf 12416622745) (lf 136354475827320) (lf 12416622745) (lf 12416622745)) (node (lf 15101255833) (lf 1080987068757049408) (lf 15101255833) (lf 15101255833)) (node (lf 16980549813) (lf 8191237151226128269324) (lf 16980549813) (lf 16980549813))) (node (node (lf 12819095695) (lf 783713205909569566) (lf 12819095695) (lf 12819095695)) (node (lf 9298023808194401632412) (lf 9150395792063801491480) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6913040483) (lf 16577036300) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841401) (lf 7305793440084505690132) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1006706695) (lf 3391797) (lf 130857722298476) (lf 1006706695)) (node (lf 92919941079177) (lf 123158389964846) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027399365) (lf 9298275991627431346204) (lf 14027399365) (lf 14027399365)) (node (lf 7315742819) (lf 1466496) (lf 7315742819) (lf 7315742819))) (node (node (lf 10134659219) (lf 3342687) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 954873085252239432) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101206733) (lf 9298059827641410191404) (lf 15101206733) (lf 15101206733)) (node (lf 8855513644349823500462) (lf 7231970428395444469768) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10404368998033204142098) (lf 123155503996952) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004373065261234) (lf 1144039662764933220) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1117010369560772760) (lf 9372026963314640552008) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2040053) (lf 8707556835206096961550) (lf 2040053) (lf 2040053))) (node (node (lf 12953297049) (lf 1080950781316562974) (lf 12953297049) (lf 12953297049)) (node (lf 12819325087) (lf 6198817663272125448220) (lf 12819325087) (lf 12819325087)) (node (lf 13134604257418382426148) (lf 1062947927880466446) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3252619) (lf 114359544709146) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286727) (lf 3326221) (lf 8781587012478017601562) (lf 286727)) (node (lf 29140078370853) (lf 1026913083346157608) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 9371720694350722990108) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 16577151002) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9740205152083657170948) (lf 3440961) (lf 8781650087062056714310) (lf 9740205152083657170948)) (node (lf 1417261) (lf 1035935128759353396) (lf 1417261) (lf 1417261)) (node (lf 1925327) (lf 1026943870946803742) (lf 1925327) (lf 1925327)) (node (lf 68727060930605) (lf 1071971068510322768) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6641530511650192507012) (lf 3260783) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 319511) (lf 1026937272601968724) (lf 319511) (lf 319511)) (node (lf 12544308434414017740820) (lf 9298023803242437673012) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023669) (lf 6051198665889813790732) (lf 2023669) (lf 2023669))) (node (node (lf 4093878285) (lf 878296495806578716) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311901) (lf 5829873772398985314328) (lf 68723839311901) (lf 68723839311901)) (node (lf 191323345469524) (lf 1466487) (lf 191323345469524) (lf 191323345469524)) (node (lf 8658067579) (lf 891790800135438350) (lf 8658067579) (lf 8658067579)))) (node (node (node (lf 1335435) (lf 3490073) (lf 8191291207615796346916) (lf 1335435)) (node (lf 125906229502117) (lf 864785695783780396) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848834) (lf 7084387479601361141788) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16175128805) (lf 12617932860) (lf 16175128805) (lf 16175128805))) (node (node (lf 11611119757) (lf 3260747) (lf 11611119757) (lf 11611119757)) (node (lf 129754989961380) (lf 1026927929907249210) (lf 129754989961380) (lf 129754989961380)) (node (lf 5436465223) (lf 8486340035802906968104) (lf 5436465223) (lf 5436465223)) (node (lf 8855504637150434525356) (lf 6051171642093026263048) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13745439023113) (lf 3539321) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543157) (lf 1117010364661170262) (lf 4362543157) (lf 4362543157)) (node (lf 14430134423) (lf 1117015865373425722) (lf 14430134423) (lf 14430134423)) (node (lf 8389566565) (lf 7231862344203410636812) (lf 8389566565) (lf 8389566565))) (node (node (lf 52228882915343) (lf 1080949681804935196) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138589) (lf 6862945483724127797272) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202699579599) (lf 999897532694511624) (lf 140202699579599) (lf 140202699579599)) (node (lf 70927023824959) (lf 7305649324896429572116) (lf 70927023824959) (lf 70927023824959)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 114362497499206) (lf 4630814725)) (node (lf 15503515811) (lf 1144021519279570988) (lf 15503515811) (lf 15503515811)) (node (lf 1477224663142137864) (lf 8486466129995403804700) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16712081609) (lf 14899634270) (lf 16712081609) (lf 16712081609))) (node (node (lf 1171593) (lf 3490135) (lf 1171593) (lf 1171593)) (node (lf 1071961176664227982) (lf 1026926277485690944) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040845519) (lf 8412526040109193527340) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090855) (lf 7231862342004387381256) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 101715094446217) (lf 774702708119928856) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711688377) (lf 139653010251902) (lf 16711688377) (lf 16711688377)) (node (lf 15101239497) (lf 9150666030031676768320) (lf 15101239497) (lf 15101239497)) (node (lf 9298276040562678857908) (lf 891789700623810572) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 105014032031887) (lf 837756401438113822) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592303) (lf 8412553050711841521688) (lf 4362592303) (lf 4362592303)) (node (lf 15369789603) (lf 999897532962947084) (lf 15369789603) (lf 15369789603)) (node (lf 70927023808577) (lf 8191291198819703324692) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4764852231) (lf 3522869) (lf 882808889648119868) (lf 4764852231)) (node (lf 12416524453) (lf 1080959577409585198) (lf 12416524453) (lf 12416524453)) (node (lf 13490495625) (lf 9150341752166807830558) (lf 13490495625) (lf 13490495625)) (node (lf 8255299691) (lf 891816085010481203) (lf 8255299691) (lf 8255299691))) (node (node (lf 14161207443) (lf 3457381) (lf 14161207443) (lf 14161207443)) (node (lf 93091568007182266614972436) (lf 123158725681224) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16175079633) (lf 8486313017503677579310) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 8707745983091911983112) (lf 1974385) (lf 1974385))) (node (node (lf 102815008792731) (lf 1026927927625547800) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548349) (lf 1135033563021803622) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 9372081013107238862932) (lf 778331) (lf 778331)) (node (lf 8523849851) (lf 103363622961166) (lf 8523849851) (lf 8523849851))) (node (node (lf 15101075613) (lf 1144001176099864606) (lf 15101075613) (lf 15101075613)) (node (lf 17114325151) (lf 7895918118056491204636) (lf 17114325151) (lf 17114325151)) (node (lf 15906676963) (lf 806234503185203220) (lf 15906676963) (lf 15906676963)) (node (lf 3326211) (lf 10335813658) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548899) (lf 3260687) (lf 108862657576996) (lf 548899)) (node (lf 88253503491431971867082756) (lf 1080956278874701864) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940559313576148996) (lf 1008901984511967260) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13208400242012121219142) (lf 936833390257528858) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 13490266249) (lf 3227973) (lf 8781713142954398154832) (lf 13490266249)) (node (lf 4094009357) (lf 1116999922052169780) (lf 4094009357) (lf 4094009357)) (node (lf 1925339) (lf 8486529181489698734110) (lf 1925339) (lf 1925339)) (node (lf 13429788191944845590572) (lf 5239505895649074839560) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7822230220957683957892) (lf 3482023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515687) (lf 1080980468130512980) (lf 1515687) (lf 1515687)) (node (lf 16443416773) (lf 1080987067951743028) (lf 16443416773) (lf 16443416773)) (node (lf 2056439) (lf 7305577262904345001996) (lf 2056439) (lf 2056439))) (node (node (lf 12684861595) (lf 878300893853155356) (lf 12684861595) (lf 12684861595)) (node (lf 68723570745373) (lf 6641530511643681980440) (lf 68723570745373) (lf 68723570745373)) (node (lf 191323345420316) (lf 693629112828510216) (lf 191323345420316) (lf 191323345420316)) (node (lf 70926889492541) (lf 84672327663636) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1597603) (lf 3244315) (lf 108864268189756) (lf 1597603)) (node (lf 8412526037914533249156) (lf 954870334929666092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768159698950) (lf 8486340029205837201436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712081639) (lf 13154803780) (lf 16712081639) (lf 16712081639))) (node (node (lf 43433863667727) (lf 3211601) (lf 43433863667727) (lf 43433863667727)) (node (lf 1433647) (lf 1116994971498381370) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 1117015864165466152) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 5682263782215928414216) (lf 1957999) (lf 1957999))) (node (node (lf 1261038683667218452) (lf 3383707) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362543145) (lf 1144031966183538774) (lf 4362543145) (lf 4362543145)) (node (lf 122609976631447) (lf 9150620990736868098106) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564533) (lf 108861046964236) (lf 7852564533) (lf 7852564533))) (node (node (lf 10551960982613777399830) (lf 1135014318951071772) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139101174472861) (lf 1008900884731887640) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161194654) (lf 1112467182681440268) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 140204578824383) (lf 107762072190996) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13221568645) (lf 3506473) (lf 13288603718) (lf 13221568645)) (node (lf 8486285992611741450374) (lf 864786795295408174) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 110514274869385) (lf 1135030261869674524) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117024664420122824) (lf 15839158380) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 14026907785) (lf 3244381) (lf 14026907785) (lf 14026907785)) (node (lf 483379) (lf 1080969473014235200) (lf 483379) (lf 483379)) (node (lf 1712209) (lf 7379535393577343860780) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 103363220307976) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1515673) (lf 837753102903230488) (lf 1515673) (lf 1515673)) (node (lf 1531963) (lf 1035953271707844708) (lf 1531963) (lf 1531963)) (node (lf 16711852185) (lf 9372062987713613070400) (lf 16711852185) (lf 16711852185)) (node (lf 974935) (lf 6051198666989325418510) (lf 974935) (lf 974935))) (node (node (lf 8191210140077751713934) (lf 954849991749959710) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341791) (lf 1026943870544150552) (lf 4228341791) (lf 4228341791)) (node (lf 59930162520133) (lf 1071955127001006092) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926889525313) (lf 8781650059574266019860) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13355786375) (lf 3473719) (lf 891820486949388356) (lf 13355786375)) (node (lf 3959808045) (lf 1135014320159031342) (lf 3959808045) (lf 3959808045)) (node (lf 876623) (lf 1008905283181117470) (lf 876623) (lf 876623)) (node (lf 15906726115) (lf 1112497972765573188) (lf 15906726115) (lf 15906726115))) (node (node (lf 29139004497941) (lf 3424615) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 1035937878545055816) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107603027) (lf 1080987067549089838) (lf 6107603027) (lf 6107603027)) (node (lf 70926084186193) (lf 891787501600555016) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 8043618171440365453450) (lf 1080971123154092056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 1117024662070427760) (lf 68723839311931) (lf 68723839311931)) (node (lf 8255168603) (lf 1135039062526099568) (lf 8255168603) (lf 8255168603)) (node (lf 8255266875) (lf 122055320911886) (lf 8255266875) (lf 8255266875))) (node (node (lf 1843393) (lf 783718703467708456) (lf 1843393) (lf 1843393)) (node (lf 1441222253865320504) (lf 6420223628153316507676) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 130307497681061) (lf 9933086740) (lf 130307497681061) (lf 130307497681061)) (node (lf 3514795) (lf 8781496940485470027802) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3391763) (lf 130852890460196) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 1135014319756378152) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172896167502018) (lf 7084360458003596869660) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911075) (lf 12013830180) (lf 16040911075) (lf 16040911075))) (node (node (lf 1269899) (lf 3162439) (lf 1269899) (lf 1269899)) (node (lf 59927477723173) (lf 864793392365174842) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027432133) (lf 8855211866882985787432) (lf 14027432133) (lf 14027432133)) (node (lf 132507057823917) (lf 76974940848136) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080579607) (lf 3539315) (lf 2080579607) (lf 2080579607)) (node (lf 1466535) (lf 1135023667417153620) (lf 1466535) (lf 1466535)) (node (lf 1098995421161226388) (lf 9298276004821570879540) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1859763) (lf 6936669403027247153164) (lf 1859763) (lf 1859763))) (node (node (lf 10537312397) (lf 878307490923020316) (lf 10537312397) (lf 10537312397)) (node (lf 106115557187757) (lf 8412417942723020161048) (lf 106115557187757) (lf 106115557187757)) (node (lf 12913148743045081579550) (lf 16577003528) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 139104664527037) (lf 7674539170375017906196) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409359877) (lf 3375389) (lf 130854501072956) (lf 1409359877)) (node (lf 3154452519) (lf 1026927928967725100) (lf 3154452519) (lf 3154452519)) (node (lf 8486466154191170060422) (lf 1008911880116764700) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16711999657) (lf 13289021510) (lf 16711999657) (lf 16711999657))) (node (node (lf 1216014783430770703) (lf 3342673) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 61026049777679) (lf 900825487919087680) (lf 61026049777679) (lf 61026049777679)) (node (lf 6375989263) (lf 9150666016837537234984) (lf 6375989263) (lf 6375989263)) (node (lf 62129856897071) (lf 7674512142180183867400) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10268893333) (lf 85771235647516) (lf 10268893333) (lf 10268893333)) (node (lf 8120639529) (lf 126458871177318) (lf 8120639529) (lf 8120639529)) (node (lf 16711868629) (lf 8855337980866691924032) (lf 16711868629) (lf 16711868629)) (node (lf 16712114389) (lf 130851279847436) (lf 16712114389) (lf 16712114389))) (node (node (lf 12819095707) (lf 756691608145297438) (lf 12819095707) (lf 12819095707)) (node (lf 139100905906333) (lf 7896017195049270280216) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101321425) (lf 806234502648332300) (lf 15101321425) (lf 15101321425)) (node (lf 1148555360443678910) (lf 129752305074196) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11074183301) (lf 3244331) (lf 13959692368) (lf 11074183301)) (node (lf 1333096278779019300) (lf 954858787842981934) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1646791) (lf 9298185919634883772444) (lf 1646791) (lf 1646791)) (node (lf 1117024664419893416) (lf 15973376110) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 1204243) (lf 3162463) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 1135012668542779456) (lf 1532083) (lf 1532083)) (node (lf 184725470322766) (lf 9150449846254446313516) (lf 184725470322766) (lf 184725470322766)) (node (lf 140203773452463) (lf 122054918258696) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 50031738724379) (lf 900803497686532120) (lf 50031738724379) (lf 50031738724379)) (node (lf 105016045559963) (lf 1117018065000661092) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711753881) (lf 1117015866312949832) (lf 16711753881) (lf 16711753881)) (node (lf 2023639) (lf 6051225688587089690638) (lf 2023639) (lf 2023639))) (node (node (lf 15100797081) (lf 123158389833758) (lf 15100797081) (lf 15100797081)) (node (lf 12953575599) (lf 8486529178191163850776) (lf 12953575599) (lf 12953575599)) (node (lf 64328745918501) (lf 12013649934) (lf 64328745918501) (lf 64328745918501)) (node (lf 3162371) (lf 7674584209669826576410) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3440955) (lf 8781650085962545086532) (lf 13355901063)) (node (lf 3959808035) (lf 864790093830291508) (lf 3959808035) (lf 3959808035)) (node (lf 1486246157188972610) (lf 7379535385880762466334) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1126030764565946594) (lf 936857586157355078) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 46732801187861) (lf 3178861) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460757) (lf 1117002671837872200) (lf 134702859460757) (lf 134702859460757)) (node (lf 14698586323) (lf 9298194936729743179822) (lf 14698586323) (lf 14698586323)) (node (lf 16175177937) (lf 936823497874341896) (lf 16175177937) (lf 16175177937))) (node (node (lf 33537051025429) (lf 1135014318682636312) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064438813) (lf 1144046255204073539) (lf 33539064438813) (lf 33539064438813)) (node (lf 14967070875) (lf 1144052858850623612) (lf 14967070875) (lf 14967070875)) (node (lf 16980598971) (lf 7231970431693979353102) (lf 16980598971) (lf 16980598971))) (node (node (lf 319523) (lf 864783496760524840) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 8486258964412544385052) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 891794094777851924) (lf 15906676901) (lf 15906676901)) (node (lf 3211529) (lf 882790197950447642) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 286725) (lf 3244301) (lf 891797397205205018) (lf 286725)) (node (lf 1351717) (lf 963877533915988008) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 8412490002516081475612) (lf 1630403) (lf 1630403)) (node (lf 134706081079461) (lf 10335182874) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 9740205143286557491204) (lf 3350935) (lf 8781587036667273412678) (lf 9740205143286557491204)) (node (lf 1342130966160048162) (lf 123158390014004) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1679499) (lf 1008922875367424030) (lf 1679499) (lf 1679499)) (node (lf 59930565189677) (lf 1062963873282097232) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 99516339658901) (lf 3342701) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 963886881576763476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933445) (lf 8486340042399976734772) (lf 5704933445) (lf 5704933445)) (node (lf 1007699) (lf 8190993956846249820172) (lf 1007699) (lf 1007699))) (node (node (lf 33537050976269) (lf 878288799225069596) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311925) (lf 1144050657881211000) (lf 68723839311925) (lf 68723839311925)) (node (lf 6107602973) (lf 9372081032898448162936) (lf 6107602973) (lf 6107602973)) (node (lf 16846119099) (lf 8191246159524894654478) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335431) (lf 3408153) (lf 7674728330355460833316) (lf 1335431)) (node (lf 99517413531813) (lf 810742500255236140) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 8486313007608072929308) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 999897534573559844) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1206988891270258692) (lf 3162443) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 130303739076749) (lf 963877535123947578) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480269) (lf 8486313014205142695976) (lf 15906480269) (lf 15906480269)) (node (lf 139104127393965) (lf 8190984947447971807240) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14429642887) (lf 3449251) (lf 14429642887) (lf 14429642887)) (node (lf 1368215) (lf 1026938372113596502) (lf 1368215) (lf 1368215)) (node (lf 12618104422856248573974) (lf 9298059835337991585850) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121131109) (lf 693631317019148300) (lf 8121131109) (lf 8121131109))) (node (node (lf 1302559) (lf 123158389817372) (lf 1302559) (lf 1302559)) (node (lf 139100906021037) (lf 6862900447727854010392) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202833862815) (lf 936823494652878856) (lf 140202833862815) (lf 140202833862815)) (node (lf 1139548161054703804) (lf 90169885884436) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 129755526299716) (lf 4630618117)) (node (lf 11745435815) (lf 1116999921515298860) (lf 11745435815) (lf 11745435815)) (node (lf 44535120453641) (lf 9298059818845317169180) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711983305) (lf 13959618640) (lf 16711983305) (lf 16711983305))) (node (node (lf 9597722761) (lf 3408215) (lf 9597722761) (lf 9597722761)) (node (lf 130854635823270) (lf 963877535526600768) (lf 130854635823270) (lf 130854635823270)) (node (lf 14966972615) (lf 6862999537914772619308) (lf 14966972615) (lf 14966972615)) (node (lf 110620845065368920025317422) (lf 7674539163777948139528) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268876937) (lf 878287699444989976) (lf 10268876937) (lf 10268876937)) (node (lf 16711622837) (lf 138553498624124) (lf 16711622837) (lf 16711622837)) (node (lf 16711868617) (lf 1117015865776078912) (lf 16711868617) (lf 16711868617)) (node (lf 16443547861) (lf 7674737324360576057356) (lf 16443547861) (lf 16443547861))) (node (node (lf 14966579343) (lf 878297595452440606) (lf 14966579343) (lf 14966579343)) (node (lf 9298010295745849426076) (lf 9297969744653746339864) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7181492323) (lf 882803942651101196) (lf 7181492323) (lf 7181492323)) (node (lf 70927023841393) (lf 8707745989688981749780) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 4764803079) (lf 3424565) (lf 15838740588) (lf 4764803079)) (node (lf 11342766245) (lf 1026916381881040942) (lf 11342766245) (lf 11342766245)) (node (lf 114912455598217) (lf 6641584558137745408030) (lf 114912455598217) (lf 114912455598217)) (node (lf 8255283307) (lf 1048695) (lf 8255283307) (lf 8255283307))) (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (node (lf 93089501971846011145191444) (lf 963880284506996808) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16174948557) (lf 9371846803936382615596) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762365821102) (lf 7305757404690416893960) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10404369013426501156891) (lf 123155503407128) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9224227824150620029082) (lf 1080990367493259366) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117015867253129368) (lf 1135030265627770964) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16712114361) (lf 90169483231246) (lf 16712114361) (lf 16712114361))) (node (node (lf 15100780697) (lf 1080971123556745246) (lf 15100780697) (lf 15100780697)) (node (lf 17114325179) (lf 6420178592157042720796) (lf 17114325179) (lf 17114325179)) (node (lf 13134568224772871192612) (lf 1071955127135223822) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3260675) (lf 122056126218266) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548871) (lf 3162383) (lf 936833393478991898) (lf 548871)) (node (lf 55528357437477) (lf 1026927928699289640) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042054213) (lf 6641611578635998052380) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 846775146571595802) (lf 1892455) (lf 1892455))) (node (node (lf 11342520455) (lf 3547567) (lf 999907977518104646) (lf 11342520455)) (node (lf 4094009381) (lf 1080962875944468532) (lf 4094009381) (lf 4094009381)) (node (lf 1695883) (lf 1035951070201561118) (lf 1695883) (lf 1695883)) (node (lf 13429788193594314408036) (lf 114361222824016) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7822122132367603810436) (lf 3285391) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123072213014) (lf 1026937276360065108) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295916741) (lf 9298059832039456702516) (lf 14295916741) (lf 14295916741)) (node (lf 2056437) (lf 81373255860236) (lf 2056437) (lf 2056437))) (node (node (lf 10478020865789331144716) (lf 783712106397941788) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 33538661785629) (lf 6198808653873847435288) (lf 33538661785629) (lf 33538661785629)) (node (lf 191321063718940) (lf 806221308240166920) (lf 191321063718940) (lf 191321063718940)) (node (lf 8389615725) (lf 999877191192526862) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 1597579) (lf 3522841) (lf 8781650068370359042084) (lf 1597579)) (node (lf 6641602578041397330052) (lf 878307491996762156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98530627489893313900199942) (lf 7379535384781250838556) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711999717) (lf 12617441340) (lf 16711999717) (lf 16711999717))) (node (node (lf 13758734477) (lf 3293515) (lf 13758734477) (lf 13758734477)) (node (lf 129753983254668) (lf 1035935129162006586) (lf 129753983254668) (lf 129753983254668)) (node (lf 6376005711) (lf 9150422822457658785832) (lf 6376005711) (lf 6376005711)) (node (lf 9298240007368015970476) (lf 78074452492296) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 31337759285257) (lf 3187075) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639465) (lf 1117010368419266646) (lf 3825639465) (lf 3825639465)) (node (lf 14967038151) (lf 8486529196882861523002) (lf 14967038151) (lf 14967038151)) (node (lf 8389566549) (lf 7674584201973245181964) (lf 8389566549) (lf 8389566549))) (node (node (lf 52228882882575) (lf 1080971123422527516) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472885) (lf 1008898685708599320) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699579551) (lf 1062947927477813256) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023726687) (lf 7674584206371291693076) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 9463472261) (lf 3375401) (lf 122059079008326) (lf 9463472261)) (node (lf 11745419399) (lf 810743599766863918) (lf 11745419399) (lf 11745419399)) (node (lf 114912455614661) (lf 9298122869240100470812) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712081577) (lf 14899142750) (lf 16712081577) (lf 16712081577))) (node (node (lf 14026924169) (lf 3539287) (lf 14026924169) (lf 14026924169)) (node (lf 1071961176664227982) (lf 1026927930309902400) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966972559) (lf 8855247897879028072492) (lf 14966972559) (lf 14966972559)) (node (lf 140203907735787) (lf 7305649318299359805448) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268876937) (lf 878296495538143256) (lf 10268876937) (lf 10268876937)) (node (lf 12416524441) (lf 139653010145347) (lf 12416524441) (lf 12416524441)) (node (lf 16711950549) (lf 9298239982621621616704) (lf 16711950549) (lf 16711950549)) (node (lf 991351) (lf 8707863078881247084556) (lf 991351) (lf 991351))) (node (node (lf 122606218076303) (lf 864777999202385950) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592287) (lf 9150422813661565763608) (lf 4362592287) (lf 4362592287)) (node (lf 15504007331) (lf 999876091076919308) (lf 15504007331) (lf 15504007331)) (node (lf 70927023743041) (lf 8707800032884510294036) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 8191246189211708604484) (lf 9597689991)) (node (lf 11342749833) (lf 1080971124630487086) (lf 11342749833) (lf 11342749833)) (node (lf 1712329) (lf 7895990176750040891422) (lf 1712329) (lf 1712329)) (node (lf 909419) (lf 891816092325429308) (lf 909419) (lf 909419))) (node (node (lf 1220629) (lf 3539301) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 1026930675532202056) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8855446076609906966728) (lf 8412553062806469427246) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 70926084202605) (lf 8191246156226359771144) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 6862900449933387776138) (lf 1035911486507892760) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026805) (lf 1144040758518464614) (lf 35738222026805) (lf 35738222026805)) (node (lf 745555) (lf 9150621006130030886998) (lf 745555) (lf 745555)) (node (lf 8389615707) (lf 107761669537806) (lf 8389615707) (lf 8389615707))) (node (node (lf 1581209) (lf 1144021518340046878) (lf 1581209) (lf 1581209)) (node (lf 9371810785588751483038) (lf 1008893188418813980) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15369789637) (lf 738671710735466516) (lf 15369789637) (lf 15369789637)) (node (lf 3416479) (lf 7231970438291049119770) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 9518817198302440767492) (lf 3293455) (lf 114360215797796) (lf 9518817198302440767492)) (node (lf 88255274414894044227608610) (lf 1080971124227833896) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11953940565910645915652) (lf 8486285986010308657180) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13208400242012121219110) (lf 1112503467505221658) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7379454317793297612932) (lf 3260741) (lf 1062963869859545168) (lf 7379454317793297612932)) (node (lf 7315365933) (lf 1135014320561684532) (lf 7315365933) (lf 7315365933)) (node (lf 1794187) (lf 9150620975343705309214) (lf 1794187) (lf 1794187)) (node (lf 13429788193594314358828) (lf 5460866824533992112136) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 7822230220957885309060) (lf 3359091) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515671) (lf 1080980471888609364) (lf 1515671) (lf 1515671)) (node (lf 14295802005) (lf 1135030263480287284) (lf 14295802005) (lf 14295802005)) (node (lf 2056419) (lf 7674512144379207122956) (lf 2056419) (lf 2056419))) (node (node (lf 86322065875085) (lf 837755301926486044) (lf 86322065875085) (lf 86322065875085)) (node (lf 95509714816837451367415836) (lf 7379400274593406222360) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1826911) (lf 806234502379896840) (lf 1826911) (lf 1826911)) (node (lf 8658067517) (lf 6936669407425293664276) (lf 8658067517) (lf 8658067517)))) (node (node (node (lf 7158066364012550996100) (lf 3277083) (lf 114361826410556) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 123156846174252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489772093634) (lf 9150422815860589019164) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175128777) (lf 13154312260) (lf 16175128777) (lf 16175128777))) (node (node (lf 1215997190170861574) (lf 3244369) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 3154436111) (lf 1116999922454822970) (lf 3154436111) (lf 3154436111)) (node (lf 7449731143) (lf 1135030262674980904) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929895) (lf 6051198663690790535176) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10330428896601853558792) (lf 3211649) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543129) (lf 125359359090788) (lf 4362543129) (lf 4362543129)) (node (lf 9076798001593970114710) (lf 9298194943326812946490) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852433461) (lf 114358605185036) (lf 7852433461) (lf 7852433461))) (node (node (lf 10551960982613777367054) (lf 1144000076588236828) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 103915996946589) (lf 8855211858086892765208) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918371161129118) (lf 806225706555179020) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140204578693311) (lf 108861583835156) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 10000375941) (lf 3522857) (lf 122059750096976) (lf 10000375941)) (node (lf 1384489) (lf 878307492130979886) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 1144037461124431900) (lf 14027399367) (lf 14027399367)) (node (lf 1117024664420122792) (lf 15838666860) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1712269) (lf 3277149) (lf 1712269) (lf 1712269)) (node (lf 417827) (lf 1080971125838446656) (lf 417827) (lf 417827)) (node (lf 1513271052884099144) (lf 8412553061706957799468) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 140203907735727) (lf 107761266884616) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1269787) (lf 878304192119652376) (lf 1269787) (lf 1269787)) (node (lf 4094124059) (lf 1080989264223535204) (lf 4094124059) (lf 4094124059)) (node (lf 16711950537) (lf 9372081002112122585152) (lf 16711950537) (lf 16711950537)) (node (lf 2040055) (lf 81373390077966) (lf 2040055) (lf 2040055))) (node (node (lf 1302685) (lf 954870333990141982) (lf 1302685) (lf 1302685)) (node (lf 8523341883) (lf 1035951069798907928) (lf 8523341883) (lf 8523341883)) (node (lf 59930162520101) (lf 806225706689396750) (lf 59930162520101) (lf 59930162520101)) (node (lf 70926621089857) (lf 90170288537626) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 10134610055) (lf 3506487) (lf 8707800059272789360708) (lf 10134610055)) (node (lf 7181033517) (lf 1144021519413788718) (lf 7181033517) (lf 7181033517)) (node (lf 745539) (lf 8486313008707584557086) (lf 745539) (lf 745539)) (node (lf 16846266603) (lf 936856486645727300) (lf 16846266603) (lf 16846266603))) (node (node (lf 46731190542357) (lf 3457383) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 1080973871060746312) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107586579) (lf 1144037462332391470) (lf 6107586579) (lf 6107586579)) (node (lf 16175194349) (lf 8191291192222633558024) (lf 16175194349) (lf 16175194349))) (node (node (lf 8043618172539877081226) (lf 1116976279800709144) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064504365) (lf 1135039056821846128) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376087579) (lf 1144046261780856944) (lf 6376087579) (lf 6376087579)) (node (lf 17114833147) (lf 129751902421006) (lf 17114833147) (lf 17114833147))) (node (node (lf 1008911880251736216) (lf 878297596123529256) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 12953575613) (lf 6641584557038233780252) (lf 12953575613) (lf 12953575613)) (node (lf 125909316706469) (lf 16577101844) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 7305793443383040573466) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 11006902308) (lf 1335429)) (node (lf 88255274414894044227608580) (lf 1144006673658003496) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7822338331541218279556) (lf 7379508363183486566428) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007367) (lf 11006828580) (lf 15504007367) (lf 15504007367))) (node (node (lf 1155085) (lf 3211591) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 878307492936286266) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906513101) (lf 6641611585233067819048) (lf 15906513101) (lf 15906513101)) (node (lf 139104396091565) (lf 6936606350433440595976) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5838675991) (lf 3252619) (lf 5838675991) (lf 5838675991)) (node (lf 1466519) (lf 1144030862913814612) (lf 1466519) (lf 1466519)) (node (lf 1761367) (lf 9298023806540972556346) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 7231817308207136849932) (lf 1728691) (lf 1728691))) (node (node (lf 12684861589) (lf 900827138327379996) (lf 12684861589) (lf 12684861589)) (node (lf 139101174472891) (lf 8486204919017992585240) (lf 139101174472891) (lf 139101174472891)) (node (lf 12913288357382577569822) (lf 882803942382665736) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 139105000128748) (lf 8191048004439824875540) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 2483101701) (lf 3490077) (lf 12617515068) (lf 2483101701)) (node (lf 6912548903) (lf 1035935128222482476) (lf 6912548903) (lf 6912548903)) (node (lf 8486466157489704943750) (lf 9298023790048298139676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503794345) (lf 13288529990) (lf 15503794345) (lf 15503794345))) (node (node (lf 9961593105864873598982) (lf 3162451) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 61027123585039) (lf 900827140743299136) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449731087) (lf 9372026945722454507560) (lf 7449731087) (lf 7449731087)) (node (lf 69826572574767) (lf 8781316786604770230280) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84122774184073) (lf 86870747275294) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639513) (lf 131956428857456) (lf 8120639513) (lf 8120639513)) (node (lf 14430150809) (lf 8855392024062220468288) (lf 14430150809) (lf 14430150809)) (node (lf 16712114357) (lf 9396289548) (lf 16712114357) (lf 16712114357))) (node (node (lf 14966579355) (lf 878294296917508126) (lf 14966579355) (lf 14966579355)) (node (lf 7084401006900703232156) (lf 1008905282778464280) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1843423) (lf 9395658764) (lf 1843423) (lf 1843423)) (node (lf 1148555360443547838) (lf 130851816718356) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13221666949) (lf 3309867) (lf 129757271130206) (lf 13221666949)) (node (lf 1333088032240467976) (lf 954870335063883822) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 13490512009) (lf 9150620974244193681436) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664285675688) (lf 15972884590) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 1812111379) (lf 3211615) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 1135014321366990912) (lf 1466531) (lf 1466531)) (node (lf 184725470322760) (lf 9298023798844391161900) (lf 184725470322760) (lf 184725470322760)) (node (lf 131407143362735) (lf 129751499767816) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 32437673615379) (lf 900827138058944536) (lf 32437673615379) (lf 32437673615379)) (node (lf 138001394393243) (lf 1135032459752079460) (lf 138001394393243) (lf 138001394393243)) (node (lf 1117015867253227720) (lf 1135030264822464584) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2039929) (lf 84671925010446) (lf 2039929) (lf 2039929))) (node (node (lf 1581215) (lf 1026907585788018718) (lf 1581215) (lf 1581215)) (node (lf 12953575583) (lf 9150620972045170425880) (lf 12953575583) (lf 12953575583)) (node (lf 59930162274341) (lf 9530433550) (lf 59930162274341) (lf 59930162274341)) (node (lf 3187075) (lf 103364428267546) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 999906878006476868) (lf 13356032135)) (node (lf 7181033507) (lf 878307492533633076) (lf 7181033507) (lf 7181033507)) (node (lf 1695949) (lf 8412553054010376405022) (lf 1695949) (lf 1695949)) (node (lf 1941613) (lf 1112503470458011718) (lf 1941613) (lf 1941613))) (node (node (lf 83417800140907063963435012) (lf 3195245) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702322458773) (lf 1135017070347386952) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 7084387492795500675124) (lf 14295916691) (lf 14295916691)) (node (lf 132507124990160) (lf 8707863076682223829000) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1946378261) (lf 1143997877564981272) (lf 1946378261) (lf 1946378261)) (node (lf 68723570860077) (lf 1144046259834699888) (lf 68723570860077) (lf 68723570860077)) (node (lf 14698569883) (lf 9150621013826612281444) (lf 14698569883) (lf 14698569883)) (node (lf 17114816747) (lf 7305757407988951777294) (lf 17114816747) (lf 17114816747))) (node (node (lf 811043) (lf 878307491728326696) (lf 811043) (lf 811043)) (node (lf 565315) (lf 9150341751067296202780) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 891811142442729492) (lf 16443547845) (lf 16443547845)) (node (lf 3227913) (lf 7674737332057157451802) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 548869) (lf 3260685) (lf 8191291202118238208026) (lf 548869)) (node (lf 55528088969251) (lf 123156577738792) (lf 55528088969251) (lf 55528088969251)) (node (lf 1728707) (lf 8855211860285916020764) (lf 1728707) (lf 1728707)) (node (lf 130307497435301) (lf 12013748250) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9740205152082650513412) (lf 3375425) (lf 936857582734803014) (lf 9740205152082650513412)) (node (lf 1342130966965370924) (lf 1026919680415924276) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1695939) (lf 1008923974879068190) (lf 1695939) (lf 1695939)) (node (lf 68727060930661) (lf 1112518864292118608) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117110136316053) (lf 3162479) (lf 117110136316053) (lf 117110136316053)) (node (lf 466983) (lf 123159530528852) (lf 466983) (lf 466983)) (node (lf 7852433477) (lf 9150422829054728552500) (lf 7852433477) (lf 7852433477)) (node (lf 811091) (lf 8781289767206029213708) (lf 811091) (lf 811091))) (node (node (lf 1946329101) (lf 756690508633669660) (lf 1946329101) (lf 1946329101)) (node (lf 35738221912093) (lf 1144052853146370172) (lf 35738221912093) (lf 35738221912093)) (node (lf 8389353501) (lf 98415686901772) (lf 8389353501) (lf 8389353501)) (node (lf 9372081034554964132026) (lf 8707754993589701623822) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1597575) (lf 3424537) (lf 8191237164420267802660) (lf 1597575)) (node (lf 95119098552453) (lf 878300894926897196) (lf 95119098552453) (lf 95119098552453)) (node (lf 56630687899719) (lf 9150395794262824747036) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 1071955128611618852) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10537246853) (lf 3195211) (lf 10537246853) (lf 10537246853)) (node (lf 130304812884109) (lf 123157785698362) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027648652) (lf 9150395800859894513704) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9298240007368016167116) (lf 8707493781512778776584) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7895918115861830975622) (lf 3473785) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361316282518) (lf 1026938375871692886) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967038163) (lf 1035951072080609338) (lf 14967038163) (lf 14967038163)) (node (lf 8121131093) (lf 90169349013516) (lf 8121131093) (lf 8121131093))) (node (node (lf 17044242358287) (lf 1026927927893983260) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100906021021) (lf 1008893188150378520) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699612375) (lf 936847137911209992) (lf 140202699612375) (lf 140202699612375)) (node (lf 139104597409980) (lf 6936714443421567451156) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 130855037943876) (lf 2483200005)) (node (lf 15503532199) (lf 1135014320024813612) (lf 15503532199) (lf 15503532199)) (node (lf 44535120437257) (lf 1008922875233206300) (lf 44535120437257) (lf 44535120437257)) (node (lf 16711983273) (lf 16577593424) (lf 16711983273) (lf 16711983273))) (node (node (lf 1171597) (lf 3424599) (lf 1171597) (lf 1171597)) (node (lf 130853629116558) (lf 123158188351552) (lf 130853629116558) (lf 130853629116558)) (node (lf 16040714439) (lf 7084360466799689891884) (lf 16040714439) (lf 16040714439)) (node (lf 110621361578709332567638062) (lf 8707556831907562078216) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 12416393365) (lf 756688309610414104) (lf 12416393365) (lf 12416393365)) (node (lf 12953526441) (lf 138553498501187) (lf 12953526441) (lf 12953526441)) (node (lf 14430052505) (lf 1135030264285593664) (lf 14430052505) (lf 14430052505)) (node (lf 16443547829) (lf 8191246158425383026700) (lf 16443547829) (lf 16443547829))) (node (node (lf 14966841503) (lf 810734803673841694) (lf 14966841503) (lf 14966841503)) (node (lf 1564735) (lf 7896044216647034552344) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 891811141905858572) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841345) (lf 7674737328758622568468) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1543626759) (lf 3473717) (lf 15972958318) (lf 1543626759)) (node (lf 11342766217) (lf 1026927929101942830) (lf 11342766217) (lf 11342766217)) (node (lf 1646789) (lf 6862945487022662680606) (lf 1646789) (lf 1646789)) (node (lf 893035) (lf 2023552) (lf 893035) (lf 893035))) (node (node (lf 14161191059) (lf 3375461) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 123158725222472) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206729) (lf 1008922876306948140) (lf 15101206729) (lf 15101206729)) (node (lf 9372026984762097385646) (lf 7305793433487435923464) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10404369013426366930962) (lf 123158389784600) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1126003273486450842) (lf 1117019160754192486) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1117015867118911640) (lf 9298239993616737894484) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2039993) (lf 6936714440123032567822) (lf 2039993) (lf 2039993))) (node (node (lf 1581213) (lf 1116999920575774750) (lf 1581213) (lf 1581213)) (node (lf 12819226783) (lf 6641539521041959993372) (lf 12819226783) (lf 12819226783)) (node (lf 13134604253569890156580) (lf 1112473780288176148) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3293443) (lf 129752707727386) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 286739) (lf 3211535) (lf 103365099356196) (lf 286739)) (node (lf 55528894308389) (lf 1035920282600914984) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940565910847266882) (lf 6862972507520915324956) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 61029808365639) (lf 846761400327438362) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 13490004103) (lf 3178821) (lf 8707863116264642429008) (lf 13490004103)) (node (lf 3020201997) (lf 1080971125033140276) (lf 3020201997) (lf 3020201997)) (node (lf 1794243) (lf 1117015863494377502) (lf 1794243) (lf 1794243)) (node (lf 13429734148749317144620) (lf 1071978769118249054) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7822230220957885309074) (lf 3309935) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515699) (lf 1035944471856726100) (lf 1515699) (lf 1515699)) (node (lf 14295916693) (lf 1008922876843819060) (lf 14295916693) (lf 14295916693)) (node (lf 2007251) (lf 6936642381429482881036) (lf 2007251) (lf 2007251))) (node (node (lf 10537361557) (lf 783712101566103580) (lf 10537361557) (lf 10537361557)) (node (lf 68723570810925) (lf 6346382606463792283672) (lf 68723570810925) (lf 68723570810925)) (node (lf 191323345469468) (lf 666607515064238088) (lf 191323345469468) (lf 191323345469468)) (node (lf 8658067573) (lf 8781713106670514438158) (lf 8658067573) (lf 8658067573)))) (node (node (node (lf 1335443) (lf 3162395) (lf 999889285820432420) (lf 1335443)) (node (lf 8412526040113757855906) (lf 900814492802809900) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217785703672605851654) (lf 1008908581581832220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504023753) (lf 16577429564) (lf 15504023753) (lf 15504023753))) (node (node (lf 7527046286980775231620) (lf 3342667) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129754989961356) (lf 1080966174479351866) (lf 129754989961356) (lf 129754989961356)) (node (lf 7449747535) (lf 8855301938875533361192) (lf 7449747535) (lf 7449747535)) (node (lf 9298226494919463764140) (lf 6936615357632695353352) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10330428896601853558792) (lf 3219847) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825639449) (lf 1135024766928781398) (lf 3825639449) (lf 3825639449)) (node (lf 14967038103) (lf 9150611983537613340730) (lf 14967038103) (lf 14967038103)) (node (lf 8389566517) (lf 103363488743436) (lf 8389566517) (lf 8389566517))) (node (node (lf 52231030431759) (lf 1116978478823964700) (lf 52231030431759) (lf 52231030431759)) (node (lf 106115557073053) (lf 8486258962213521129496) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161194702) (lf 1112518859460280328) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023595583) (lf 8191093040436098662420) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 10000343173) (lf 3408169) (lf 129755660517446) (lf 10000343173)) (node (lf 15503581351) (lf 878300895061114926) (lf 15503581351) (lf 15503581351)) (node (lf 13490512069) (lf 1035951070067343388) (lf 13490512069) (lf 13490512069)) (node (lf 16174882985) (lf 16577708126) (lf 16174882985) (lf 16174882985))) (node (node (lf 1712271) (lf 3178845) (lf 1712271) (lf 1712271)) (node (lf 1466419) (lf 1035933476740448320) (lf 1466419) (lf 1466419)) (node (lf 16040714383) (lf 9297969755648862617644) (lf 16040714383) (lf 16040714383)) (node (lf 140203907735783) (lf 7674584199774221926408) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12416393353) (lf 783709907374686232) (lf 12416393353) (lf 12416393353)) (node (lf 16711622825) (lf 139653010710654) (lf 16711622825) (lf 16711622825)) (node (lf 15101239449) (lf 9372026958916594040896) (lf 15101239449) (lf 15101239449)) (node (lf 1040503) (lf 8781650055176219508748) (lf 1040503) (lf 1040503))) (node (node (lf 122606218043535) (lf 878307491057238046) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523358271) (lf 1008923974476415000) (lf 8523358271) (lf 8523358271)) (node (lf 8634112179769926238370) (lf 1112511163147206668) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889590897) (lf 8781587009179482718228) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 10134560903) (lf 3408183) (lf 8707755023276515573828) (lf 10134560903)) (node (lf 12416524425) (lf 1116988374428614702) (lf 12416524425) (lf 12416524425)) (node (lf 1646729) (lf 1008901984646184990) (lf 1646729) (lf 1646729)) (node (lf 1007723) (lf 936852081955274803) (lf 1007723) (lf 1007723))) (node (node (lf 15944596496403) (lf 3359079) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916265447589) (lf 1026930679290298440) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 9150422825756193669166) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 8707754990291166740488) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8043492070650799079562) (lf 1035935126880305176) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738222026797) (lf 1144040762276560998) (lf 35738222026797) (lf 35738222026797)) (node (lf 1007707) (lf 1117019166458445926) (lf 1007707) (lf 1007707)) (node (lf 8389615675) (lf 108861181181966) (lf 8389615675) (lf 8389615675))) (node (node (lf 1843353) (lf 774711504212951080) (lf 1843353) (lf 1843353)) (node (lf 1581121) (lf 8486213928416270598172) (lf 1581121) (lf 1581121)) (node (lf 15369789605) (lf 9932529684) (lf 15369789605) (lf 15369789605)) (node (lf 3449251) (lf 7305757414586021543962) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 3326223) (lf 122056797306916) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 1116985075893731368) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 9297942725255005323292) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400238163494748198) (lf 1071941381696372762) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1155211) (lf 3293509) (lf 1071971069114302544) (lf 1155211)) (node (lf 7315234829) (lf 1144013270727770164) (lf 7315234829) (lf 7315234829)) (node (lf 1925259) (lf 9298194927933650157598) (lf 1925259) (lf 1925259)) (node (lf 139104127639725) (lf 5682227753418909384712) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1237015) (lf 3391859) (lf 1237015) (lf 1237015)) (node (lf 2023609) (lf 1117009265149542484) (lf 2023609) (lf 2023609)) (node (lf 16443416725) (lf 1144037462735044660) (lf 16443416725) (lf 16443416725)) (node (lf 2056403) (lf 8707529812508821061644) (lf 2056403) (lf 2056403))) (node (node (lf 103914386186389) (lf 878304192388087836) (lf 103914386186389) (lf 103914386186389)) (node (lf 95509714830349899516968988) (lf 7895909108658213191704) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69825364418591) (lf 9127223304) (lf 69825364418591) (lf 69825364418591)) (node (lf 8389500989) (lf 7231817312605183361044) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1089541) (lf 3293467) (lf 122058407919676) (lf 1089541)) (node (lf 8412526040113757855876) (lf 123158389948460) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7896134315035445444742) (lf 9297996768450533867548) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175128745) (lf 16577495108) (lf 16175128745) (lf 16175128745))) (node (node (lf 1216014782356905990) (lf 3260753) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4228243471) (lf 1135014320964337722) (lf 4228243471) (lf 4228243471)) (node (lf 5302181903) (lf 1144037461929738280) (lf 5302181903) (lf 5302181903)) (node (lf 62129856929839) (lf 81372987424776) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1261038683667218440) (lf 3309953) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8120705081) (lf 125359359549540) (lf 8120705081) (lf 8120705081)) (node (lf 15101255893) (lf 9298276008120105762874) (lf 15101255893) (lf 15101255893)) (node (lf 16980582645) (lf 122055186694156) (lf 16980582645) (lf 16980582645))) (node (node (lf 10671579287) (lf 1144000075715338268) (lf 10671579287) (lf 10671579287)) (node (lf 139100905971885) (lf 6862972505321892069400) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918370892693662) (lf 1112470481216372748) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 140203773386943) (lf 114359142055956) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 11074117765) (lf 3162411) (lf 129756331606096) (lf 11074117765)) (node (lf 22542605918217) (lf 900815592314437678) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399367) (lf 8486529180390187106332) (lf 14027399367) (lf 14027399367)) (node (lf 1080990369708572840) (lf 16577822828) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 1712265) (lf 3293533) (lf 1712265) (lf 1712265)) (node (lf 417811) (lf 1116998270033264704) (lf 417811) (lf 417811)) (node (lf 184723389923400) (lf 9297996777246626889772) (lf 184723389923400) (lf 184723389923400)) (node (lf 140203773485287) (lf 108860778528776) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 17044376608787) (lf 864774700667502616) (lf 17044376608787) (lf 17044376608787)) (node (lf 4228341787) (lf 1080989267981631588) (lf 4228341787) (lf 4228341787)) (node (lf 15101141145) (lf 1008922878185996360) (lf 15101141145) (lf 15101141145)) (node (lf 2089207) (lf 7231790287708884205582) (lf 2089207) (lf 2089207))) (node (node (lf 15100797085) (lf 963857191004717086) (lf 15100797085) (lf 15100797085)) (node (lf 4228243487) (lf 1117015863091724312) (lf 4228243487) (lf 4228243487)) (node (lf 55531981545509) (lf 806234502782550030) (lf 55531981545509) (lf 55531981545509)) (node (lf 14167680482238421467248) (lf 6936714446720102334490) (lf 14167680482238421467248) (lf 14167680482238421467248)))) (node (node (node (lf 11208351879) (lf 3522871) (lf 8781587035567761784900) (lf 11208351879)) (node (lf 3959791651) (lf 837768496066019380) (lf 3959791651) (lf 3959791651)) (node (lf 876611) (lf 9150395795362336374814) (lf 876611) (lf 876611)) (node (lf 16040943843) (lf 1112519962998456388) (lf 16040943843) (lf 16040943843))) (node (node (lf 29138736029701) (lf 3506535) (lf 29138736029701) (lf 29138736029701)) (node (lf 103915996881045) (lf 1080973874818842696) (lf 103915996881045) (lf 103915996881045)) (node (lf 102157552558725185994768402) (lf 8486529190285791756334) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507192107217) (lf 8707800026287440527368) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1286173) (lf 1116999920173121560) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 1135039060579942512) (lf 33539064504349) (lf 33539064504349)) (node (lf 14967070931) (lf 1135043460572610680) (lf 14967070931) (lf 14967070931)) (node (lf 16980599019) (lf 130851414065166) (lf 16980599019) (lf 16980599019))) (node (node (lf 1335331) (lf 810740301231980584) (lf 1335331) (lf 1335331)) (node (lf 12953559225) (lf 6862945485923151052828) (lf 12953559225) (lf 12953559225)) (node (lf 16443613413) (lf 846775146168942612) (lf 16443613413) (lf 16443613413)) (node (lf 3383707) (lf 7674728324857902694426) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 7231970443788607258660) (lf 1597573)) (node (lf 95119098552483) (lf 1144021519011135528) (lf 95119098552483) (lf 95119098552483)) (node (lf 8412634141899923931268) (lf 7896017197248293535772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 16577232932) (lf 16040911047) (lf 16040911047))) (node (node (lf 147336437276676) (lf 3227975) (lf 147336437276676) (lf 147336437276676)) (node (lf 59927477723149) (lf 900822189384204346) (lf 59927477723149) (lf 59927477723149)) (node (lf 14027432077) (lf 6862972514117985091624) (lf 14027432077) (lf 14027432077)) (node (lf 132507057627309) (lf 7231754255613330292744) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5838725143) (lf 3375481) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 1144030866671910996) (lf 1564839) (lf 1564839)) (node (lf 52232641372183) (lf 8412616119798322495546) (lf 52232641372183) (lf 52232641372183)) (node (lf 9224480056518695862450) (lf 7305604284502109274124) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12684861581) (lf 954870333855924252) (lf 12684861581) (lf 12684861581)) (node (lf 103916399665325) (lf 9150287705672744402968) (lf 103916399665325) (lf 103916399665325)) (node (lf 12913288357382309134366) (lf 1112496869227397128) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 1139548161054703804) (lf 8707556838504631844884) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 108864805060676) (lf 4630585349)) (node (lf 6912532515) (lf 1080958477897957420) (lf 6912532515) (lf 6912532515)) (node (lf 1646665) (lf 1008916278163341340) (lf 1646665) (lf 1646665)) (node (lf 16712081637) (lf 16577511494) (lf 16712081637) (lf 16712081637))) (node (node (lf 13892706439) (lf 3391829) (lf 13892706439) (lf 13892706439)) (node (lf 131403384938639) (lf 954868683447631936) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448519) (lf 7379481350381815316524) (lf 14027448519) (lf 14027448519)) (node (lf 61030076833839) (lf 84671522357256) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10268893333) (lf 105562444947520) (lf 10268893333) (lf 10268893333)) (node (lf 12953526453) (lf 131956429316208) (lf 12953526453) (lf 12953526453)) (node (lf 15101255881) (lf 9298113881832055013440) (lf 15101255881) (lf 15101255881)) (node (lf 16980549861) (lf 7305757406889440149516) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671546511) (lf 774706006654812190) (lf 10671546511) (lf 10671546511)) (node (lf 9298023808194401697964) (lf 8412526029114077249560) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101321425) (lf 12013633548) (lf 15101321425) (lf 15101321425)) (node (lf 1148553160883421374) (lf 9933160468) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13221798021) (lf 3326251) (lf 130856782774366) (lf 13221798021)) (node (lf 10920724715757726105608) (lf 963865987097739310) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13490512009) (lf 9298194926834138529820) (lf 13490512009) (lf 13490512009)) (node (lf 1925227) (lf 16577839214) (lf 1925227) (lf 1925227))) (node (node (lf 1812127763) (lf 3277151) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 1144019867797536832) (lf 1466515) (lf 1466515)) (node (lf 14027448521) (lf 1008916279237083180) (lf 14027448521) (lf 14027448521)) (node (lf 9372026984762366017742) (lf 130851011411976) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 50031738740763) (lf 954846693215076376) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001528610971) (lf 1135032463510175844) (lf 138001528610971) (lf 138001528610971)) (node (lf 1008923978503880856) (lf 1144037464077221960) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 13872528070710259515448) (lf 7231817309306648477710) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1843359) (lf 1026927928028200990) (lf 1843359) (lf 1843359)) (node (lf 17114341567) (lf 9298194924635115274264) (lf 17114341567) (lf 17114341567)) (node (lf 64328208785445) (lf 16577052686) (lf 64328208785445) (lf 64328208785445)) (node (lf 3195139) (lf 107762474844186) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 3195197) (lf 8781713136357328388164) (lf 7305658333200028598407)) (node (lf 7181131823) (lf 900827139937992756) (lf 7181131823) (lf 7181131823)) (node (lf 1679555) (lf 8486340030305348829214) (lf 1679555) (lf 1679555)) (node (lf 62129722712165) (lf 999907975236206643) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 83418980732527781374738436) (lf 3244397) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424759972) (lf 1144024265844047944) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698602707) (lf 7379535397975390371892) (lf 14698602707) (lf 14698602707)) (node (lf 958563) (lf 8781650052977196253192) (lf 958563) (lf 958563))) (node (node (lf 33537051025421) (lf 1144021517937393688) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860061) (lf 1135043454868357240) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846119067) (lf 9298276037806919712880) (lf 16846119067) (lf 16846119067)) (node (lf 17114816731) (lf 7305793436785970806798) (lf 17114816731) (lf 17114816731))) (node (node (lf 11208532131) (lf 900827139132686376) (lf 11208532131) (lf 11208532131)) (node (lf 581699) (lf 9297915703657241051164) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 936830091722645524) (lf 16443547813) (lf 16443547813)) (node (lf 3326217) (lf 8191246166121964421146) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p38787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x449c8a48b4b0456449c8988775140e2b1c3ea8b3d06761d348ac8a830e861e843ce836b07461a645538b3507921c948a75159870244da89cc3eb0a4e16c2893c22b22b2281c893836b227245841cc915ca2c7047408d8b2103a627628b0cb4b0f862d128aed15d22b5457e04c9146a2bb02645538273228e29828adcb3d0f9e2d128acd127051600ac00c83b3075a08b450380190052042c4d18963150603cc10591578136025c7c881811e1545163ab87a70eea45128aac73f0f41449e0f39126a2a72cf43e48b4aa24f449c55389a306f6454c19f83f907b609cc53051539346281c145802b005200641168a830216082c7945151877628d28a7c3f111161fbc4918760a29b04dc8a5ca3912510c1616c8304a2931f2c56351478daa0b1a893c09b1faf0b6c8934f298136025c7d38fd702f23ca28a2c6f50f75450e04b802b00320aa43518232a2830b6419f8300a27f1a74157513d8d321e7a89dc3b7146944e6541913786761d341688729041644d63b082e7226743f44905131968a1f44563512f8e2a1e720e9c3eb03a53e560c08f94a25b1d0c3d0512b8eea1e82894c925104d449e1ec8360a24b03b4102830283a7026c04c812303a5232646488f5922623d2891d10b026544764988824a237208c09949158fee24543845117a1f6208a885c82521fb24c443150ad8f021ef2811c7f710da0c326d1c93311dd2dfe0998b0f861a43244114b038e320c9a164c33905912b9e530827314692a1e0108019222d29be5908b39084e2b9a534c621064d221e44383f094cb11bc8884a5f8882368a52dc4411da9290e236910c94731fcc41541d38b5a074a512c2db2159288616d87570f021c7a4f7c11d026d228e18c871e90a7214c106820b150d214e51c820f144920a616c82fe86070b6418147f186720474164c26110a21fc44148136845743f4885911b0456449437c86fb08da18fc319876309d600842468439090a0064016841f059200842468439090a0064016841f15ce228c4f7844910a527be53086c11671228e8288443208d214e50e8b6d16c2020c4be85490aa62cc488e8b1c889714ec2d844498eea1e72164c4eb15ce2d1412e84430f22413a12ec791208908ae88d86f90df611b404b912704561d9c31f876305920ab4102825d09d6281a12ec4d3004200644f7823b1442025427585490aa6097442987f311462b9c224844b1486109c5a8840d161d290e592840d1605288604c8ead05723b7a4f7c4eb14c10b262428019005a107c010848d087200ac11889ef14ae27cc5348a651442083416480950a92154c52f8a5b084e103481149ef803200ac1188a4305ca27ba521c019005608c4242802d083e02641728a3914863d9415c901a94870b941078a2505b20c0c5218ed50bba3b72521c0210032285e0a6809485cb025c5bf422ba24e446c37d846d09a6025c50b8b6715f21964537823b0456290c1728b7fa2460e8614782911e710b965378a43013600ac00c822d05b20b941398ab306c243d485583d916fe2e0c3e38ad685cb290c5379129135e0e84172512985b2290c5378177225244ac56b839905c944ae5bf809b07de1f1c1e18b83215b1e04856512994de0e8c172c273156508ae04b82af055a0dac102822b15220b44196825f109e214c3f687f310c6228c17382e508921cbc39a842716fe2c5c59583bb0a7a26bc0798974a24f446c319912589d62d02891c0972243406414b8f26a23f0ab41d48232a233008400c910f22314476213840d207d43f687e910b0df2446e8878099012e008400c911981b2445e2378094a22b025406c5113884e3b9a887c099012e054406c510b80420064885910f2223054404a510f891a121404c809701b244362e084eca217026404b846f220d442647789331045441e23680d8a20b083412d510391de24cc4265101852e43fe3338690a1fb026416350fb9266230a768c7750f753a8e7518e9f08823a82164c0971d320a5c76842c7858e0c7c16450f983fe094a410c90d104143de0dd81b702e60b6c1b18713064d1e9e3d3870d0f4543d616d877b06cd43ce16d8360a1e30f2c1f9830d2192221a6c0d0c3114935fe6a48d750faa35e26a5cd4b1afe1f1c6c050ef87be1ef2876c52d086d23fe47f8893923a224a875c31f07f114963a98524a14f016485346d7924a21c221cc405087116863ac801f00321b5c24c877f0b421ef242bc92d10ad1f8e05088050fc6224c20950e98b1e439e40390e5921a2352871c3fd0bba104a870c3fd0bba012c209485d8496092437147e98fd2217286fc671093143760a2810aa1b7012c1fe84130436225c425c8e1109543662bb871ea1af0f9c1934859925e216286ac0b9216b42d442c50d38af61262868c6fb0d5523162908709118a433e4988916913724b444d50cd8cce1a3a865c30d10c24326499886ca18f187c21c50c590ae430e4968800a18301ac05c50bf87d61dd485750bd900242ee496880c8283050419350b9925a20ba85bc831216b24bc40750b3920623844044849900a247442450b189e21482857c7570b4a1ef2123c759048e0c9a856c3e506d142ae1f2878106c942a626780c2a14f128c20f50a58eae1b6c851c24f0c5142862e185e2a13f0cac168821107020b9a84ec7510ea635b284dc5c30c29426610f822700692f0e19583351785) (ReplayFast.packedGroup 6 0x1eec50388a296431dd48a74a77805a125c015822b0c8618dc2e7864d03c60b641d68a0f0eea1c7c8a78a078eea1254246897922721eea166c3e90daa091416641e38456281c32681e30e8644ac0f1822b05b20d043a182ff044a026c87a8a0f07f20f6c53b4ae78e2e1e8253bcae7154d281e11581e305b20d043a182ff0452089424b84850d561e9a0f1c22b03c619443268647091a12142768a0714ed2c1e3de8979158f0fa43714a07812e281a53bc019013643d4015823514ed078e5a0822b03c629bc1a38a4d22a529be5a08a6f158d2b6e31886e294ef121424b86ab154e2a0c59e8b35146a08441ba8689204129be3ea8b3c93d71cfc89e41e3845627ac529802b0032078c18f8a6f062209c4321823494df025c89f41e3a28a078a529c1510126159a3f7c3471499078e4f5822b141e1fbc0f1864f0acd1fbe014801902262d043f787a6941f283c5a049eb8e8227ac3d087a70eea294c5a081e7141d294e1158497091a121404b85510c9a191c27686ab140f281c1544a0b958e282c5a54a078132025c13680d893d7026c87a89eb140d29361ef83f894271d5c326863b0c8e173c38f831906361eec16186e294171f3459e4a07845612340168021140e2d042a885530a7610dc31d8aa71506268c4b18a6f06ee03cc7e04a078052006450049eb805200644f58a018292042a4f5c7410f421e9c3ba87ef93462a0c04d90f5005600645538b4b06ee1f2459e86990d3a08d459a8a3504223ca23d1c74d0e4e42c43b0913b11851c0e34c879c845728044f587a304561d340a981491416283c5038ac706761f5459e8a130fde1c0c39087270e522c1c54181d90a7a0c0c4ec8b21040a0f3408f8a2b84b6248e18690c910991fbe19d874d01361d8449187ef03c2076444589a313b20f341f8836b06e243d45534a1d8e860c0a509c099047208f411d8b3922ce298236bc1b3061a1b5c4204a0fa2922d2a505c1ed0f4528064f587a3045607b4898486b87ca456a3fac7f510d527ee16882e893ef110c22385c11f8d27ae0f787a293bb109c29149798eae1dd43dc4853963a1f2c55f47a384562d143d1885312f21f2c3e181f315b526d604d80971d66060474a497992f20cf43a68a1d170e1f443918adf136a152c29b8aff1662020c08e914d0ec126d60f58b1d170e16244da49d3a29604d24bcc9790f8625f24e3c7270ec1251e16c83ad067e1d0c1804853968a07cc3d18b4504561d344a387d50f960cdc5bc8a1d12fa271c58e854b0a6e2bfc5988083023a214c09b49c7866e1c9c4e389d3027204dc07a811b136a075c4f549d38e9a274a4e3c5c10132025c04080d8928f251c5a287a304561d3456f895713f60cf44e38abf13e6277404191631576208c0ef853f0fee273456189d71186165c85849dd8e4e0cf43a689dc93e7026c04b80f51376068c4cc49dd8272274e41587f312521d824ddc0f501f226ea4e3c7c915a60cf43a6854b0a6e2aec5618083023a274c09b4947968a1e8c115874d01da251c56f895713f61f2419e8ad3138e152c29b8abb1586020c08e813513a7208c41587f70fe6230c49487610e021c942918acb084e45824e3c029003226fa4a3cb450f4608ac01480190faa1f2c19b8b79143a25f44a389bf83d204324a3c0ed0e9a152c29b8aff1662020c08e813510a7208c41587f70fe6230c49487610e021c942918b61084e18ac5b647a384562d145ba87a30b7a1dd43ab90ef0f7a0f1c1f283eb07d2214c4df894712ae1f544b849bf93f61f54509494782360cf44a3873f0f3a1a8c4df87d5155e446453549bf9536294c1398a2a937726641dc8a7a928f1d344dd87d51536294c4a38aca93771d345578a6b16aa251e169823b0e4a21b2429c9cd0faa278a3d1c7750eae00ac01480190b7a43bc3de87b9078e0f941f583e90d661b3c8ae8853229e1e8c3a1873f137627344e589d3138e04444ee823306da03e48ac820f137e3e9c1dd869d14ed214e3a6894712ae253c4af896d067608ec3938761123e248c3fb87ef11de222c84d83f112d20dac34c87a68f474574359874d0052006419e811b229e1d0c39f81110f4627cc5008a0f141627dc07c82410b8604cc88486148f4700ac3a180190e7e08cc390833d149a214c3d181e914ef025c15683bc90a70b4439f87430e42026c04b869d0f36214c0d18a7701e6455a53bc33b0e9a263411d886c949b1d345268a7704760f44169886ca27724cc48f4b75a2762dd28a1c74d228544661398a3e96eb08ac88c8b750fa21f3c5694b7596ea1f5456d51678d9e0fa4166516381062aec2a5853f157e2b0c0f4811d026603d44cc51618c562b3a428c91310a144665a28099012e13ac88c515b8136454616d878106d121b6186886d0fee450e48f8760a27707cc5a249d7823a046c4eb5127812e0abc04b802b00321a6c11982a8968b08ac04b802b0032449c5038963146a0cec8b09163227644c48ad83df22be298411d8b45055e0aa41fc869b067e08ca5a2cb450e4644c43a6836b07520ebc1cd8a8313462a9c16880f307a2432c174513b946a45844b18a07005600a400c877522862b1c3ea8b3d0d3a1e8c3ce913b22a21cfc54189a3021608cc59a80f3041e455a8a1c3b10f4e1e843a19142a2c345845a587c922922cf41d891658d3a1e9a8aec741229f1bd43ce51278456)) (q (ReplayFast.packedGroup 6 0x18dc21c494b86420c44393875b0a6a13bc38787170f3a190c33e869d16c22924206909f0a1617a48928a96928316f43ad843f091a00843ba87bd12f20c8436784390a6a1c3c8a748a383c60f1c2a1875b045210fc11581d7091a00844af872703e6255c3e5897d0eea168c3de897906421b3c21c896d0a6a228c38789210f3a190c3f6867d12d223a420685c30bc1230e275910e878f08a411581d7078e078a451c74d0fba1dd43b087210e4a1c9c3ce869916151f763a689c716390f1e21f864d03de158a174c6f50b7a25e2114c22b03ae19340f180990e82153c0f9822912ae25d43e5897d0eea0b34435879d129e254c34e8273129508a60f180990456075c32687410a9607cc1148abb15f21f2c57f8775059a21ac3ce8a57153e1a741398a2e8453078c11581d70c9a14dc2e0864303be275c04c809701b202040f985bd04522cac56b8b590ea60cd409b88230fee230c477863716ce109c2e186130a4a1acc3d68979170508a619e8137104620ac3fb87f3118624a43a686370ec21c043928b5113ba2c920ebc1e30456125c24282e903e62b4c0eb854d0e822dc43e58b790eea1e843ce822907762a4435542298a9e25c40f98ad3217e278c4358aaf07921d043ba87a106d61e743ab854d16e20cf424b8485135605641e385bd0b821ef43ee831101e62a3450e83b704510f1e3a087750f3a1e843ab854f092e121401480190a1e2c8408541d785d22c4c0f181f315a6026c04b83c71146068c0eb81e506d60ee44f18971151a0cd408d873501f229ba451c3c70456078c24b8485005200640f2819d02221e9c16c83410e860bfc112822984521aaa1e3c2e913562c4c0f181f315a6026c45189cd12822abc16d90f50ef60e8c1b58369151a0f1c1958735111227ea4a0c1e305d22c4c45185c10b7a07cc56983c906e226d44b883350fba05640ef89e28fbb0b4c4a0809b01323e747cd8f51095a15ac26d88b103be1f744f188a5035a11ec099877310560d643f9887c936b2c4c451848d090a026c01680210032155c2a181db02a2107421b8af513c626d40ac89f71f2d2736014801902920432451c0f503de25c2174c1e303e60ba40f1822b092e1234242802d0042006445189cd217e2b7c3e48ad70ca218ec2a685410c8e2aec21b841d159e1b7c55f8ac31596109c35c840d20e1228e17481e30456125c24a848d090a0264016802b0052008400c81a513e62b5c328863b0a9a15043238abb086e10745678abf1586228c565842715be16e4206859720d927ce17481e30456125c242874d0f922b7c3ba89f30e82153c3d0879d12ae0dac19e85bd142618c456586ab0e4a0edc1dd876114f6266449080f30fda218c4fd49f38eea1d5c24b8495090a00b40148abf13e62b0c280811f141616543d1833114f61d0c3d0879d16430edc35582d90bd717ac38f4a0b957e27cc56184f1005a00a424a85010e4e1d743a68a13141618c431e874315962aec2b18a7b081a0cc43b089210fda22fc28580fb03ca26624f9c7270eea1d5c3a6853f0a86168c55d89570f7a25e4509833d0642187c31887610a6a2b2c49084ef081a1fb445f850b01da27ca18bd13313f50ba60f1822b0faa0ba418b4b0787761aaa174c2e9152318c454842e985d218f4548c5bd14271dd43ab8497091a2c1a174c497092a123404c802d005600a401088a30c762be417490ed0c3e25e2174c86b15660f241698485003200b420f877514261c3c39087410e862a441b682e90eae168c3de83210a690ba61958b170ac60ba4444c8630fda22241f842e986560ba407d81e5135d284e5ac8775092e1214509854f0a6e25d43d0879d16560cd408e836b0d560edc1dd8a91135e2a9e39980f314df448c4fd4a1396b21dd424a802d00522c5c20685bd141614042a18b17092e121401480190f421e7435583b7077604445488fb301f626ba505c7750eae1ef44bc83190c361c7a451c7750ca61cdc2a685410a02284a18bc7cd0faa078c1158497091a1214016802100322e0c328863b0ab215342a08647083e2bfc21c86df16da25f458e8b3116c21d442e1873109e2109c08e840d0a4641c446186ed0fee239c2f041e3862e078c505848d04560c5c0f18a6f0eaa1cdc31d802d092e00ac32385cf0132228c37183e90e15078e11581e30c8e0c5c5538adba2a62d02553c497091a02643ab83df1da21c2c56d4a35891a1214172c46d09d9078e0f18317090a125c1d886ab00320eb4015823505ca28d253bc2d10649294e16983d302b2294a192c7290649294e3a6833d02361b5a507c52d0b61281e0a881f48e071cfc381470b848a0b0a18bc22b0c9a193c18b87410ace07b418b87410456193432785670e161be4887470b8456193418b8741141e1c2c3a181e30e421c343dd864f0ace0dac5078a5307ca2a9c169831f069a09c41028b4115060c963a6833122690c5e0168497005608ac32186370b9e19341928317068e281c50743258456193c32683250eae1d6c50781ed0ac90c96010848d0456193c31b84390c8619340f184950056006453b8b21141e0ec411a8b3904e20c940f681dd0ace15942da84f90a692ce62428643003200b4327841f0c9a2ce259ec5650aba053428d4b39876600a400c81510216159c2b284f90a352c860168497005608ac32186370b9e281e59088a38eea) (q (ReplayFast.packedGroup 6 0x245c3844a9f82ce003c1444a9b804a08c2421c8e510852a5e2c688fd91a222ca40ec8fd125e22ca045c92f10390226045800101112a462368566951b040440fc91d103d29ee06e8166918f24944634a61848a0b121b1c2db06c5295e24c8a498cf219dc38f4a2f8806014c234841e943b284c84284b92101284e25784ad211522fe88e88be941700c424c49f7825204324f9c7b70b69278e4c281dd133527763bd836293af102438f487f925e21fa4e8c2e1043927361a383f89397140c2c84881921a2202405c8851015271e0bf80a291a324bc46849c38806128c02c8601083d26d601c89b4937700e405049b588e625d24d7c75b0eae16e24d5c48108fa26863ad87570b5d214e0bc88528ecb1d9438f49998072021a4cac297014520d64868834931b01cc2298438930f0b0c3744981840a0ab24bec61f0dbd25d64ad80a092e305244b6c515021925a649f88d692bf0b7c16e803492b742cc348490391c2240c34849578c3e114421c47f1808a1fc2014c029003612940574953929e099c193494f84de052c04a41bf837e070c193494b847a426a4a1c041014a42cc347493f91c2240a49ec4a3015d16de02f84208b6716dc24485b28f7b122c24985b08d9b1b4c366849886c31d5c1f290ac85ff1d5c3de422385b60e7c18082ff06c2016c11180e5006924ee02984690841041616c810506860c02431c2db10c522be457847a92731f7445948a3808a2246050886b89ae219640588851175218e1f18360905f0d2c526482b8142201404387fd923a1ff2413c92f11f90d66326856481670b4c0ac835880d30b4c1ac40678aea06ac0b1402d80d21254033848d01363fac04c8f79005a06ac83085b110c601a404b8f3d01363fac0c080b3087e02647bc802d035641841ff88a2805b01a4033809b1fd6025c79e809910560b1c0168865104e06042b8809f130220040ce892d1f7e20bc429c0dd02c5209e034882b00ce026c7f58e63207a0d544e583e106c10fce0e980a080d302647bc8e6501363fac04b8f3d1cc206040ef81ef03e607a44a18999130224ec08d8335079a06ac1f99061111616fc49280d910e2209c040830d025e01a40fd80dd0082005404f90c30fb51f7649788908167019c04c8f7901363fac24a8485012e0064010848d01660b1c01689a30356078483085b50f6e457c16184ed048a4452059c06701323de404d8feb012e3cf424a848d105606ac83085b510d602cc0f0894a8167019c246849501363fac04c8f79105606ac83085b510d6025c79e894b03ce1f7404c8f7901363fac0d38e65012e3cf473082b50166253c1aa903d033a3efc0208939013e36044294939927e24f449c494f92a624f454d485382be214a4a5c93b131a2654059827f04e6057c23d8d81014524f619a90f090cb025c4328f3c91471254033848d0b62147404c8f79012e3cf425b806b085a22744978803013e21960228865209120ae03380991ef2025c79e893d13860ae4833802d1296412402288a301ae117482d9053096201ac05b880f125e200c415809e914710fc04c8f79092e025c24680d91dc213a422a88a2929702647bc89c30572419c49e8469087e02647bc8497012e123406c8ee109d21134451c0630dc6414c30684b71145219604b8f3d007211a4770402d80ce025c79e8485005a00644e8894b20b6253c824841d0a2a21940208fbe929f00b4010848d0882431c829486581363fac04b8f3d090a00b400c88649297121424689418df213b2432c41d030214547df857101ba027c406c1630fef42e440047f1813e10440e9c80b110a2262033c09b1fd6025c79e8181034a02647bc8e651cc207740ea81d91286266419a87f7125e203c03384bd0962419c82d87f110ca26340e982b5134204748784067816e02ec034806721e11fde04d8feb012e3cf44018831013e000c3fb47f183b207540d280991ef2125c01680190042123415983e7058608e4127824512823b8406b809520b610fc25880bb101a205c49688851162228426c86eb0dbe074c21e905307fe01ac216882b12861fc44c3494181323de404d8feb012e3cf401c8063016a203c477c92f1006230e0c0809e914710bc05b8879913e24744084865892e123437c86e490c714b4829485384fe11ea415c09b1fd6025c0c08f3c8fef15c40b147f391b624b445847eda17a02da3eec1e914c10f1e26980d8859b2494432422981f227ea0f1c93310f1075e1158099012e078c0eb864d045216f42e081f303de0364040809315f20f1c55d895b0c861d343e5833702362bb457f8137059a25e4367882314ae1acc57887f7048223bc84d470b87ce0b0a1e3cabb15f227443e590bf15fd08a6114822b03ae19340f18643078e2c5c5ac840d00321214016843f083a07a458b89af139a1c2c0f780f512e91c2e04d80971e2213be0c08f96878f075c0f183c7067a0cdc0f988c312ad0f1e0f181f311460f1c114843f03ae078c115848d004216f43858abf129e1c9c3ad874d0c862b2c2068761124224a43f687f3117e23a44158637159e170c2f0867d0f4e26ec099850b022e13bc29a470b83c617042de83c70452075c11587cb1282214c3ee89210fda218c45f88e912961c2c3218b608e171c9c24b848d0132103431b8b6d0b86178433e86fd0e161ba24a5c7cb087e1234010894b129f) (ReplayFast.packedGroup 6 0x3ca41804115885e21e4860410f822a006c08751c593762bb44cc51c38372030a8e0c57d0e3d46fe03280391002201444d87fd112610bc5928413082246f62e1823d0c2a1cc447888bd0bc546ee0dc9138a3730f8447451b7830e14243f851b5901e204456f91b38fba1ff48bad175137525c602e8970a3630a3c8d7c9bb235b200485d918ea35713ec8d4c5790e3d469e56f80a48017202440087e92176002a8d2c4a108a6181c85651a38bf242b28d0c5090821467e3ed919aa33b17e4233890ca3372004052519988a2107a8cbc05f0c0e108a8cac039231e42f405245f783aa030a2f5c5f70bd5464e1f487baa323116c48948a78bc62384453518f897a2e1a47ac47d09161aaa437c8f510dd463602e85f923171454211518988ce107a8c3c83508f546161fe806508861fac44c8410a30719c437a86aaa30313342da517f8cea19cc8bec50d0a261c7a0a7c57102cd05060a78140a2f7202c04f51799136223a8bbc531024d45d60228443164a45ce1068412a2b3014c28a9158a2e31d043d0516f8fd20a128b6c0dd02fa058a8b5d0bb016d45a641a8813016d459e05e90b50509458e3418590a2c307e4142515f8c3e10d28aec88f0ae221c28adc5d108a22432869c4cb21a54566234841ca2af01cc01a51538a5a10d28a7c80f0171452633381f90fd622ba8a2c66710e9422e8458412a27f226c216513d888610422f7c28510be22ba100c2010bdd44ee46d88f0a273063c87851358b7a16c2899c2b9050944c637485b30c1a44ae28e8432a24b15ac457511d8566030a0ffc1ff006905962b88164a233061c02080a4a22b01742114609831e28722fac5f50c121c7a887c509082942ae02d90aaa21315ac43851038ae229ea87bc60d0f521b0a878c0e502dd43be01c809ea1db199c43850cf898e432630f86e2a18f15d440650c380c602da858c13b028e0c9a2f7c5ef2137186c2e74b8780c62dc615c80b89697018c05c4b31899201e40614a1d81ca0432509c26d012927ce3c083e506c527760d58067001202da4abc02f0215254e22d8438929f187c21c494b80f2221249bc063100224ce85d80b8801702e40058284926300e45b8492f809e254a36cc09b21ed168636c85a08fc701143f1480d80822032496c4ab169524962558b30923b0ff45c3491b809e253a48cc4cb13e5245e3a8894a9227131487649078ea2426a30bc7510c2d18663a886188c271d4430946158ea21852208c3fd082110561fe8414881f0ff4207441387fa104a290c7530a4123ae3a990b08ebf1d343af47618e9a1d82291c7530a4510ce1ff843288570ffc215443187fe10c2217c3ff085d0bb616882ec85cf0b4417342eb85a20baa216c3ff085923a616d89dc91cb2874446c4ab14252216263895690ab223442a482d911a20b240dc92510351fae44287ea90bf221442f4839910a20e240bc885102d21d649788748fbf24bc3ef4847925e211a465c8e51195230647288c0907b239441e48e1922623aa46dc931122d1f9649887e4917b24c447440e19266038241fc933107d22b647089369107238444147e1923a1f8244fc91d113d13de49684f690e324b443847db925a1f6a455c92d120d22a649688da8e13246c38448a792321c2227bc8bd09ed11ee455847a914b22a423d4875914e11ea439c8ad08f521c6452847a861b21d4186486f90e60c3240dc87106192066437830c81c3206407047e59036038200ac7e500291f7e3ef80148fd71fac00a47e78fce00523f0c7e100291f6e3ed8014a18312dc86050ad80a6107a49dc403127524f604b893c9da31d5c76845b7880616da854c75721dd05c604d817082db026c0b64173813605ca0bac09b02e910f6202843c886b101421a50a7813242a2061c09901851ee63ab87b897870cdc5e1436985b60da21b3c2db06cd1f063ab87c08f771d5c3dd416f813605ba280c4070a0102be04b80ae883b100c20e47bf8eae1efa180c2d90601428e3ac90a28c531d64314509f8e66427a21dc405087510de20284368b9f10242e7441b8806106a211c403084510862018420883f100c20f420385ba080a29ac75b0a6942763a6909c921b100c853490b9216237e48688de901b05e406e880d014942ae193814705e6042a845c7dd0ff541ae2638498a0431314507490f91c2243a7cec5ed0bfa1c7a4a1c667052e250a7a8c7ad0d8d200e49788029e53016c1184d8180d60ffc3fd880f113a021404380b7017210b408e83d704762dc25c3c045053a17743f1480390062e0a5bac06f16e92e0e14b80a096f3183432b4b7580e20c9a5b8c999010a28ae19c8a2a96db174434a4b67a206096a5b0c8ff0d1d2d462818b44968311040228b4109b12d2e01c8b4a8fff22143ff4b4b96822cc25a2c51d0252157a5a0c8b316732b7c04f4b31888a1362595c7970b1d2c960328998964311b42b24b1d861a1c24867886e846f09ac193422f846e007411741c983920c9a58bc00f02cd287650e84b3096a4242589c26f064d21de186888d10ed20c64978830961700bc0884aff8cba196c2e3862895f31cdc3cf4af580a209b411b4af18806126c20e4aed8ff62b7e497880295af16ec2764ad38806017c20f4acf8f2241aa561c2db2155235646a890d11292afe3bf82fe86cb0b6c1b24abb8c0208ca479c92511e52abe27c871e922f)))) (q (q (ReplayFast.packedGroup 6 0x30166038c050d0e30223afc7290ebd4cbe02283f308214cb625584d8a65712c47b7532989261224993c7590eae1b7a992c06b00c63b5a991c063010d4c8614d8f26a63f016c085531d81c6042a3f1c3fd0fc512562478495063a01fc4af4067a3d242dc033531b96ea025298cc80101414c5e33084af10e11fb603187ec8b3f069428e859ea62b06942d85313830e198c988d0e70b1946868d088b2a61f15c42c7530d8ad612b443a530b8a7610da984c06b085d4a2e56f90bb2516027a983c7ad0b39256e4ad80a4a60b01ac21653038af606f42d85301a20604041bc8590a5ff1e5c2c8516d8ae245b297ec4470c054bee20892f991aa1632432c86509b524c601c8063169602dc4cc808507ae046c11d89308297052c178810aa517000405b48198cce0a22332c3a3021d198e020928a8353019421641a7807e0ff42b888b3116222d43ee887521761ff420886630cca02dc04280870a0e141446d81a703520ce411d8818a5ef24e420852f583024bce022809ea5e30ff40228509030e027c4008805100e21c444990e522c61052977c67d05594bb62b59296a5d7117404a8549086d4ba6175910b02694b9e11e825e8d6318fc11846a98d52120c3584701823a0cbc0998823104a43ec87e85210e0227ea972c57b02e14b8e01a895f04920c9a970c11b026d435e38c8713049e435a96fc7770ef2126290dc05d089e486a96ec017004a08d296dc44109ad4b661fe84470fc54b5e39487608ee31dc403452d587d21b5476852d38d9e1efa968c6cd0f754b3e24d90aca59b046c965c0f902654b2641f8822a58f12b426a87f38fe61662962c4b109b24a2405c52c38ce21ab2960c77505fd4afe37d92bd893a13b295dc56b0b1d49be0d5857524de02da5b3c80515be224c8718b6708254ae602192b7853a0282955d28112494a3681a928d25563b4a95ac6f109a94ace85e9250a5630a2c05252af80d602da955d275255640ca956c65f0f121ab2955c43f254a00fc1fe84130822180c94e929900ca021404392ab11364aa2955c339085e10b408e81331046368c87d891711d615ac8e552a99162135a953c2b9101e4302952c7dd253923ce47988c703fb1854383852083f707e40fe81fb109d2d9e03287fb113a0214043842f06722d9a951c7fd13ed44ee89d8916918b01942b588c4a5430b9c12d929f90a2219a922d24521e1213e12d884f0bc54a7645984d6a537124c355484f917a213a94cd28309ad050e0a98143064d056e42c8adf0cce0a5c43a80a30142056c0028288a52f11ec872858aa52b063c0de90f0a5271d5432a51df8d621aac3bb91dea3b315ec8ec519f851e07e48cf52918fc22012947c5f923054a362339030a517061c04f527f837215ec93f516ba2d622c2944c81711754a1e43888b0a50b03742b89148a5071ffc45d47e58fbe1f9440c421783f2085a940c89f116949fe26685b0a4fb209c347527b80721a3c85980a0a4f3219405052778ae221d293ac4ab206546060e2918094af101452b527380460252938c6710dc949be40b88aea30f461c0b3526d8ef60d92935c05508ce486a8e5c4b5239549a63ff8086a4cf15e42bb85f0a4cb01542519218a4c715e424c52618096177420a525f80d612dc05b525d913e229292dc531086d27de01f841113ee0212462c56f0ada00fc221842d010a047446249f78a0627da462c411082610b421785070b8623128d4d1a90931468e23591a2a433119c90c523d8a2a48f292cc51d086d295e2638a56a4af199c142520182e648040b7525584da08ca929c073080a1174489523980e648e23afc3310ebd494615c90c0a49f005c8c8524d88b6253a925c079232310148c852498a061042923c78107ca1eea922c3e302e5490e86a9132a3431f74301c049234117c62f886030e3d49062e4867922f948fe89990b5218148f6227841c802b20d400a523b84961734101523988be253a589c267162548de25c887086870d0c18051e1a3c2029291ac40d159948ce15f82c1064d48c62668498a45f12640b9878306c548b63fd8adf21dd48ae40580a0a453107420f85ed22f9489e170821aa44b18042db5223885e10c42598520a44301d403b83268397017c240857f0afa17d421141c9839607225b3c23d16ce245a90fc73d0ece20a290ec05d2437128490cc5150839485e0128232a42b408c4268260a427292486952118dca18ac374520fa16a02ea906c05b105147be20291eea417069405b4a1d829a287250bc04f142d482603e8326a40f149c2805205816e42f404f52038ce2434e04d90d2a4030f8c47451ff80c602128fed1e1013d47ee0228b82a3f3472c407494f898e253a8fbc5f9121947d63f487e6a3e7187c32b51f1894a0a9402b80aea3df19c483551ed83a6443a8f5c623087546de1fe91b6a34712848d151e9897606ac05d42218136039408582210069479e0858749021947961ed83f8a3c71474306843ca3c3074c20951df8ce61c7a8eec10b021a1d2441451db8d5a12643c485690b2147660de816ea3af03740bc8066a3ab10bc159860d0dc5474e3c4858aa3a30a3c899c66d03f244ca4e8c503081a274408751cf901622ba8e6c403094212628e5c66d10e9472612a808692db01744b64f2989423ca2864c671098e1bd486451c7805e08c25b8c4bd16e13ca63038ad290f3) (ReplayFast.packedGroup 6 0x51be0c9835b037605b2a36c1bd0af6064c0b7546b8ad64c4aa34c8d91016198aa33c6710dc55196306912b0b61518e0e99118a8c318a432b545f82820252a2ec0230219516e45984d4a8b311048705457a28a22caa2ac4bb05662d2aa29c4ad09ad5146296845b22bd513e03c924c93af101c4eb4941898625020cac195289b03944fb544b854a1abaa24c47109ad511e23389c2a73f4e7c492544588c224328a9c8d1104e163423c868ea1ef1314296915321ee16caa21c0791225510625786ef09b150fe231860115a550f629b8436a8770ffc2b584b310e150e62e8841aa31701748c552958af64a52a1bc059285550d623192bea8671304a18542b8942118ca15543188c250be2e092bea85b15ac2c8542b8bf2107a45bc58d095a439445b54298a06509e250844f284b17e420d51978942465aa11c05308a61072a10c60302654c162219304a83f14b42af541d897602daa0dc055015d49a69348898a83345a48b651b98ad648da373c3a523711b86373848b0dc1461e25280ae96bb0d54336918696b303940b641ff880a01f40ff4b558a5e16c259ac7bf06c20f7c1e14acb8e6627ea115c749020e0d0a0ebc1d703e62cd20ebc02d03ae2d741158acb0fa61f445aa864d16b1505e2a9810aa82b078c43054139f260604786541181060982a07cf2f281b0a5c81c540b87c20b0a3f3c84b0fcd502611d825aa80f1cbc4fd54058e520b9aa01c33f28031d0c41453ff87d21efa9fec3b70f4d4fee1f086e48fdb1fb48774b17808e4a1242bc85721720a1c1418479162d483e25e920f22651b1e25e86c6a7f322e426d52b7808a4adc0e992609093212410d53bf8ae24efc3fb80a2a45b00e4031922d010d0b2604182c8a34f203c01c91a6a7ef115c4a753f5961e04da9f9c3450601475625b91d4910305fc1aa80a5072a220440353f185fe1b7a9f7d1ad21dd45063a4810922814fb602193eb851e2242006c00d01714fa614b80a4a7cf224c45253e58d92242c2cc53e3902e238a06fc0df0236058a9f0c07900694f7e85d93dd91624ed29a7c4bb269d4f6602b93d8a7b7124437453d9854202ba9e6c065088a4f3449253bb80f222e49dd890f08f21b0a9ebc4c522a51b1e36380b8a7ab23f42c75377969608ec03180b70072021408d83d726ed4f4e2488034a50f4a1c26a41058e7a041254dc3df099a1efa40ac01715351b1e40a890f0d8d244642f891088b312fc22c93d180e610e2862c28f23a2431488c53cf8962018c26c93cda506021a9e5c445124a4a0c59253c980864f1e14780a0906f203c23bcadf0cc511d623a801108ee059c1aa88370fd20a220b3c3550306059a9e2c0e9036e05ba9e1c2f704594f0603c894ea77f06040b146058c0a17cc38f53bd90ca198a9ddc4c9117222c448788a90b3a16640d2851d018610f4159860d0d914ee60ef80c2a76f071429680c3087a16cc159860d0f521b229dac4ad09b541ee25784ad20f54a6e240929aa767014c21053b186620baa9d7c4af0c0624e495a53ad85a60f4c43b53ab847a185e2e18616a7530ec43d353a7895e1bbc26d53a583d247c2505c09b0afe0d745055399896e4e625a2c8050ffa200444d8065096a02145a2842c95a7126c56953a3895e1362453c6610cd6229a9d0c5fb094a0a948c151d580d642ec44d91d50171438e333829506aa11ec43988350fd2059c0078818878b012c87188970fd224fc2ee81f90522199c86d88190d260b841a9878907894e7e40e868ea73b00fc2238410a7370114208444d8936113420d5399913642ec0359305016e147498a539780ca10ba9cac411272723542c553918bf61aa28bdc58f22f623629c7d209271b1d9c0a18564a7174c440524913880a113c489538980f24e1e2028912a70b4c44051538388a22b4a965c32f259504e608f88ea826304e41848130a3d701f48f5520980f64822906c10f01ca1cf41a2920d02194e06251841ca6ff2774400537d897e130429a537b92561d829bcc44700c612c4400880521761ff405c80b7010e4d0c08d83d704764dde19c8b7ea6eb05fc4ee442380b2108a9b9c06309624dc694c8084a6df05342b3536988aa4da29b6c065088602129b5c4b508592c2e02d8b0b04694da6296855ca6cf02ac1575365a53e0baa45bc8b709ad4d8e435809ea0d7101483553618b862c729afc079099210da8afc4c722bd4d763b088bd1241282e5058172a6b7111c26b5359802e485a9abc05b02224d560178232a6a712dc98253518962135a9a7c1ab21854d3614c80a4a6971d043ce53498b4a4d1e1f587be998f1d3419e811b10350e36379903c870f17d402f842286f70e1c1c6837b19f93006600837106ee331a99dc0dd00824cec0b34cdd8c3e1b8c1618cd180f2254a600cc01198a0e0c6684cd79be20b8c70d4ccfa68e3374667836d19ad4d1e9a38cd106f2331a9a3c373070a3312192c2d106ee0c929a2c03f21164d0e223803f01094d0602280a0a67f12c405c51e980c601946f049dda17242ec25d89dc800747a4033880f0006469a99ec06300d63a828fec04523f904860908034a67720d440380a4a6434c84797500f853e0a748075339a0720a6480c533780c602d299ac7f50e113496027805501b102f603584b70179316e1c883771a49308e62d8c2306f230c2999c4b109b14cc626c804925ed)) (q (ReplayFast.packedGroup 6 0x1ea437454b1876a08ca509c05108de284aa57c571262d52b644b893f0d29525e2ee9496a957216492b54a985b20b7411954a7895612b482654a588de1972134c1770b19098e1348263064d528e39792e8a9371744a4d54a18de63cf2a4fc46f142d52760cb8172a93708c411982f7055d517e237945e827b04f40718126a933199c1489160a92f19845b050e38ae2060c871549587c20b12a3fc4c928fd524e76c84432095074616081d1214d524698b88b0a91f0a849e1423784ca08daa46c0e902e9522e88e88b0a1f3188487c548981ca065c98f5487a61a22ca8e3c01b238d521616c82dd0469520e02281811c1a520687380a49c1b15c40c0858e9bef008c0ba437b82ee0dec6fb81791c1951fe3ac875b00f210f2a3ec1b902e13fce0c581811fe54be628492f90c05074e05281d30821518ea318602a8f301140e7d27909b104fe03a81cf0a5e038c09f8126a46f1d6421e4e1188fa38428e0c4b5035144762ba887096170bdc585822f21b704a412a8088951b15ac33692368b27163c2c98471081a135a50ec2df05b605ca10cc44109b1053e0a782191bb10a0e220932c829f01141fe82d505ae2a3414580a110021f6c03088090fd20b4c0a78a1d037246ec141848922392a3610c8dd9019e2a347204d898afe4702546cd89151a174416782d505a2053c50e91bb0afe15f406586051b2e386422390da951b3904a3e8a8d0dd60114714814f143a062c94a9479013d51f654686eb1c822874a3e814f829e3812a3ec19d037246ec94a8b590902124c2b486af0f120e8c72493b5116623440a4858b0a06043aa3ccadf1c9251de45993b4951b4a6c0a78a8d1c0a46ec6f75405a1ca4aeaa01c77b22594efe432809ea763007c019822ca7031334061536985de08ba414c74710514d163ad8123064d4a4e3ac92929ea312e47a84da9808a11046d4932ca67750ec4584939882624e4a2950db851e436a98cc7890d514c2617b822e91030a4c44052e9865e4ba28cfc043233d49be25d926ea453119c9145185807e461259ac9791669483e15c920e980306049df437b86f63002982c44726894bae03992eaa5af05e499d52cd865e4b3295ac4af25694abe25b930482cf15c40b34475802611d2954c7250ec1271e2dd936889ef0a7c4e3414b809e052a24ac31b0929038616b80e08803100427b510f8092443a91ec3312809486625b9308a40f1ca49d8514180ba4862881c33125ad1dc61ea8770a16315dc9034e8180ba48f273fc17d22052d865b084129cdf13340e883e9018539ae1d591409c470eb4a014e1380b24e02211c4a30845080633b82009c23122c3564dff8cda0a226fdcda909b121e643c822e9b5324e42094d9387b60b2a6c7c8fb0d25166e2b5859a848f06940ba4219848e035c10c4247848e28765468dee925f1adc05c42479c82086450e814f1c720b3c702822180e6117450b8405029a013c072818f23ce0884085891b105251bc1238531036e049a123c073123624bc123875b087527de3f088108433086472c804507fa0b5c16a8d9700c61f84408918e908b115425f942e84eb016c85842198432035c4fb4219829e2a344fb804507fa0b5c16a821900d612dc3ed87e12522200440880a121824abc0d28275087e110c6c98d8f22721704240894084eb0b541fe82d70fb6223c3f584110b0a09d4457421993ee130c02283fd05ae0b5423682191b42018c3ed88010142170495f82971d0108664fb846d129e36a454684c3008a0ff416b82cf05aa008c00b80610fb64a4442281770432482437c861f158e120c886421985aa0b4437c861f0ece194c32d85d104aa0d3413583410432042c6f44da98eb6457a6d2c18f03762d641ec81f493ef053c7208da5143a27dc91c8e1093ef390450e8da5151a27dc91c8dfa943b12c402283fd05ae0b5403584410fb64aa24fbce4113ee2874030806b129e38e250ec4b1008a0ff416b82d50fb61f844008811143a02826d2ce411b52053c5468d8f1b4a364a6d4c4b1008a0ff416b82d500c61f6c458935a9b4b39044fb804507fa0b5c16a8da90fb6369498c4da980c201ac031894f1b41369625883fd05ae0b543f08811143b02e405b81a5227215a413a88a4829f060497a87f7029d27de6d489f7031606040c38177087e01141fe82d705aa36946ff939b0a064d4445987df00d651f4a3c804f143937fe21f82d705aa223c44987db116a01aca29947d28f2039422e8e6b28da39fa6d2cda913ee062c0c0818702ee10fc6ff8e131cde051402780e528f6042c28182f7265e0a3c71149f78302061c0bb843f008a0ff416b82d528ee1f6c40087f9111e22c4050841326a237fc7098da501ca27dc043805b041a388aa3bc06b00c6116c6d04da9887e0ff4a3b929125e62a34031880115be36946c790b91166514c0a78da9252a364aa3bd477087e0ff43f892f3151a140c40090b9029e51e4a3d947d88ba37eaa3dc04f028a1822a3cc45d1c21053e16b82d3029d51de1fe806b25230b5c16a804525224bca563cac70dbd51d64478412951b011416b82d10cc6142454653c380b64f0a8f6c04523da198a858c2f703fe42c498f4a8d830e2a34402547387fa1fc245dc4b107fa0b5c16a8063088e00fc26c87eb117524f602c893ca59f114c856446588ca4b3a9a1c065268551c62558445272d) (q (ReplayFast.packedGroup 6 0x1f743fe91752366104c20894e70e62141433455778302277277dc4bf1df5559619c8063169602dc11d9564aaeb1cdc3d0557381ca063c0b9557188b64cb236cc6d902dd55be23684c10b764afaab6c04503165204a0f556b905a04caa0fc79525754cb62de941e8d6b4cb42559471114e1ad4a73556982de05cc0dd836311d219d43534b798ba22de2ab3c04501422b7c4599350aa3319b4a8c4a0f8b7612fc507556582360f5c5bf55639ab21f4c69c556181ca4c660c7810a8b274c642c95307897a15d40d59306aabf0f7c372555d80e6527a99ac2df2669556e3ac87550cb554660229518aab30b6416e822caaaf46dc7d65555a1821aec90c551185b2544277dc45709d901de03b90f89de73bcc84384431df53bce22084471de5466e546818b233542ae0c790aaa98b1e4ca6255539cf6110c6d355518de652b2aa7c5dd11fd55362569478a997532c88c554b837a4082aa4c66129a5551e4dd818b280b50144035545897621c2a9ac4b92a69550e3c894c4aa83202c4dd553fa042071c904553d814212c4a9dc6f310c954e68728590887701cc21d5537838e16c2a9ac7910cc20ff42b591b9252e23ec206868ca2bb4574301468d8cc21bb434655338eae1b82a98c56b0b15473e2b891cea9235244a2054e585ee5392a97c6f309b9549e3c89526a157039485554e5a9ca4f0aa96c6ed0cc254aaa56c5dd295a4382a95c793030a256a8f9c45b23e5531637694c4aa530614052552793765496404893f2201548e2818608aa4312c40e745878b0e0292a8fc6610dde1a42a8ec6610dde1a3aa8dc6850825546625e95178572002e00580a09b1336240ba510989764422a8ac6ef0a064bde97b84d8aa2712b445154ed834a4082a50c19d05ee539242bc65d0cb6171c305417f86aa05fc42b919aa9271d3c3a886c29d7b142475e548985ee52223a5c76305fa145c3a551a982f2027a88ec6ef095e073a5b3c179223a466a585c60d0cb11f8e1aa8856850b2c2c82b94a1052e2c2c1429057294201141fe80a11002513c925905929d24152142cb0b20ae528414b8b0b20ae52841429015123a032ca494285a9420114050880511261ff45859057209620047238e43013a102c04c80cb29263b643f1905916ce0a1426782010966008c00b802720aa129c8d494631f6d1f8e7208e4529d90a16a508b0b20ae412c06594931db2019402280a1100a1ff440487e916ce11cc25990552a120acc142946303ee1f8aa82c14d14251f8e3f18fb6a5ff14242b592fe873b0f641ce88e8a9db198425a94e6a937159c28785348fc7016c04e87e3293626621a8c76706a1534e0c3879112b5533e2218b24a99b0ec40fa54bda97a0212a65c8051126443a99ac2d902213bfe99a82e68cd719ac2b98870961752840228b0b088e11040658ed71dba513c76f8eff052e1bbc9e5c865014149e61778350a37f12bca824b0ba942032c58591bf0dde1bcca67927920cd436e2b390db0cb949e69e5829724f14f2e379944f29a549e602280a10de61bbc5b3944f20a546fea5080cb16160a5c02280a115be22cc26e51bda4f24cb2585cb0b095212bc25584ad20c653b48274b0b9dba2c2c8de904f289e53328decb0b299a011445191bd254a104a8dec6b3237a20148df87fd041a2c928dec6b309ae46ce45988b5236646f2585c045013a4f2c83184af09b251e445988b505162b7c3ee87fd013e4e6c20985d12a26140c8db818b1f762c2c81c53cb8d664f2ca6554eda9da41729e5c4ab1b524cb49e59479041a46f2a89c3a12031544619f83269007200c45954cda99a418aa87d329135d528606394a0a23b12e488e550d8292542e0cd810aa943528479a5509899a0714061549b84aa526a8d4c149216246a428b82fd0221541e36a86db0ca9541633086c492d325a434a54978dde525a46ac60311aa540e2b8850902fa1632a80c19b0219516e8a2945aa943031ca5054ff951a22c2a7dc75b0eae16caa77c2f106a15286a50844729f1528679c94f9294212a425784ab095a3cec7998f3729db01e4a7754a1a9420ff4a768f3729f63cec26c83fd116622c43ee94af29fb180c78c92951e1953ee359803f09b222cc45888b50fba226c3fe944f273a104c4538f32a9f3032c74d4765864e08dc3b28654a9ef0524a7ac19d05ee043aa79c7970306163aa78c8cd105a5082453c065114d53be29681c50b7a16cc21e86db0185229e01f88a7010d254e264895291931d9c19348a7835210bc9a1811d119119a633488a6a9db15aca2b84d5895a1352a75c26708de2c4c9a28dcf8eaa15926e5cdcf1b9606fa47fc41311fe1a4aa74c6612371539e1fe889b118a21c2a47c1a105ee523ca72c02f263d538e33084b510e1538633084b510e9537e1ef87bea163143c85851a9949246a2a6ed48709a9536e5468fb8a9b31bbc82f54d79126535645a935aa9a712ac82954d18a4e1c7a3c1c78306cd533e3798ee0a99b1bc483254cba89e413a8dec065095600fc45988b1116a1f7444d87fd273a104c9cb91bd010d42c607390b0a99315ac8a248c991d6232448b54c780f214b421e4eff80f212bc25691911dfd53163308690a9871ec43c354c18ba2103aa5fc113005e08d2a5ec0f10fb552ee47085e299a3132466854b99b46450aa5bc7dd273952d639890a1a142241c6d188e6a967) (ReplayFast.packedGroup 6 0x5245c38d951b7e38ec4468cdd265e12acad08801100a2b7c44d87fd112622cc2099453114d36466c88d958dd61c6418c8e630de2396c33884c70c3e51449f84d919b3238ec22384ab1be24a943014b8785b20b7c02a950a95cf187c32d4089811e394c20c808915ce17446dc8dcb1b2a012c5c38d911b1a367466e8149100a2b7c44988b3082a140cab893b51b55372e6dc8ae70ba2111c01f8b87082636446dd8899101633726dcc5fb15cf2b9c02d837b04aa3664223803f279a38ec9e793e095cf2b9c6ca8447007e2e1c6dd888d237a5484aa68e211bae492c7124ae780962e1c5738d919b7e22340e791bd2a42337423984af095a20243f49161056638ec8648de51d1e07145984cdd911a02825c3c2d905be0154a86437b85ba0b6402d823284330b7416c8057054a08b2044c08f1ca608640448a5f06f6023c72982190112031c5c38dbf0bf6297c6c895d71bf92e1e52f8dbf111a37f2044c089018e2b9c1bdcd991cb612bc9d188b311621f7485d8b870c063752044c37b1b7e36446cc8e5b088e0b6425793a3039e22cc45a828b111a2b7c3ee87fd0bf6027c208822f04aa4f3c04480f51ba90dee6c8831b063201e426482c50bee2cc4a8481dd06f62b9e2238d9886f706e4573837b15be22cc26c93a3095a3a3a1bdc2db05b2028404f828b077a0dea573c1b907fa0c6c1878dd315ce372c6dc948b274508660478d911ca6337410c4d91807e01246c84219811e297c71d86b3011e3664255821911661f7420884130e6222d43fe88b111360ff403293cd28e206a49a18339114e245c11e851f11ee428451c8207297a04ca6fec045237a37f2aebc2d9051608bc12a8d99279a38eaaead44f0586433a66ec4c70ce20c6c18c86f519b94f866ed91d181320b7416f840527c1023e04780510196376c99a95d5088200dc028888d014220243f491d0abab2234ab3533581a236fa047c08f0196376a662c14526691fc619793f4811f394c068808f198a051499a850305be0b64085818f02ee1fc42208e1b1b7e38ec703804b013e494c92ac80113ba392a3f8c3fd0fe236ec6dc804b19af15c497d408f9ca603440478dbf19ae011444680a110121fa4ab3844123a3386c71d91d12472396a66bc2d915e933268db8df0811f394c0478cc585ba0b642fd9254811f034416c82a9198a026c61e8e3b0882386c7158df11b7e0a3c66b8cc9144e023a662c0d105520b6c16c8e1b1c56381c6df828f19ae0d54662518985b60b7c0c8816c8833106472950dd90024f1a20cc4a1083246226f5d119014637ac0bb90dca33312848cc55d388ce3ca28c4c5f9231146662fc9198aafb06f40ba44198832014c02c83c6883310640298d989d0712849474419883201746f844199ca601646df805f083222361478e1a8833574caea942508ce106418780530636017c138803701422b7c45984a100b2006400b87190e3a0b6c16f95d71d06223433886f5099e460c8e695cd055216041dd81b902d9223638d831b0c522234abe94989d071c6c2de9509038a16cc85294990dd61b5449293a31d05575e38d831b0e3a0c7429a853b2a12196432e86d10c51575618780530636017c138803701422b7c459844f2ba9574e21f830f00a60c6c02f8271006e028456f88b32ba657569af9427002e140c20c853b28d64e1c926865d1d1e1bac25784daaba7111471d55d18bf25262615c0991855573e96280012a41565601f9594ab9b12842fc86a695eb0a8c2fd8af4ab972a3c1b68ab0ab9311e42c855c786f22062ae2d1f51031570e04b840300b2257aae0c5151c254a2e459928b116156fe45893a6ab7b451440755bb85265462664c2e3051a3322adcc62d0ac52aee16e82d9157556de40487e923a156d656f87dd0ffe45d2738c503284937f68db8dfc9b3b297c6ce84451ce1297e2238a5eab67111c9b1c28f1145455e0209362987b0b7416f840522ad30ae0369586812330f41bc8c2a811f023c048895eab631bd43dd55af854e461a8cdc293233542ce14e92b921665472a4ec0e506ba5272ad6c29712e956ae00d8174928717444a155a985221a3aad3c5dd23d9569617a85ff045d568e02191bcab4300e422284b51121447601c911cab3f52bc458539f8cc24e7aacec6012b354e7e377939eab37017428a846708414636250918ca317181c250918aa78700e417b805b00ca2c9404282550252255e4ab93c2ab1f0a34336958e9e9f3d3c40255998f2244022b9c5730a41565e30084670cb956560328441116622c445a87dd11361ff42099471010e174430682550ca9564e22091b6ab234ad440e9542a933119c32b519f81ba467aa12c4a108ce50926fbc1f92932206415983531bee030aac5c28d2b15563e2b88355115e217c6ff558d81ca5272ac5c3551bfd56263c8868cab0f100c029895ea69b010c9a6548b8cda522a471c83911c53cae14882971e555616513820f147537fe0fc8dfe9093061417188490149560e40e951cab0303745ae54978096525a7a7c89308292b9e25784ad1e9d1c3e3878ae6aaff1d6c2b04f9583163e52abec6eb039d2c0e1f183688e271c4c581557b833a0bdc1de54bf85ee016ca5f4ff1831606047f85579876a0442a5fc4130822174428194bea5b712ac96d52e3a5c6093419354e789564d6c334c4ab008a22cc45888b515be))))) (q (q (q (ReplayFast.packedGroup 6 0x419c82d86ef0dfa419c7bc82c7057233ca424c48b0906124c2dc85b50a6e10723dac06b162d1e3624085d288ef11dc833925320a6468c83280531cc6399c3c683eb07d21ed490392291ef2128c79e82b9103d1e3692984772346014c2338e63005a399c3dd877f0efa21243c6814115fe1d9c98d484988061bf4270849b093111de92990532346419402984671cc600b473384cb0802174c24d84a308ee416c79e87b10f6e12ac40688012176226c424814128be4c6c012806100da1d9c7bc90c10b7a0acc2b38101082e45f436785ce9093399c731878d8626054498d44778936416c2518f3d09424194241848109962124908878d2b36227423b8fbe9093014c265925320a6398c73382b3103e3de403682c1057e517c0608b130a5e16e240fd0c1101e2b7c406c66325723efcace901c8f1b494c82984ab099611bc37286e90c66183406581510b7a3de42b2806b2255174e20192632451100624195e08203132c029846f0dca1b8c3d887b70c1a188430d8433028245f428e95b9084103fe929905281fb120424d85bf093a412407e8feb037a035cb078ee128c6110c810905281fb126c824849d20ca16fc7328e61052e03742b88509030e0104240847d22323d3c96b880d1002201440385d90bba174c0d2881f21ca16c407f81010b2214741bc832f0f1a100477f400fa0ca15ac020809d207a1e9ca868797223220244028807127e212c40f90e525fe1644824850308c22bc420d954d00be1744770901d056221241718ce3001e087404180fca14f0b0485356178afe15f47ce5615830e584e0688f3ca8371294153941a9993011c6645611918606049bf560f852e4192890c5b10b6615e48c951058476441267ec34128010e3e112921e86fb0e3c1be8cfc99771f2c3e68cba87430e848904d8386de0e241c08d089a9735346a58d831a9d5836377903aa93b403c797540d852650326a6c7a91a9943e63e5949c80ef099403b474b8bfe1d2a59cc26521f1088659c8220a3970ffc8e5524581ca491255dc05f1575436e39a90da998b013c66255a584d65692a87c4cb2a1d04f6037813c9d0b02247424d81896e36029dbc4c5276d44c6265913084eb067413a522f813648ba4e8c04b13a14f9625c93e4a77712e49dd513fa27e2002ab1d5631ab9582e40092f2ac13183437c86e2ac0f12ec81b56058a223e72b01c4a31d01580622781490a2a4cb2affc4810af210742e3841eabfb01740a485150c1157ee9259036a9ff0ff4a7f9452abf3018c15c933eabef0154304516b8962018c8b5935a822b1b9436f82b30c1a0452afad4ed016d57ce24085b0a37f1bbc8df55f187fe538aaf7c6f1207957b62209566abd7011422091bcabd3054450955e788d6270aaf2c0592331578e42081b2a507136494191feabc319e491455df91664e9aaeec66d263145ce01f87fd112645cc9915497888e525a9fcc93f27f1576e4cc860d04aa5262aecc885002e46629b8c4ab088a4dc2aebc2a50d55572656382c2ab43187c8f7957d8dbe2b1c55f554da15a014c2e8841d0d26140cae4551b89161a9a906c44323a935ae3c8903c96a301745a84d6988c625026b3c4571281350614b9516952348345484669807e12ac22183fd11662b7c3ee88750cd2546c0504d3f88824e6a69ecd3d1a7e35043e98d6a9a7f1f143e68d3e9a7b359c69e87c71ad1543614f906487870f841e150e9830e43a488c550b83164d32a58cfdf208606ac7b65339a96208c28c9c6d5232544be39f912f0c15403e8079338a97b061c88c8791280952aea4590449b0b360c6a58d519b0636126a6cd511a96360c6a64d518f921f343e28d509b0b1f4c6c24d838faa1f2c6c14d4d8f921f0c6a64d838fa2360aa4ec7c31a8d336e3e487cd19b53d3e0228f4f0149522e14e901096a311845a8541d835645b485b925ea7e3021c9f0d56523fd2d4628a8af09217204444f87fd101e1f7422192af27362d448ff46c392161b0a8d4c57f29391fde02088530fee46a29d1c03b2979474e28191d2a7034f8c2cc45c78b8e45f2999c28501b14c6602283fd0ae24c62985c80f113a22cc985531990e2200446142478ad2091a985d555266507360e685b4a5570524996529f830243ba90bc0390149481e0369380a35703cc903513b85ce4a7c12f50db865e03e41754f1b8ea2170c89d4299a0620a648084f0f97322f241bb8bbc9d1f3a3c6a287cd1af13a3e3ea87c91a91389602d82f704693886787817d1e3537f633985ce9bcb187c4a78653158e375e1a792089bab15449854dd3a956203a6e5c2972a3136e60289217012936ae031941c953f20e442f8a9e9b3b4aaca384d958286071c8d5902082b72b7c5c1800702b5364603c84c90871337641881629673013c59c4cc981ba07e43f0883302cd2ce616c82df028a4c62047c5fb011d10660cf91f0811310640448e3292a70b6416f8a00905712c45a5421982f22ce2053c57b05b60b7cabe408f85ba0b6405340899ca6023c0448cdd0dd620ac10c8dbf1b32111c2fd837b199120ae6cc82dd05b217ec4158dbf014f0a948f880a7046920ae2fd8255007e111c18d83191b220284997882b100a140c030806500c61ff471d8ddb08b649342648953058a18ec9dc90da9b230b7416c828b046a016c6644cdd9b3233746c84ae788b62b9a66ec447007e) (ReplayFast.packedGroup 6 0x3efca2988b315be1f7497a84112a463faa13cc0fd209211047328e610ad619a4a2940fd801e3efc07e8f790292017428a86091fd606ac92f880f15be09e494f8ee084f3003c7df91590942203483240fd81963b8422280fd2092514c0078fbf0292017428a86091fd622cc56f929e81fb032c770803900ca111426984b3050a19f49b884d7116622c445a8adf0fba226c3fe91b3082610442179175164a1cc4308860f0672213a007c44d1e7a03f4824800f00a6398c73382791fd611a40658f7901ae416c23d86631002226c31290610b7a494c2bd81bd20a601ac2e493b3083e11f4250930316aa16d428e853b086611dc3068b130ca6246437e45c984f23fac3129061037a003c07e904908d2014c7318e670d9620cc2e488490efa45f2419c0fd20921b2c20b82791fd61894830857b162e003a365c00f0c4a418413c8feb037a15ec2de80fd209211a40a88053083a159c23e864708ee16d2312c44d1e7a003c07e904901ae416c3318adf1166201c872880108d25854029856b28d64ed42c78503083a128483293a70d02419ca1d923920a509e60078cf3001e03f482480cb1ef211a42b8844d1e7a010423d86630fee200413c905307fe01ac419444d81a2003a045d1d7216e4d3a007d20b1dc203f4824808b0b82033c7bc806322ae414c06a8f3d030e198c40090bb2172484c365800f10a636ac7f5857b20c1003e2e0920b019e3de477081a504f23fac93f906128aa482c07e90490b82033c7bc8ee10d964c2c07e9049093617040678f7904f23fac2bf81a524fe418424980d51e7a3bec37584bf1cc6399c37b9065001e11348be862508721ba4011946f157d113607e904912861132365c49b1df612fc2018e63005a399c24c930b0cf219dc365917d25e210e2985d18f20cd49fe2bd9020a42711c42b4856b016e53b483051579dc203f4824808b0936482c2e080cf1ef2018c01d84031cc600b473383ff096e035479e8663100242ec05b81a510663fac8ab85690ad6418426085b5093213b43be92d124520f94ad55157a416022c2e080fd2092126c1ff80d51e7a198c40091570a062504a12906729c641928abd20b0116170407e9049019e3de41ff80d51e7a198c40084b710e2197c40390e5030e16443c483ff0936250483394e320ca1becae64833a17215c406e95828117482c770803b01fa412482d847b1066414c1ff844500ca022c830856b227e3cf470980c70a063de49b99351116622c446888752176163405c80ef04fa1f6a89fc18722ad022e770883320a6019482d8445241611ec04585bd24263de4063927f1e7a14740c3913f21dd484e905905b08f6022c2bd85bd1dc220cc829844524263cf40c390ef10022b7c9cc930b0996419a909d20b1dc203f482484031cc6399c2518e13121a0644289850d0ba224f4909828b20ce4e7c2fc9064906b16f42bd954a90673b844198f7900c6416c905847b011603f48248e63005a399c06c84a31c262434289850d106a22c485d80b90572419c669d61714ad20d62518e63005a399c8ce961720ca295c9d390669067482c82d847b01163b849c480c70372364403c90611e7a2cc4306818721de0acc41a447b895612c425690531ef24e24830408b9fd6482c770883320c2022c9c495b920a5022e419906101163fac82d920b1dc203f48248e63005a399c7bc847b20a60364486893d0ba20a2c66992d720cd334e9cf919d20c920ce7f5905b10663de4a0e847b20a520ce82d8feb02fa3b844199053088a455c471c0c71e7920ce9058ee11b224d7c03c860d0a3a20cc0d288e31661022e7f5905b24163b84045905308f63de49c48d91099201e4830860d0bee238e15980c71e7a4a7c41ac809121e03f4824946b0a064934a139067237e4192419d16d11c6166a23dd20b1dc2018c258941904f303f48248e631cce06940d590610b7a4e1c81093d7002e57fa045cfeb2bc23de4a0e90610b7a3fac770905b1ef2507483084ab00ca11141ff80dd02fa15c4905803b01fa412406c80ab03aa384c0cf8503207a09e428e9353113a23440458831260109e681e8feb01ba15c49058ee1007616cc561816706aa20cc41a8cd30fc209e423d55e1a0b612ac77095b980ca0ffc06e85710076031c79e929f100242e4ac1c7db10e2535e1408e7ea5ff128483252f1802e2bc296bc0590802128c26585d2a4c7560c9d3520b81fa119c824520780ca4dc2859c291226529ee26084ec8457177485940fd94f608ac83085091dc203f482d84ad0abb535c9ce40fd81fa035479e422b8aba08ac7a7c0d520b508ae11580ff888e03fc770422b8b2a29ec1158ee09b2b130445590bb0886414c2dd9389270e514495f8efb1ef2018483390650dd6198425e920b21ed29ee068855d81fa3cf2115c60311321ffc44790b9217601241fe8e651cc2031c7bc932300c647fc258933f016e04ac19c83d70476206c42081b30ae205f453d827f22b903f604e91b7087e03f47708f4f01ae416c07fc44101fd03f679e8e631cce46dc8f68443088e1744829905b097e170495f90650bba40740678f792256418407e93870a5a4f5c2768017004a01f430e86370c6608cc2ae856504560be46ca512b8ad612ec9784f4fa0c23cf477fc50928d533ce06b905a99c70a747a74b17a346100c01684990982132c26685bd20ca)) (q (ReplayFast.packedGroup 6 0x48ba07ec31f062209c2016c477001f10dc21f802d01fa41840078fbf01fe172221bc43708ef416c06a802c886f10dc824802d0946003c8a08fbe886f00b421b80c71ef110de016843701a23b8221bc00f1f7e03f483092951fd615c47328e611cc6399c0429053086e419428c86ef20ce132c23b451980c612c426c81a7834e4b1223bc4b107fa1bac23b88710cbe483223bc03f09620ff43fc888f273a104c453867f24b910de7338e63001e3efc07e9061005a12c40cd808520a64a547f583fd23e2506c80e903d2b1e419c26586710dea4754080c8b125b5021629684c5029216f4858845b232255c49eb85650a2e18743b3871f241215e4a9b402d81fa41840078e651cc23cf40169049008a021482d81010a32414c9298ee121de11dc28c843720a5146679e80fd20c2021482d802d2092003c7df92951fd6144602288c305fb2b7c17e4477a6f23de221bc0fd24964182218d25f25124b6a17ec8b325b5021607e9061098200b48248f3d001e3efc7318e670202021482985bb24a614b422a8ee1086e11dc4008149265a159428194731b2a12043b3953e810b03f483085bb0a223de479e8101005a4124022809f001e3efc07e9061027e42c440288930ffa200444d84c11e7a00b482480451cc6399cab7846d019a4194770806508862664042891d0826104412a8129203a174428193570abe2d1417982fd0a3a419c9198a492c1210c2288c0fd20c200b48248477100212dc26083fd001e3efc94a8feb0ae221c432f851120ca57c483386f901ae4834770451181fa55bc83044779e7a040401692f3209111360e081c704c5040607e9061001e3efc0c092951fd500b679e80fd20c2003c7df8e63005a399c201805d089a414c1ff84771ef212dc08084c10936118ca1f942b15e2107c80e90650a221464021829d1f3a15e496f8499055a197c52481f920ce0b1c89982b90fd217bc66188090b0d040622690531e7a11dc7bc905b0b363b848d1906508d6003c7df814501fa418494a8feb00d612dc1ff8e631cce14548a0959b101a16f440f84831002159c159889b295e18fc08090668b37003c7df80fd20c24a547f5818100d612dc7328e6100724a7c222922d1002201485d87fd2aca021223bd05301fa41840078fbf1cc6399c266847720b642c428a94252282566c7ce906509021744300901d053a032c0e285bd1dc216d49cf87b120cd11de0078b511f7d11360078fbf01fa580483042798ce2132c8e6427582ee24f207ec0fd20a6003c7df844d20b611dc7bc827504f23fac0d5859b1dc245ac312459b81a209d213cc00f1f7e039413a819b00aa11dc7bc844d20b612b407e905304f212040688ee100c6166c824935b088e22cc45a87dd2545166e0078e811f7d09e613a84771ef2113482d80fd20a6003c7df9139034a09e40688ee122d63a048244279801e3efc89c81a504ea11dc7bc844d20b603f482984a3209245ac1108ee084eb113482d80fd20a616540078fbf1cc600b47338f3d0cd205dc0c0818b1fd640f407291a928de0bfc13a901d04f2202456f87e911664ed42cd81a522721224249800f1f7e2d641a986eb051e37fc4be90668b37113482d84771ef209e456f88b328a610fc9da8801115242ec256856b01fa414c6d580bb0b361674770851d0d7a184421d4279805a398c0078fbf0cd206047f580e51cce03f4829818b207a51bc13a82788cd303f4829866911662b7c36546698cd2113482d84ad0ad603f4829800f1f7e4ed43458feb01ca1b2c40390e50b1a140ca3d8ee126b625c482446cba5e6027c05190ef2092010c770901d234a583a345c4771ef215ac07e905313ba200446792f301464a7c2c6858f20923b84281868b25fe508a334c4771ef2113482d84ad001e3efc0ce818f207a3fac0d589dd25162004a2992f301464d3421f90492a1a3ca480e4625ac06412223bc8e308ee032c7704477807211dc8328803089a416c07e905328a64e9c21f93c120cd11de0078fbf08ee412407e921b20a511de01c844d20b612b40078fbf07fa111c142935b114622cc1458adf0fba4c340a4929f21de4e74209865f1fd605dc0c585030ba246ec0dc903d021e12045ac83a30d5d1136226800f1f7e2d4482480fd20a6035c770803f01aa3cf40a4847720ca15ac25d8625118626ec7f5829f053a40f4a44901c8c4b0ff440090bb10e22d2c32f86610566419c37c90ce8c23187c833447781fa21148294169a62e56fa07ec56b01fa3cf406a81691166416c23b8ee101fa584a23bc4b30503111426b4169801e3efc07e8f3d00aa12cc1ff88310fba11dc824819b01aa031c82d8f7900d621d40688ee1007e4e740a485030c1204347f580db035605a414087de8c1f0a9c055921f021d11de23380fd1e7a003c7df84770b935704824447788ee1f747bc80fd1e7a3d3c0078fbf01fa3cf402a814901a23b849ce85030c123fac23dc1ab22d511de07e88e284f34f2480e40fd81fa416c0078fbf16a241240a4827910021fe444792f325ea062c7f5903d291240748ba80d71dc109e607e905b0b82003c7df814916a2412485d889b287609e4226c0cf1ef109e632f84b30b2a003c7df925f218206940d582b31fd6369489c8489157e035c7708443272e183435f86e920cd03f60078fbf029203f4824844104f23b840278045001e) (q (ReplayFast.packedGroup 6 0x1a5c710490b897a19846a048e38eaa1d6432c48a78bf61972427c795159e40e23f3c3db0eb2093ca8846978d2e06240c18f088d2f06147ca458d8f8632da2aec5891611147e14f87971811137e82386ef2081135635d90a0871b00fc25d922d236e027c40287fd100242ec9bb4281812e4b5a134c1f90fce085a10cc56b0a12180c4478895112650ec87288b50b161a0426a41cb8d2e1e9a0adc679093103fe07f821901fe09a407f8281206601cc0e58f6b0962056c926838d2075056e0ad9031050240cc07f92f50cc63f741108fb0871b2b7c45995ef09b50a0607f828101963daa140c0ff04d2056c81882fd02b640c422091b71f62011407f92f51fba51ec419924882b703fc0ad826981ae40d20adc0ff02b608660688f2e82b7072c7b584b101fe11a410c88b315be198c7d8921d0a2a40e4a3d815b1fb9086610c84a1207203fc0e58f6b01ae40d4258838d09b5086607f846901a23cbc0299159083a3ec4281946b206e061c07f80d11e5e45647d88663100e4394404893f08d242b406b903524a640cc28f90390c0252746b5954c8397032c07fced303963cbc10c903501b203fc877880715be4394459826920620a042279443206e15ac9da858d0a06509c9e088e28503072c7978219206a3b4c07f90ef15be22cc8199275050109a60e58f2f043240d476980ff21de2b7c45980d9114e111c81994532bf503fe0e582191e5e06040c38fdd1f624a5407f90368433033c134903103963cbc2e08b511f62061c331880721ca137c8198219206e157481c903d10931e4495d455d897e09a4a1a903089bf072c797826920622d447d88663100217042308ed3093600e44a0903b09be40dc2b595f120725094281946a89bf50fc230849b098255bc2769039293a1bacaa4903c84d33b4c0e58f2f0072033c7b58b451fba213c33189bb1f621704134903309be5032134d295206e17040a48da5281e12746618ce28397072c06a903483973b4c1349031039640ec26988a7206612bc1fe8e2f1c56031c7b580630aba140c2848fb100aa05240428609206e3f74336926e839709a481884d3114e40cc76981cb10920a147b584b10aba140c284894f1f62008c00b81492a012126134903109a6229c81984c71da6111c01f81cb1c5e38ac3388849206e514c45987dd0826174430f86f51bca195a424c09704d240c426988a7206612948f781cb0ce2131c30f915f0dea169c36f426983963b4c48680d5206a09a481988490bf240e2424c44507fe24342e88849207651049cf88b1051652bc49e81911fb9212622280971c5e38ac424945325ae40da424c90d1c26128c20180971c5e38ac42490370996242c24c85770af23e72485ce2f1c564902424c4ab11660ffca64426981aa40d40e5890d0ba2384c3a2850300b2128c04b8e2f1c56466481c850d1f3a212481b856b04d240ec2638a571492221430f877f0dbe484437593c100c20acc9da8f6b25124cfa134d263274e0a2c459893d11a209a2424ce2f039624347158e130a1a3e744e180592332128c2018097098a15e424c82ab0efa24f40ea8848839711b448540ffa07a036407f9031206a40f47978ed3007212b47178e2b0ad633cc81c838d0f22136c4598adf11a24a7c050858b1fba527428181cb237533ce90d928d243903fe81a8f2f1da603642568447114e4d6c81988b3080a132403c8adf253e4bcc2b58fdd02ee33cc0dc91bb20762d64853848101fd33ce03c84c90f5a4ad437892c723c64eea485c45b2519147eac991a32061137e26f8ed301ae51ec81a8503088220cc69f44dfa52a40dc28f82e50912137c89c890b034a36aa172c49d0df60b92671d037097e1154a0785ef207640f43df87ad1abd330e21f8443206612fc2e092bf1ace330a5a2c0391ed638b471488c30302200440289dd21761ff481b82192066110c25b94cf236e4f82427c5c1109e200485d8f6b0902127481c8b45088640cc10c90371b5644ac0d291391f61213e04d88011ed62d1421f8443109e40cc244857b257e359c81b8cc3a07a40e4a9a903a968b20143fe8801217600e47168e29236e47fc9918fb12aca4a54b03484f87fa110c81985870432359c32f9037237240ea10cc5c108aa12fc7178e2b24a614b49818ed31fba2d1427680d51e5e021442780391f620864484484f8dd611549c3852d0b823dac25f8e2f1c561be495f884f207640e40e384bd0cc243da5a2c5c1097e14b422a93871c5e38ac24085b1038e213a58bd0bb10e202dc2b4931492fb0a941184943911e180a471d60d2071229e769851fa06a147c335c4ab007e110c03292db26e222cc45888b50fba226c3fe84110352021c282811d067253c4290451f8956110c01f806507fe38b47149453116622c445a93710fba226c3fe841108264e5c0d480870a0e14142e1851f047a0ce4a1088231b462454335861490a72b1c960411580d612dc08a484fa3d64e3a419c4b12549207e1128cfc901b0ddc0798aca90071df43dc46cb9ed652247ae46bd8a0605dca39468b8b161a4423893f88cff14549b746698bba338a312c3fd1519184628493128bdf1bdc95e45cb8f2a00b22e4c6f30059087604c84cf21bd085610e8005042916766b590388407172c101459b8096553a2c3c405097e126223bc4271de110de0d0941a81ff43cc1b180e50afe) (ReplayFast.packedGroup 6 0x1c6418d831908ca03348d182c31d0a396c26186710dca55bc17f446581a636fc021808d0cfa02247218d9908ca396c8d880cf1bb5166e23185f90cad119633e80891c86127401b831b06324a3c33891831c66174405088051126104c22195d51c75034e046867d0112390c24e803706360c6418e809701a650dc6cc8e330192119416184c30ce2460c86486e30dca38ec03f862f0886250451885a112bd119672d80c91bb632fc03184bd2485023638c871105b60b64729859b011a36fc49e81e7033e38ac3d2829b199d023672984651c8600dc16c829d00860284404893f0d1e023410785c91999023672984651c860a7402180a1101224fc347859b040a02342e49100811b00dc18d830f0d0e28fc64d8271011a561a347c6670b921a3a2cdc4651c86394c102871b0e220c6c18c860b1c66177414282c30522330465f859b1b7e4b6448e8d99247236ea2cdc5dd05220b6466582db19aa166c22380d11b31166e33382910b360de407f819f07891196232876d81aa36fa232ce53040a00dc18d830f019e376c49b849b08c61db42e884650836366413891b10cba396c2a689408edb035c14886671b321db44dd49379ca6199c1488e330bba010c050876d901224fc349867b8f2200b201bc76d1ca600dc14589371c360a5c14a8dbf01fe015c33d86432ab124de3b68e53052200da3b6c67d0df630aa362c03912e91756264807926be18d421e458788c2107a27ac9371375091e044831b059e0c7403f95c31b1a36c46c38dc7273e00f48f489251b3a0ffc9e684450bb61754459823d04b2081c9628ce9104e53843ef82bd0232547c3b684f5163900de01b8de1048e1b142c380c91b7d1b163368e5a8b0f091c6f080cd0b0e37843758d990df649ec72945879bc2161c37d8e528b0f091c6f080cd1bc200b42e886eb1b3200e42c38ad31c361774719849b08c6107c02e86c495a70dec362d4d31be1161e6cc8de1048e0c6c18782550c6e193c1388d9115a638ec719845980722bb405042479bc200dc2c38e5b1bb63c7422c8d990d8a091c8d78dbe848f174472982471c361774a228e328d8b376c22c8d9900c600dc72d8f1d1ca6198425e86eb197e02e493e880e88b300dc65f80371cb63c7472986611bb612f42c38de10dd63cf471d84590c1a18ac3628deb08ca242470d8e330bba3cba79ece530cc23cf47198f4f11f61a3c2e885dd1bd6386a7a7c3ff05b60b7c85d94e3017a15a40d281750ae2381a79ec06b1ca612f423285d1229e3cbe330927c9e3b1bec6f04e8d8a7a107265fce5b0572376a2c3c0370b0e396a33dc057054252122c3c0371bc218dc321864f0df63a34a1f82d9197e12fc21c802125ba38cc1fe858705423a122c3ce530cc2376c25e802d1bc200dc38d87191c561394a6288fb10e215a433d8586997f00dc6f086430c9e3a34136943f06360c64165831b063a01fc16f8ddb1c6638ec6cc8e8508860ae404b8a59213232fa746c31b061e09c423280d31cb63a166ed8e332a3236fa576caed299d39e634e87c315b937e622393ce9bd70144a544de1806e390c044867d0df923fe0448abb048e38cc2e8844711fd3716af888009b5342d499f4c2b8112390a3dac3ff096e1ed25b0c285185638ca123c057295100de37586f50df200dc5b08e851b52031c123868b86360c746ed8d990d1638ccae1945100fd1a2e0538e071b160b3c2238518848f1a2c1fe82db05be376c6cc8e4b0962018c223866724de4a1c8b582471c0d1a2e38c831905fe0c6c18e8e332b8601fc263861f08a2384c48685030ba20b0c374865f0d1e2404872802d0f221a2a6d4c6f91c852d865b08e431b7e376c6cc84b110ca26ea5b0ce85289e2d846e48e8d2a4e369a5b0cdbf1c763664062c445007246f201bc6f90dd600dc068805104da52a42e88abb247236fc71d8e431b5238ca01bc6f90dea1bac01b80c51d0a00b46ed8e4309621e4426d88b3104e43fa01bc6f50df21bac01b8e431b7e3a140658b6115be22cc6ed84b109b52d8616c82df257237aa01bd2391d0a014c027803716c2390c6e282851b765484af58de09b8b39e46fc866729a536ee2208e3a96c337246e38dbb1b8a199c2ee844116c116b62d683eb02460bfc38b8534910b221400b845122be120c33c841d083e13e47ce4f09888e00fc03184b10d1213649628ce9279e22c411d833921763c248824f11888a018c258945908261a2426c92c519d24f34458823b067242ec12d8f09816e2134778c3d70236408a771c85903f245143ef816182c22062770c44719d13b4e2d38abe9ccf1b8c3dd4e659a5605646474e639d36061c75b4e61852e3cc21f9c04507e61052631c4070806146a624cc630e463122717c77f21b138b678e817d1e21355e79e87911e7130fe6ab8c3e9c5305f478c4d579aae16246ae4e21815e0e82674c4b12505339e14290449807300c674858919cd125e24b93d29bff197432c861b0df9379623f84910d5d3656817902d204e3ebc9d7902a9ad7111ca3c40b387a602ca0ebc9a703ae00d26a0c48727b529ee5a28a7a9a7f128488a4c638e4e1cb46314cf386764412671d0351dc611148344cc3894a1a9a65bd0350312060c7cd4c0981fe062c0c18f18968b11f424085b48b9b173422d862882ff0a4c0bf494f98a2314c3e18c548d2f1a5c0c38f948d2f)))) (q (q (ReplayFast.packedGroup 6 0xa3c9074cc584821b044834cc1847632fe43b892b22051b261e980690366210c43e443b8f5a3d4436484790c1a166428e843a9937126c20d4c51912a224c87288b52892162a61ec8d110ea4ab42c74c2b8af605ba047c047011d22de2b588b696c30ae4148923e8017198425882970572002c00280011b52495a58ec50328712bb6039845f01291ad6223945311361ad256bc4ff0b4e1602569c76f01652afe1a3824504e12aee26084e5093129ae06091468b6f180423385b6948733744074a3f9126283e45a92da938f1184794499998a21f2c62a4953888e018c8b98811267d189e01f908b264510e603e8627087124de37b86e4920b489c08848ff8f2e52b22c3c49b0b0d2386022818119ad22ae3cb917a911b1e6438f485b866e1c9c966910b0451200e1ef8abe8f830d1439e8879243d1e9627880f90a151db686d910b25951c762bc85ae8e370ee489646bd810604ba347c73d27e505ae0b58862824b1cf41a2830282430494090468b875a0fe22f3c2110e62436c2f388e110cd196e08e81348c5f047427880f90a46445c09a425f8e66083c9b2825e874f0e9c9364497900625e4356448d895e1bc426d4465896212bc783440f8f1245ea16ec66d096a22ba167c661097a22ba123c28f2a31057e2608ad6819315ac8bd40bfa3962272047c0dd052207e48a48ee30fc2203c42d80b702be2062046c0bf1bb602340638dbe811b023470d808f1c86022433e80bf1bb60a14719805f019236642078e3b088a019424640bf811e390c2078e3b01923664044808d1c36362c16780bf00ae017c6df862f1c6502fe207831b063a0324058807f011e390c6cc8e3b088a019405f8089011a386c6c58037059e0b7416f849708ca38cc01f862f1b7e091c37786671cb648343fc888f2646104c78882550d0e23fa317c03f088a559c6c087dd1e211196207831b063a0324058807f011e390c6cc8e3b088a01940468e1b2b8612346df440f819236640478e43011a386c2328ddb00c612c4207843f088e38cc02f86011386107cacd85b71b7e12046f885030cc651ac4008e4b217616f4afa4465811e390c044867d011a386c14291d100be38ca207c08f1c86103c6df80c91b32023470d84b10cb6119402f862e88cb02c401b82dd05be119424b8b4b0566433c65f465b881e03246cc80631b7e023470d80170c5e123616e82d91576180412a823505164712232c063101e204456f87fd1376266414582552ab1103e202808f1c8602240468e1b012e015c4af91d100c21724123c08f1c86376c25880c91b32022496284d9197e22c434590bb1c964d3c05b8e07034a4622064c0bf048e032422f93d0848f023c72180890cfa2d846ed808d1c3618341238e3b04da37ac55d85d11c66110490c889d0fba103c209850300921192123c61f011e390c044867d16c2023470d8051006e1c6c18d83191cb60b2c31486ef187a32fc53540bf848e36640478e430112023470d80bf1c7613242638ddb1cb6018c3778cbf258a036421f8447138638ca05fc48d090e023c72180890cfa023470d865b050a38cc02f80bf12bd196e6cc808f1c861114212848d090e023470d831b063a01fc4af805700be18bc6df4247891a023470d8051187a032671d808f1c86023470d826d157638cc22082dd00a20b64116828b011219f45b08ddb2ace4cd2047c08f01ae3662047c65b011a386c1238e53011e36fc064862e8cb7196c71d84bf048e394c01b843f0b824af232dc08d1c36091c729808f1b7e032471984430c5f38cc0468e1b236e37c402d862e848f023470d824700b637c400b80d51b7e032471991b7087e110c71d93871c96033c8958dda848f11b40648e33048e38ec22180d50c5e36fa123c0c901aa36fc719803f048e120432d91d11bb60324719808d1c361c4416e871d05b237c428d91ed22561744725823327ae18ec4e3465ba3a2376c4a9817703aa063c04f8a0f24aa381a317ce3305b20b7c8db8df10292254c35e8110848f12fc01b910c81930234a1f8e1a811b032404680d71c850236123808d040a4bbc0444465998a37c2123c0d10193081418d830f1b3209c40648e43011219f412384651b7e18bc7198285088e43846ed889309625352317c03706360c74ae180c700fe114430f915f1c2614ec32d44658192390c044867d011a081404e82ac848f032472180891b3202341458e5b292e38cc233808d051636640648e430112396ca4b8e33007a091c72180891cb61194a8e85d1121a18bc2cdcadf2bbd119672180891cb623ec48288ab1016119430691bf0b3618be0508dbe8b3701648e88cbe88cb23ec85d8e5b095e36446ed8063197e02e2123c0c91c86022472d86ef0cfa0c6c102830f04e23664046828b006e1c6c3888e3b0c52111432b911d0c1636fc063824681930c6c102830f04e2366401b871b08da032424e84650bf2166ca12865d0a9a3bec4a0862888cb127401b8e3308ca1c6418c956f01a61f0472d8e4b1c76110c01687ad0b82357a069c4c30b8217ba064c205011a034c01b80c90986290a2d0cd4d1b0a3552064c205011a034c236808d040a0ab4064831b061e09c401b871b0e220c742d0862900fe195cae1860a8b4300dc232c5c11df5034e24f849d05590236102808d0cfa022472180d3111a1db2069c0d3011a19f40448e43006e) (q (ReplayFast.packedGroup 6 0xe6c1ef8e5b05960cc419e8bb8859707cc3ae80a907620ebc1cd83df1cb621bc05483af07360f7c72d832481530f7c72d83f9105e079c0f981ed03ba0ca44f980a90eea0b2c695886f064b34046178bc901e6046c4aa42cb864a02a43be877f0e1a1c5c1ef8e5b0fde079c89381ed03ba27cc1fc8329062a07cc41782cb09c2537c3698bb1101913863bf81710eea1df43b485950f62138406a8abb0062007c4d8810b0d2d13863a886fd0cfa1a6c2708bfd17e231646138b9f047a083c2e18733174a23b42f144e189c2323c7328bd70b3b046c36444e186fe0ddc68d42cb864a0f7c3f78e5b224e0fe418980a90efe1df43ba870d03ce07b40ee8329062a07cc41783ef12de537c16584e50b390b2e2ca89c909c216ac26686fd05961a6c4f58ba301fe0dfc1bb8bc497472e345cd8ba11726083c1bc8a7693d70b4c4f58ba2975308f41208bf2974b046c9d64ba38ea2304c5f68c2104823bc448f910293d727ac5298c73190e0ddc5d549eb861608f41208ba3193927262ca8751093200c400f810b18c62e944e4823d143626244f589f8974b25ec2ae894493932e944f489e313d627225d2c11b14a64eb4624937a92df1df43bf870d0e2e1b4c5d887b1101b12648358031003e14d40858c630ac10c961ef87ef1cb6449c1fc831301521c543bf877d0e461dd40f381ed13e60ca40f9882f1a4e0c943698bb112de1262192c3df1cb620bc3f781e703e607b40ee83f90652449c4f9831301521c543bf877d0e46349c192877529be16544f0869f12de12642d584cd05962ea44068ba518ba2f746b68bab81e61c025d4cc75178232925d2cbd5191a32c46788e85189d25be4d48b6916d625bc54589eb86fe2f6a4f0c6fd09d21962391c6cf25a618a420284c509322aec2cec69f0df90c964f981f3064a18ac69343258d3602a43ba877d0efe0f7c72d87ef03ce449c0f681dd07f20ca4189882f064a537c37e862b019e035455d82cb05622da44f08a1112de2a2c1028cc0864b1b3c5d886cd13522dac1bf859c81530f7c72d87ef03ce07b40ee89f307f20ca40f9882f05fe464c3dd85950d9e02a469383250ba21a6c4f587231ade2e942ce837f06f230925d2cc5f192e33ec7428bde901b0ddc1bc8c5e8e472ebc65240a987be396c3f781e7224e07b40ee89f323261eec5d882ff07f20ca40f9882f0ea202a440689eb0c821c8c6338bab195a328c64f824117491c8e3a8823d10de1c8c6918d07179a33bc04182d102360f5c9fa4723847a1d445d48cff17723424041811b0e4645343b04ba997922e96168811b2206255448f80f31de2303a5d1c0f312ab440c8a5813290df31c46408be9174a320c1c88bda901b1acc406886f18e2320463e8be9174a245c10788f121fa46aa437c23d0ea21acc4aa8d2f1a0e2f34677891705a2046c43749558d66255468189170e4a52e24aac6b305a22e8c4aa486f87ae21ba4aac23d0ea21acc5e58bb712aa245c1eb86cd11f2169c43b811f178d2e8e168823d0ea2440c48f8da31de2245c676480d8ea2319c5d58cad1946327c39482d104823bc48a145ff80964bda054c3df2b620f7c72d882f0fde079c0f981ed07f20ca48c987bb05fe165489381dd13e61acc5d1880d17621d5c01b82af055602a49d4820117521b3401989d70bfe36325d4c205047a0f4c16987510b2a1d5c2d38e2f17521c842ff8bbb17a6046c811886105d60b9c0798c2297772efc1e982d30ea2046c43b830d11f22334421861503661c1c0ac8521183d2ea611e8751122e23e49d6811b023e2ea45dd4bb1815a1a7c1574ba9922e368c48f88f121fa083c39982e706ee440c5cf480d87a60b4c3a88ba9175e2f8c5fe8ca11762090408d90cb10192f8e1e982d30ea22f8c5c68bf30236090465f4be386ee03fa5d4cbf51752329c5f18c9c975f2ebc07f4be38482294a5d7c37706f22ffc4f58bf897472ebc5f18c6b18ca2e8c1bb8bda975f2ebc6398bed19160ddc34d89eb207a40e43c88c9097b71ca4079831722052ebe48b88f11b4643f448f8baf255231da5d7c733041e0b9c1bb910317e10c963dd86cf05fe4b942ca91931a4e2ebc64a8c6918ea2fbc649820f06492ebe5ed8bfb194a2ebc65c80f3101a046c8914bdb978233ac6be8bdb19ee3a1462b4ceb87a60b4c6758cf918ba2f7411d837702b2203408d8e0f219533ae1078cc1064a2e72660c74d07a60b4c08d8325198230525e0cceb1a3230945e08e858476294a72dc33f07520fe2729c759049e0c9a725c6df049e1b92721c4a10c0e1aaa71dc3cb04760ccc90a4e2b8ce21bd436f45e98ace157c3b194d08bcb179437f85e89b9f14d49be85b492d31d6c6e7429b8ae2060c14d89690b1d37ae0228dea9c3707140fa4e07851e37c625893ca9bd7199c4ba4de19ae235cc3e88d4287cb0f941b44ddb83de0252007c00f2a764ae26e3c6f1001d36fe37a92c29af73fe42219002886b1d6c3ac843488af1bec25f8457257935e614b95209a9335e46bd87d11a9136ee24e90d0869f03ec4fd434d869a0d3c2b243bf877e333c07f4db1aaf204326ccd26704f1363619f83470465362e33395a89b0f335c1538de49b0b335c1518de49aab0a8c7124cdda972241a66bc7990f36275a66ac56b0f22162a666c7430601208606e85710a12180c44788952172208487293009997) (ReplayFast.packedGroup 6 0x1a440185a70efe1eec36781dd232616541d881f304a207b41b58e5b002a020407b812f174e2f3c08f84e50ede2f62097c12f02c731cc68a8159023616aa097c2d301e60cbc097815d07a2321c6488c8d0ea604744378241219505763808c6c825f0cbc07983d302b2046c0d992c9025d03de1ef80690efe1eec3679193100616542d381dd04a20b4c0f680a907620ebc1b58e5b107a058c6068b9117ca305c4c78c1518220cbc08d83d30ede1b2438092e102ba03dc411883f21f6408c0da8525047e090c4fb90c082c70f7c034877f0f761b3c40185950b4e077412881ed01520ebc72d816317de30945ce832f015a07f20b1c25107a202a41d780691006169c1ef877f0f761b3c41e81f303ba0b4c0f68e5b0482058c0d88b9884d30f7c0f680a9075e396c5c980691006169c0f9832d04f62e320d8c1b104d20ce45fa827b8c9e0d62134c32503fb208c97041b182360cbc270416397d62e2c5f3811d0fe1005636980370eae0f7c05483f700d2122440185a70efe1eec36787730d6607748c9869f0b2a0ebc2bd856903e6094416981ed06d6396c14586eb01b20a9c15087170fde0d5c0d88beb17162fbc5f3898317ca0474120832f04f61c0436680dd01ee10a400a816283630d5c41e815d03fa313c169824104d22e4c5cb811f036221dc47c8619120e109c5cd8641172909a6610811b048209ec169832f064a2e9440d884d10c223e446688410c32185448381b507fe1bfc38384b700d627ec17380f704d21f7ca08889d0a4210b20fec83d181a2e4460a8c11065e046c43e8ba511f223340fe487d847209c45d4483d8ea21d4c62547ef8fde05f47db47ef8fde12ac1ff817d09b622cc8a28fba8fdf05f47da4773a41210f238bcfe31fc212ac1ff8ebf1fce1114a2d46d387be01a43bf86f90f751b363a9830d1196149234fc3df0eae00dc16686d3153516ae3b786c889cb056436444e1864a208c09b44a7962611bc98d42cda442030a0d8c331065a2e7c3268b8c815b046c1e882d3107e0c940da8c4b056a1d4c778406987be396c054836b075e0ec412881dd03e60b4c0f6806913462e645f68c5318421fbc08d832f182606c407680f9188e02b404080d7026e208c1928c4f0d9e1eec37e87170e1a468c28d40ad81520ebc0f9806913461fbc60983b118a60f7c72d8c210e5e07b45cc836b04a2077427082d3015a537c3dd877d15761bf434f82a70932133406c40ad865e2fb44d186cf0d9a313c056869f064a21844c082e683630cbc08d912310dd01a605481f303ba09441ef81ed07620ebc1cd836b1cb616ac076810f036227645d38c7319221fbc197872f10de1dbc637886110d243f41e881e31472248403441b187be07b472d80a9075e16ac087850301da07cc12883b106d60f4c0ac82cd17b234545a3811b094e210443d81b1036602cc25d856b0ee64a5a253c32f05db44a409942cd84a205641ef81ed1cb602a42d580ed03e60dac569887b10fa0b3441e818d013a129c5de872f280e0bb4198898917ad129e16682510ede0f7c0f68e5b01520ebc08780ed06d60ec40ee84e103e6046c364859529be21bc54186cd09ca1a7c28a84a690df0cbca0345ab83e6094405483b106d60f7c72d886f12a216ac4b78d0f1aca0cbc079872f15a650544fd45ab84a225440ac83df1cb602a41b5839b075e0ec40ee84e102e207cc0f68bd90ede16ac34f8955030e3e8c3c88f9e92ab02b44aa89c88b57258c1ef86cd25a2537c3be859509321b242d5811f179d2726056869f1e45262631f864d17a6083c5d6496f84a225440ac80a907360ebc0ee81711f260f7c72d80a906d60ebc1d8825103e607741cd817112a2046c0ac84e1030e03cc68a8a830ede1b242ca90a929be1c5c386877d0da61b3428d91cd015a3c8c4aac7911e49254643783df1cb602a41b5839b076209440ee81f303da27645d38c731922321419780f30ede1cbca03886110d243f40f18a3912421fbc63783d100d301a4099811d190e14ec3b08e648fdf0f7c72d80a906d60ebc1d8825103ba13843f7486f81520e6c1d783b104a207740b881f303da21bc2c48c908fdf464c3be87ee90df0564437858917b121be07a8f9289c307cc1ef81ed0062007c08584e10f761c3463189a5104b15745a4459d82b21672406c94513c6264c4d9899f065e4b3407c910b280d138636786d509c11c8e07d80f512a1138616989671676276c54289a51692298c08d875104820f4c19780f30653432ca0343099312264c10789a685971ccc107913a84a3077405483b1075e0e6c1b583df1cb60b2c19483091a0e2ad46408c351a6e2acc168832f023603cca03886110d228e4097808109c21c543bf877d0fde33bc1928d330d9e4b4c3918abb04a21bf4a8482a701b11fbe36a94df15761bf434f9231058d13868c987bb19de1b3c69983258ea20c92184c32907be02a41d883af07360dac72d84e10c7e193432587ef06160c2408d8c7118ce2fa463d8c7d01e6020c12f47ef8c96193431f81f31a02203441287ef0e661cbc6984825865e30b45538d1e901b0cbc5fb8aa719511fbe197823d010604dc89d8825041e43f46188d3101e6501a270c63f0c9a192c3198cab1a42341463f8c331a6a34b4041820f01e6046ca51432981520e6c0f681f317910b2e0f682ca864b090477842cb8152))) (q (ReplayFast.packedGroup 6 0x3f7c1aa8ab50faa2ac2097c403025e40c43828a9d070229e2097c403025d05ae20182a905321c045ca8a2d148a33f43e58a4b13e604be5148705206102f6248848f08fe100c20285fb017a27cc097816b0df636ec26a86a7051623a487a80cf07c644e481f8f311eda411c7d984b50cda0104a8b416b8bf609ac097826504da123c013848700620364061816b0db2218a097c49108fe00cc00f82a52896500c11a40bd84d617ec18f802d08fe00cc00f8b99017a0a9405782350e86066c18040bd973209ac132826d0bf6081433e849108fe121c5c586ab103e264406780bd14fa2b3409785e50c7618f44768ad9257e1fd40f4872f247902f624885fb08fe1aac40f848f003e121c01880bd02ea2e7c371863b0c7a4afc0f481ef02161a5c4d887d513592e7e201903110433db48238fdf05720d5452840bd892217ec23f86ab051609941368403090e10140d28b9f0dc640fc7988f6d1daa411c41082b9234e02f2097cad514fa2954566812f15a12e7e2048487080a18a431e9271217e4afa4c8c403004e121c5c9899101b12e761b69030971709ac132826d17152e6e1b78ce2932326440614b9984d6099413685fb092211fca2586a7171700dc37d80d9004e121c0618403132338dc0df431f8922123c23f840717160d1c18f8b9513220fe48f2832306320f7c1ec8aa70f0e17ac35386fb173209b4a2580d897330aa455fc0d101f926465c5831f172a100c151901100622e2c18f8b950736123c1d7817305460a2c2018405207e3f7c0fc8abf172e411c4c88aa71ed9264625a866d00d60ae48b38a5102b2264255fc3db048a0b0c0658abe972f124423f84870dea1b8c31886a6972b124423f86ad0c86379218fcb8b068e0c7c46683f8971b00dc51ece3719ad23362018b91080638da380c49108fe193432386aa863f0d1c0168409004e121c202832306320c7c1ed83df07ba335c0618a3d24e218a446686a3171a1c041368b950ca250bc06c4b95a20e194a5c6c3190646335c0168347063e0f7c1ed802707ba121c0618a3d119a09c406882a8919b124423f86ab0bf6191c5ca88cc947b100c37a86fb0d3a18dc5cb8a3d14962e345114b97868e2e5413681e723e203625cac40304e2034414c4b93811239d25c8ce3319ad2e363609046971707cc5044af98fa22d0a559c9770fa22562553c027090e2a6e0ee80c294c30fa45304a83862643aa537ca1b0f8e287a1c2c403070a40445af820f143527de1228e6693d71d5c4f1c77513ad276607c8fa885330a6479849c9839a29524c7c98f1435268e323822c931326245b5498f93fa1f4450c498996d21f445684983957a2bec3e88afc930321f45be8b730f962b524bec02d225a487c4b7c77510f9258e248847f080e1aac46687750bd5255e41f8b7716e61f4456a495596862d243e78b3e92a307a45a449398eea24de43e8b7d0f962dca466ca4b14821f24522487d90fa1f343ea8b84917f22fc3e687d3171122fe5be87c716ed21f657087c915b121be041897a907f20fc56e87cf15b120fe3ea87d3170120f63ea8b42907752042c74821891e100c018817703164804401c1811fd91a06340943a8fe31d2428d47efa176226caaa477381561cbe54e899b0b4e0ddc40f8a7c8e2f16245604707a46a2b02382c705145a0dd453e470586de0db45134701892211fc2fd95d68da700cc00f85fb12f91af6778884d04b50bf617e92f28d3f17ec6c2435182860d4232dc509266116ae85e89ba82f705ec2d54619a1ce16422d5c0491041169e4cd8a9d06fe2b720adc4cd013215e40ad450b9e4205f478a44ef8de61bc4831409181220db41c28c3689cb064c270c1bd25c9135633884c3126d10b602d82f7054606744ab4429807e111c49c43d1987a22ca0dbc1b729190e460c384ee86af14249c9910e865351a42c8430b9b32128420f42eb822236c490f427b88a2457a134c77515f109460c38e28848722241a7423f875a0cfc8f241fd854224f20e6ca730fa229c20dac57b099a07320d8c32f0e66083c175825f10d20c2c51c86bc831b046c1e6902282c713c432d88bf0a15057619780f30e5e0e44537412f8e6603de12084d4815b0edc40f40a9866608f41078733254100561ef8e5b01520dac1d781ed03ba01a440185a70b2a005407680f7015a2fac5c5870117cd02b605483af00d2200c2d383df0efe1eec36780f7107a07b472d8015021e03b48c9859503e6094416983b106d60f4c0568ba117262e445ce8b9704d2090408f8328815b04bc0ae8c0d015a0cf419c8c2717ea15441ac40ad823602b488d415d865e21bc43080ad0e023042097cc290e02313207bc3df1cb602a400a80ed00d2200c2ca83b10b4e07cc0ee825106d603dc09783d302b2046c27281b30e0a1dbc4209129118e1484099832f1a2104be40185950b4e0f7c72d812f18f21c04644412f87be200c3bf87bb0d9e464c2ca8e5b02c6200c2ca85a705a60cbc0ae886f07a221846468c870ea2090408e902281ef07b40f981dd174e00540768069100616542d3825103da02a41d8836b07a6056407b809d031a20ec0f1883f15a606cc08f8bd081ef0f7c034877f0f761be41ef81ed03ba01a440185a70efe1eec3678015006e1d5c05483f723261a7c1d781f31cb6349406c810b16ea04f4017832704f6094a00ac3df0152) (q (ReplayFast.packedGroup 6 0xa2c37586fb20820e14a258f31018a02f412a84030bcb0c7c76a4385880600b40668de50516124423f86a70dd61bd482386fb2082179c81880bd04aa123c01883850c32487c3808b81169217949a489f3156e05d41aa8fde8e0300b43e8837310c627cc55a4619805a2a543e38373153227cc53c45e78806101481f84b51c6e38cc6c38d851e62404402193ca8bc321bc57e4543969213563e38b4e871f2e0455b8b4903d2077c0f789b313d2294c4bd42e995f22d22066c02d0806033417482d90e860e3c71b89d70eea1dec26a903106de2ad43e58ab889ab0fbc43e84d5148a1a745b944d58f961794525438f85b2100c51e42e9919a100c1749030863f007c0138a6485d302f412a8139019a1e24016840320220c1c7d982e315261f2c3ea8a8515320ba454743078806007c0188149021604440bb819b031e140c7988fdf269a15c430c40cd8eaa1cdc3c480bd04aa100c01980270ece033416c82e119ae487c34785fb2a0a21e4369828b20623b54798818b007202944048807110643941ca92bb06aa0916821812fa52a3f7a066c755017a095433e8403003e00c40668139025e15542ad846d02222e4c66b9031150a3ecc1719010825f02f412a8139019a1d543fa8403003e009c018812f0ab2044404a8245172240c2122c403090e50bc8208ed51f66404422282e314fd04e6019801f0bf608ca097c7550cfa100c24392bf1726335c3978a85173a2aa2066c755017a095433e8403003e009c243854d0aa6154495f80951726335c3978a85080610145758aa906da338a05ec67d005a100c24380bd025e0c1c09c8755048a03342a6853b0aa24afc5c98cd70e5e2a1450484030c76135481840cd848a1fd40668a030ca218ec5718b11084e2c242a08b04848b1cdc3aa803305b2335c4eb921f0eea17ec12287c1143e1a743e68a14848b0e3c38040cd8eaa1d9c39b8403090e0c7c32686510c761c0437380cd1c66275c3ba8e2b2062100c243942f2082411c37895ca819b091433e840319ae0a8c18c8b9304e2033416144d586da1fd45508aad084e2a9218fc403003e00c44fc8a090ab2252408880f91f6504e6183812f017a19f4016849108fe102420284d5063e4b5485283e90d56195432992c1015a165409c83370faa2cfc85f85a313ca2ca408f87a30a962c5209cc59516b62da454985c30e662d0c2f090bf0b46239c4f38b2d21f6152c09c8b18863f1354183812f017a0c7c33e802d0812100c202887d0ee600dc37a86fb0d3a428c41f8a1916b629145b4864f0b862bec5a188bd19ae1fd42138b2d0a8614dc4bb8b190bce2a4c8968cfd0ef609b45cd8ab4917b100c202875b1ce6109c596483f866e1f2c5b18b6f0e4a170c9ae85e08ee7124423f86ab0bca2dca26ac307025e0c7c0168699126e04bc05e867d0806101c3ab83e90eea4b0426a85ea860f04bc05e831f005a124423f8403080e27f43b98701060e1d5c96a87750d5638cc2f5430795b219f443e8ad50d32193c31b8ac9159a2af456887250b86178447388bd1b462484183481f867a4aa2183c7250ec20c1c19e861712b2109c2a18ac48ee70c7c4fe812f005a100c24384050d3a2b543b9887d15c2194431d8abd1c562b4456486b90a8241c42138ac48ee70c7c09789fd015a29f43518acd0e6602f433e8409080610143ab90a507d21dd456892c10b86178445e892122062b6439b89d709ab55bc5c9412f817a0c7c33e802d0ee62e5426a89570dea190c32786371306262440f86c1159a2b7409793ff0e56170c4e785950bc22b2447385a321f62b14213811f0a49207e016831f0ee6135441f8b95103e1794431cb850f8e2e0240fc0bd0ee600b418f84d512ae1bd453047f58806101481f4773817a0c7c33e802d081210144fe8a1b131e29bc3e990a5142a282450886f50c9618fc9a493ff13fe28344de85950b461cac2e18a050bc2109c08f88e721f6149205ec31f005a100c0138487017a27f44fa87f5143629bc3e98a1514121bd49a487728feb00b418f80bd13fa1fd43aa84030e6e207c50a87cd143e38cc4f1481f805a0c7c05e89fd0fea1d542018033006e1a7434c8cd713e21f04818838113f11fd64fa89fd0806009c243898f14321f2c3ea8a09143e285485f86f50ee7030c1f1472f8ef655d2360cad910fa2b8473c8ad48bcb1f443e58b890d3a2df205ec31f005a02f42f28a550d8213544e446c1805a1b0453a87570922121c66b8319006e3b4453686e30faa18ec53846c18f9a1f2c536864d14e1179605e831f005a100c2f2872f0d821d545c8472f88061d5c5c846c1880621f43978ad515c200dc37a863719ae2b443608e768e5f100c43e872f0f962e345b9472f88062e345be46bb87d63b422f2c31f005a100c0138487172e13541f180c3025e05ac5c087cb16924d245c4416b805a2be43e887c726922e12097c02d15ba2b643e18ae126922b2205ec31f005a100c05e816b025e2e5c26a89c9018e0f8a26ac49108fe193432386a687c7411c15c8f6c825f00b418f80bd02d604bc55f88e8825f02f4016831f02d611fc00f812f07c6075405743e38d3a1a8c1f1848f08fe100c01880ab03be55a44d281831fbd0f8e2019030825f33f4201812f0d3a40c42438031091e05d424884030ee60f8c7ef863b06aa1b8c5568a5115621aec82343e38806) (ReplayFast.packedGroup 6 0xbac58d8b2f01f2109c7e141e3952a02f40b18b5f0e66286c10781e30ab22d220f1c403080e25ec0f1853b0e76146c59780ed023a15442f092e883c725ec201801f00622c6c17589d882c7102420185e6820b100c00f8027020a191c50d8645169215642f080951da904161028b5f020a2a543998b490a9a2c6c2ac897b21b621a446085410f4a2cba082c3b5044a1a3c0828a1b01da04241998b1b0e622d244bd85550a8217840b18b2e8343066405e84030066007c52381a103c62d7c118864d16ee1a2482241e3840a00b420484070c8e18b439c863f14362dac45f8333047a1d44510825b156e2d2442682d3079215642a0902312f6047459741a18332291c2f280bd0812100c0d081e30bcf1ce430541a18806487c09281a10da1078e0cc8b5f148e179405e8403152a0e041088825203d06662f280bd005a100c019801f080e1e9c39b879d0ef60ee41dd86b1046a06643e681e316ae2a2459b8a3b0c9a15643688a0d12d60684105851b1f5203e458641e387720eec019801f0e6e1ac411a840303c6203451341e38f9a0ee41dd8033003e1cdc358823506d60cac39985e7104a2904514864d13e20c7c173866710c21a440f189010ee243949874825880620360cf86d08bcf100c82241998bca02f43d383b9077600cc00f87370d6208d43ce87750806292c54c819916c61a242f346b18812100c30586472761066639b80bd0f3a1dd42f287a707722a641dd8a4b00661d740168403003e1f5c5be8935208a193446886b1143e3cac1058199261e3f62374c7370891179605e802d0806179412e89b28bcb1ba44c985e5136226942ac8031003e1534086868f024a11fc9ec80bd08060edc360898a8dd326942f289b10736266c05e802d092211fc201801f080e121c01882e10dd2251408587c113661e9c39b851b0f3a11244cf8a0b0ef626e407c83bd0f9a3f147cb828b0ae2163c46b866712051f0605e802d0e03100c12e46e98bca15644d845e58736266c05e802d0fa21f2c4d989a513721e9c22490bf06d61d043a18985133e264c42d894503de26921cdc1f303ce1f042f2848f03ba44e400f803103da042c19f8fd7149a0cfc3e0839b0e0117963e080bd0f4e00b41cd89550f821a3c0ee81ed0bca00c424781dd02de00b41cd895506961f0405e84910806121c43c80d5105e479437286e88f830e6c1f7802d06d61f041d483af07621fd40f681f312aa21fc412880c90ff1cec631487988060e444d247c187b202f43e0486f8a9a043241fc40307211fd6016801f0062042c08981f10aa625521edc3db2abd1dce236815e8dd31ba437986ed20ed1ba683a86f120fd179e108902887371dcc41f87f50c660d2c3aa8037017a12442478487002a035437e86e923ca0e6c1d887870bcd20fe3fa80bd0ee60abc019863f003e193488f47f5817a1dcc325864d07b2123c201801f004e00c43fa89f11462079c0ee81ed131605bc4a6809501063a7c410c1811d7d1dce05e877307b21f063e087f588061b023e0c1f3146d0f6623f801f07b11dce05e87c10f4e1dca3b6c11b0ed91dce01681f30ee51f0601681f307621dce00a86a28e5f16941b046d3803e00c4085854f02251b46a558f308d8339848224391872238b2351cb43169e1f0c5a4459d93b62694554859d12cd179e3b189d68bcb2ddc5478973135a279408d815c87b3079c05743078e82146a066c409080a1b4485140c582b23fb205ec0c5005a124423f8403019a0c1c6f286a70dd61bd437d9047208202f456e83d90f2a40c21ecc28b0bcd02f62018491019a11fc18386a70df6410437a90470dd6379414585e70d82100c24880cd08fe0c1c35386fb20821bd43758de5017a09542478031206217943698f310e5e0f6c1ee83d9018e1a8a397c0cd060e3794201849108fe1a9c37586fb20821b0405e82550bca1b4c79886f51cb60fe418982c5018e0f8c533820f149d1b4e1458403080a568c81f46c188061244066847f060e1a9c37d90410dea1bac6f2828b017a0954019801f004e121c80882a3289608cc79886c11b1a396c2f291e507ba030c7b683e32b9d1b062019011080600b406683071bca0a8c81880c50f2a2b72183c0cd080638dc71980c5017a09540168033003e009c3c48cd720620c1c566872f05161a7456a8773202208cc36982e1225a3cc43ba818b0d820e5c34788832a0a202490b8ed48ee70814107897d14f91cbe5668255080600cc00f8231145a08348084307819a02f412a84030066007c183869d04624044711831fab0a082c1068a88860f100c7198e3719ae40c423f8491019a031405e82550d560a2c18383f907be0f64380430788061e24202903f0066007c1a5833f1b1a195432e90110c1a0c7c183846d1daa3ecc820947103120b8c44e887f072d1c0620190310922123c013848700620fe48f283dd0dca030c351c175104103362018e371c6602f412a802d0bf640440668cd70d321a8c818828d12c619142f28a30819b033405e82550bc9033601680c5019a1c040f98aea8e0300b43228641070b07cc4aa40cd957a0e143228956818b02f412a802d07de033406285e5070a18644ab87d30c8a2bf22f2c403090e10fc2f2942f208117962018405207e11142f24619870a255c3228af6870b190431f8982818b100c202903f019a124423f8de50d4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e442c48181162a3e7c31f8d84820b11fc0bb834f0d1e1d5416c8125005a1e4434f8f1681e703cc082887f0aba068623f8177069e1244243868f0eaa0b6439e89d71416061c09280bd0806009c20285590aaa1704509850b034203d457184471d4506862848960820b00b43e883ef01f62c6407a8ab303de0ba207dc403080e1fc2079c02d01e621fc0628559150a03ec58440f38fa20fbc1748a9301e603ec559854f163103163918a8101e6258205ec02d080602f406281e5208a04143c88b88820b073401680c503ca097445f863f020a06843e383cf152a2d7c195838305ce25ec079888915950b9e0e6802d018a07941cd8559059109760f2839b017a00b4201825d15b90b262a18ac883cb073439b81e5020a05dc05e849108fe100c24387a70f3a282c3b88fb283cb06840e6810502ee007c01882e6834307340828177017a123c23f8403003e00c40d0870302e61e9c1db80af07220bdc3688a37003e00c42ac886e8343079401680c50342073445f864d14de18cc3258403003e009c2028afd16d62d242ac8541012a17848898b2e83cb02f4201802d018a06848228491091e07343aa82d90e7a275c3c3810507161354567835d03c906860e6875505b21cf44eb810502ee0e6c05e802d092211fc201848715ba2b240f2904514161e4c56740c5839a04140bb839b091e1024203803103420314164873d144205cc0f28ac885cf505c08942c9873606840628add039a04140bb80bd005a10242018407109e0f04510873b0e2d06860e680bd0dd1031605e84030342031208bc589162903160828177003e031401881cd022e154c0898a95163603ec3a341178f82045a0d0c67b2089045e0828177018a007c018810b12f62a540798746818b07340828177017a00b424784090806007c20380270062101439e8a2102e60794129864d0c66192c17580c5012a0e44086853b05ce25ec5978afd143606845b540c5839a00c40828177091e101c204873d144205cc0f2802d04a618cc32582eb08fe02f4201801f069e0434164853b109e045c06242eb839a02f4016854905ce2d22164c47f020a05dc00f80af039a0d3c17b802d0062123c20384090e7a28840b981e504a60e6c175853b0aa2045c0fa425396921f4c59f411787d604140bb848f0062101c20481cd0e7a28840b981e5068a0b643aa80bd005a00cc013864d0c6629ac1298327022e0b24173c2e716462bac2138b3a859325ec57e8a1b14e608ec164434f824a4f6434741e5839a04140bb847f003e00c42ac854d021a049434793d9107d07361cd81cd005a0d3c0f28adc871f153c4ac41cd817a100c016839b069e255c822810502ee009c17486890e5213ac37e81cd07d61edc853880c839b00b41a78689020a05dc1748729144a0e6c4ab80bd09d61bf436a81cd071e1ec40ef8403208a009c24380c3101b100c1fd84051fbe410c81f8f6d0cce01ac937438f873600b44ab80bd09d61bf436789890482100c82282ff0b2a1e441c747a5808637c2062c403156e03144f447338812101c56182fb14411ca6247803102e61cbc0b7468990c61f443e58b88869f1a241a78729020a05dc05e847f003e1ccc9fe80ae8e6700c40828177091e02f43818173107d1ca605e810502ee0e6c016847f0806007c3d383b705ee1ca405786d10f9628b2394c2d90e8627ac23f8403003e0edc17b80af0da2292a1a7c34f020a05dc00f803102261d041cd80bd005a1e743698775045b08b4564434f820a0e6c05e8403080e1ccc53e83310e521e9c1b59103124243f41a7830715811cce0168403080e1f2c1838105017a1e9c3a38733020a05dc24780310ee205cca3683608ee3100c0be8fde8e8f100c7d940c586e20312399cb1f01f62a62381c7430ef60e8c3cf4689820a2d0c0bb80bd08fe100c00f84070f4e1c0c3a0851b0da60edc17b80af0d111c0e05e87a7005a04141cd8b4302ee123c23f8403003e00c43818b7310fa112485f874302de044c3998391074a02ba381c0bd0f4e04145a1817708fe100c00f90450e061dec39983b7015e39845224733963205dc00f80311526044c07d87328e072c6405e87a7020a2d0c0bb84030066007c018879d0e061d0c5ad8a93022603ec39983a5046a29141088fa88e67100c0bb848f006205cc55a8f9702b2077c4f34701967e1f345a746b18066007c4d182348d131b4452245e5907a2cfa116cb4f0f962d0a082c5e5073602f40168033003e04143e08add0f4e0ee41dd8689045a08d439f86430c8e1e744b78ad48d130e6c3e08add017a1e9c1dd88251459179e019801f0c7e193499c41058f820412173c403080a1e44837420b884e150459341e5817a1c020d0c083222504162f2839b017a00b4019801f020a06843d383b90776082c0f282350e7e190c49c879c83cb02f43d383bb07720dac016840305ce1b445228a270f9628dc52590bf089227043a08a3310b607944a642e7817a067c3d3420b8342179405e87a7077600cc1dc836b020a00b4201801f045a44bc0f18033003e08b441241e3948a289c4f883370f961f54394831f1496290417392d510ce288c4289408834325442f241998812100c105820d152a2d7c3a3860a820b17940cc81a1020a078c1da921e83c70414201801f0062101454a81e30c7619445b58afd169215642a6854112f6) (ReplayFast.packedGroup 6 0x2cdc2a6818d0ab218fc544855515de1534586801f004e00c4202896b022203e4319864d16a60254506808304163ae2083c64b005a1ea43a7848f003e009c2438405020e06640e68b090aa614ec4b3864d164616bc3198a09012a047459d80830672109c11e93ab1b423bb447c87af10ed073601b80fb0f5215340c685590a9a2a040e6820f03ad07362a68541160a18fc0e681d78c9a280a0e6c9610066007c013840504aa020c11980951d9a109c3198b1083332bac2a68ae2820f00dc07d834b0f5202f4281840d15d618cc3268af313fe063453f81070a822b92083c20f065a08f405e840d0e561dac278810710aa096a0c6c7550922123c00f80310ab21cf44eb8787073207ac086868e820f170c3a788f90e12331416882d314b229fc550839923c903ee3d480f3017a00b456e82c90f8a153456a8ac10c7e1554566840d157903ce05e802d07de03cc3d487c705921a2445f85550a9a18fc57e8b1b081a2d7a079c0f3171200b407d83ef17020cdc0838b5f0e4a0664a5c818c833303cc5c4802d01f60ba41f78b81066e041c5af8199130614fc59787250e9a4d2492389e9156e0f34169811f10da00b44ab81cd0c9e263a0cccb81017a00b42068b1b2552247c4958da321f606349a489e9248e2adc0cc8537165d06663a6811f275a00b42048405047218a44c48241084e2724292859527fd06364ab86b30daa1b3c4e489890482241a083c199005a0fbc07d80f31712255c315898905d22e0419b8107031a263c0e6898307d21b548c987bf26921e042ca85a313d22adc59783cd05a6109c08f86cc833300b41f780fb01e62e244ab862b13120ba45c08337020e06344c781cd130602f44e48199148e076c13082530d66075a129c855125621346d186150dfe1d820edc405088e110c275904a83330cdc20281db04c250242238443040a066437d904a83b70cdc42a892b0ec21024203872104e6288455b41d78d3613ac37e41cd92ae08f411d8989019a27220c6c02d0c86255a083c0fb005a0fbc320895681f703cc5c4802d0812101c07d86470e7218b431f8a1b14422dac1298333047a2adc3a885410ab20b4c1e48b2f12f60474811884d04c215542f040fb81e602f40168b5f01f6094c2aa8afd081a153458d40fb81e62e243198b6b16be02f420484070c9a192c50d8afd081a2c6c39d8a21156e08f43a883c905a6154c4bd8335010614ec597811d161e27ba079c02d08121014079810701f606344d2854304a642948c9863f16761c343c08b370c9a2aa45048373066608f43258aeb05ce154c4b3808305962a141a281090602179c181418d81f603cc08380bd0a9a06340e68555019a0bb42a083e90daa464c9a487bf0ed21e042ca85590c9a075c0ae83cd05d6280c5888961160a076c55142eb881a28345a9896b164e2aac0edc333047a047421382d30d99075e4ff8ae315de25745728aa115e60ccc11e872d023a1d4c27882d307924d820e6c18d005a1f4c05e812503b5063601687d307de102420386470e7218b42ac863f117e2c5450a897316ca150451083330ea208f45948ab109e2047416983c9061a232c29184270c3103ee0798107005a1f4c05e818d05d615340e680fb117e155431f82ec81f700b43e980bd0922121c2a0872f269203ec3b485590aaa075c316863f0dc5075e35981d715ee27fc5718aef15ca2a84367872d09e20b4c195cf1b15e5075e09286cf065610345338a0d16a625ac59381d715550cae52e8a03162225845828aa303af1d44041811d03ad07362aa864d039a2bda176cb0116c6103458f42eb805a10142a1825314c616b4591864d005a094c5048333047618cc31f864b16762cdc57582e7084e154c30b896711f22154a08418d81e6041c016818d04a6298c4ed864d141200b412985430812101c319864b16762bac3a882e70aa61cec4b38a210236020c55481d785a638ea0c6c0f303ae041c01687d30812101c45f8a6d13ca15342a083cb162a2ca43a982eb16ae191c39c8a150ab22884199823b12e62ac41698373031a221a175c02d0fa602f420681db8aaa2bda0ebc0f3020e02f4019801f004e00c42aa81e9133a18fc0eb840d0a9a267a0b5ca3b081a28ca0aec9df081a275208bcaf30c6e27fa083c02d0fa226c40f482e8820b041436786d5131209044e44105847200b420484050c522624120823d139229844c740f3805a1f441f7801f006205dc1c580f301da05744ab82e90d121ca4082810b12ee04343998335156a0b4c1e4810713ce0fac0b585370b4a4b4c36a8b2d1312427408b410782362b4c176887a820b00b40ae82e901da0e2c3e881db13ce04141e6810715260cac444940682bb05742a985590ab60b9c575415d81da05dc0168409003e101c01891e7021a15342a8853b0a86094c4b3835916462884319833514121d4c08e8aa9167608f409982d307922c3a08bc9c9023a09045bf40fb87d642ba079c0f3022e00b417487d101f614dc549854f165a25dc08e815c822f00b43e881058b122c62079c0f3020a21fc1c5802d0fa6045c319864d0c7e1e443c7858915022c445018b0d0656501c2e1820f2976219a173c0bd005a094c12ecb090c7e07962068b36839b02f4323864d024b2d5c2068b14820b05dc43f8755005a1f4c248847f090e0b6439e81250d1e275c50581050eaa)) (q (ReplayFast.packedGroup 6 0x1d0408b80150806101c013851b0a6e153c0768a170d4618dc01681f3066f1abc19b8b8512ee2cb45b4839b023a109c2e181351046368c87d86130f5a149219bc725066e1f2c3b08b330d1225fa357cad9158a256408e833d13a6207a351c0150d3f07cc345c981005913c600a8b5b09e200b2344c929023a28e409a44f196c61f2c56681f3166d10365a789db0b2e2c8a1efcb63164e165c4ef4317881a2c12174c01501f503e608b801505da1ac418b87cb0059005600a80f905d108e652f9552802b005407c8238879b0f3422184411ded0f36777844721050cee589865c81f303e400a8757092211fc20184070eea0e041e6833b0e824d2c3d0868b0a350cee016833b01f2005408b81250faa1ac21e6c33b07de00541c2c5e500590e0620484070d110dbe0468588867703e408b808d0b120c5e38381f3031903e619580f885d307cc079423992aa00b2108c313068208e207cc0f3002a0e140164015806e0ba4082801506de07cc5a4401585d204140f68015022e124423f80f90d5e291c4bd8b8116be207c2068921163643f418b8a95042246ac0f389b2862f00540828a4707be11fc00f833f1cd61d241fc80af07420bdc63140f985d207b400a8037022e27ac2c487210e861ac41ce84f106761034351869f1476440c19e80f906ea0c5a19dca81161a28cc108837514ed0ba601b811705d213ac07992d513d616241b790bf0e421d0c0ae86b10e0e0cdc1e6833b07022a045868a5d0d9a28cc34e86fd0d661b3c588824119b91b36444909e8703045c19d840d0d3e216c0f786a286771d0c366840d15020e041c1833b14651b3634f8381070628ec19dc359067513c6551840d15550cee4cf840d134d0ba601b82e906de03ca174c2e9022e00dc566840d06762b02174c037022e00b417489eb0b121cfc0c6436f8e7e27aa19dc58901e5045e575811715ee0cec57d802d0faa1b3219dc33b160204140cc8afc8677045c57b802d0f9a1b320ccc73703310cae39f8199811a27aa08bc11713fe066457d833b09d600b40828afd0daa2bbc3928761124e2144195869d0dfa196436786d086572bec4ff8aef146233cc52c80cd0cb106664ff84eb0c7e15040cc8aef15ca1cc427881f3157a041457e8755006e102420387370e3e1dec550832b0d3a335c518836f01fd0cae0828afd0eaa00dc20484070e6e1c7c3bd8aa105a61da431f8aef0dfa1acc319832a822f045c3268afa822f13ac0828afd0daa2bbc3668725020a2bf40168255022e00dc19b87cb0ec22c0448f892125aa27ac6d190fd14b21d0c1208a7f120e427c3598a310d3a1bf236ac0370e7e00b44f586d196021f2c366c1f315791ac658c8afb081a2d6a351c95d081a25aa34fc73f0e862a2234dc3b722c91a2e58386d28d130b6433fc7430e3d18be1c08a288c571d54abf46298eea55d230cc3551fc50f3e1e783c91571182e20484030d32182a2f2c5e51591185e3808ac88bdf2a640848b1e8bcf1bec3d345e1803e00c44cf810d0d2d17361d685a78806007c20380311402146a2d2c10b0a35167659f87c9168516263a089ea8abb110c77a4543a1f623aa291c7c9169d0fa622183e889ab0a147bb44398dde3cea1f4c4411db10f4e02291e0879740447ea88d51f490ebe7f190591ee241540d589c507570ae47b84123880e1014091853487370cf419a8ad8873341042ee905687273db42208f7081e703cc0828adc81f7041407d8b8884c30a7c1304391807e4db2197c3df0d1508a6197822885bb0ffc16e438f8eae38ba1c4c4690cfd0df61c4837c84171f3410541e5808207921c5c04508250d661dd9164869f18049c1424b84961732199c4c30bdd01de15f8076865b131c21c41058f12041218fc47111890bae22094e685cf00e46c0426f84de53aa168c03f26f10b2e03c93b685930a446fb427380822d9a130c0412a55096e02094d284a70ff49484239aab62bfa107c4ab1681082e3758d5083cb0a7ca9641d7863e28344fc821113e106360f28b08820b03cc0c68105159106c604181b0820b07a40c680f3020a15345608589133506360f980fb031a0f7c5a7418d831a075c07d8015169d075e082863f1bca0f64019801f0c9a08c41d08a36831b04141a583f903ae0f6451b849108fe1ab41d086b105ee0eac0c641d7820a0d2c1fc83af1cb61fd40c6c87f0aba2692083c1c116a9041607d80f3020e2b8456481050b7a0d82082c0f3020e2b240ef80f3020e063456481e901e6273c54e876f1592266c2d380b310f61624560838f07a60b4c07d80f315c200b44ab8105198d041e016818d091e00c40e6817703e61a8c4aa83df002a07740f68a3713b605bc4b38393020e2aa4169876f07a62b4c2ce887b0b2a331ca6f92d30daa2cec1208a62839b07cc0f389a4831b03cc56c81f31685041e1ef915081f703cc01687a901f61a8c08387c303e62b62083c0fb01e62b7401687a903e61a8a07dc7a9005a03ec08381cd0a9a075c0c6820b152a02f42a085550ab22cbc57e897b081a0cbc5af86470c5a286c0ed8b6a831b153416c818c841700b43e28107039a15340eb80bd151e15042aa855916522bdc4b98125065e191c3168a1516ca076e04184270c5d075e58d87c5162907365a487c5167d041e325863f020e2d7c05e8afd081a07345a441078c7e00dc07d87a9020e) (q (ReplayFast.packedGroup 6 0x29e2091c0fb0152024c034811108fe007c999819f015d02a60888775024602a20e6c46f266502a6054802d00d21d5c3ba838102224ec4089847f003e179451b83b31c41044e08887a7022601a43ab8775070203ec327864b06d628dc5428a09226e2d0a089c0690eae1dd41c080fb0c9e19040eb93b1006e1624375843f0f1202a40f4802d0f5211fc00f8031015e044c394810509ba22e445687d907de02ae1f283bc815304443d3406982221d5c3ba838101f610fc019801f0156193c31a86410c9608cc15581cd091e01a414583a50f121d5c3ba83810dd600dc2c4836b13ae1c840ed80a90062007c08980330466142411c40a995022b0458680a9140508e67dd94ad1f49076e5888a8b155a2da456889a906620f2412141cd87764d9a0d0c13913260dc453c413987060db44cb40ab82221dd405581238e6e1e72055c0fb08de0444142828b01b202ac9d4840301f6044414280d9005a1d5c3ba8381087e1e2423f85e50472152c0f787290da603143d393d907963eecaa88fb6822303ec248847f024618f404986490c9e194435581cd03b604442ab81a082231d5c016877519ae0e0409c811106220d1c96085bd0bc908e64d689b10faa266a088c75704ba0a941328031003e044424780d904721b642f0425d8922121c13880fd13ed08e62478031040a099436c81bf0d2e26144a2876d1325076e14582550cfa1014187831b011239ec6d38271054a11646e441cd81f6048c327849108fe1924355828b012619f421f85030b124cbc187831b01123724152827082470dbc07d848f090e048c2ad85470aae068437a89790d7616c20d0c02d03da1792091c32b024600c43ab87750702007c088867d091e075c0d0808919ae04e418480c501fe060c9008f928343048c3ab87750702075c34e8031003e044424781390612031470089d719ae32dc39b802d02de1ca40ee85e482731a741dd81e903ce18a41c2412380621d5c3ba8381003e044409c80fb087e1e2480a81231f490666018801f022210140918eb51bda3eac6f482eb1e15057623780fa824714246288602820b555c79640fb8332005439b8755022e101404689d70ef60c6408285bd0ab215340ef854104be03ec31f815d05da0f7c2cb831681f700c420281170472007c00a854d021a16f412f81f303be123c0b98ef30922121c09280fb0c5a191c36f812316fa25cc50a8b150f5a076a091c4050c8e18b42a087670a9a3bcc0e68303034217ec09183cd12fe287c58f86ed03b7020c75e41cd818a048c4bf8a1f16662b845b78b1f15320cd40ed41238f5a1f347d089cf02b22a72082c48f0062005439b8755011a275c3bd8405022e0c6411c81731de61244201801f090e097412f81050c2e07b40ee840d0a7604344a381cd018a2aa40c68b4f13b618b43d681591d661b7c6bd4105822e101412f8239002a193431f8633024607740824123824607d42a4840c82470764091896716462aa459d8a09169e020c19c8753023a27bc16983d5047a2c3a12ec015022e123c243871d0b6a14ec0ee825d0c2d0c6600a848f003e009c2438151012a1934323802d066e185c18c81dd0b690cde01680150a9a07cc0924319802a007c0138151012a193424884870c761b7c06580d10e6e1d5404689d70ef6123c23f80310472191c136826702e600b430b81dd1b262cfc18c86ab0f320aa218cc4ef075d066600a819901e508e600a80f30e6e045c00f8027080a079c0f081e9005a0c64323863f012a185c11c89ea863307a40ea81e103ce00540798737022e123c00f8027090e101418c8095047227ac2da825f020b04142064319805a005439b8117091e121c326861713d60c6496085b1020b14ec0c640f381e607cc0828b4884bf097c22084471dd9097e2ae9080824b045c38381250f9a0bb207dc9ad13361f344dc40f98806007c20380310aa6169200ac015005a03e44c081f30a4503e607c801501f61cfc016847f0d32182c321825f0f4e04c4116833727b2007c0138ddb26650cde1ac83b927610ba64dc89b10f96266a12fc0f9002a03ec39f86990c86182c01684eb045a04c63d393a9075a4ec207cc13101f2005423f848704be1a7c276425f89d600b407d822d0e82179c1d985cc82630054098868901f2100c1748741080e146c0768405022e109c2a78537026213c400a848f08fe007c016898103d2077c2de86d322721a6c057825f0c6e0cdc999844708861bd47fe90851e8a2394aee425f803e11fc0f482e901f20054098802d1302109c2018741080e146c369869b015e009c2438659019a4ee406c413183e607b408b842709e203e41748741002a10242018033003e101c4b4851b01da00b429180370e3e1dec0988977067a196450c80cd01060ce4538823b04be2a4c34d82311c450cf623f801f0c6e14946a086fd0d3a079c0578aa701b104c6016852301da0cf44b3881f123e368c09886370a4a2cec6628a628263207c4948a390262282219ec02d0a4603b44bf8ab9067a207c169891f125228e41ee8a1f0263020c09843dd92fe00dc31b8b6f0a4a350453a86fd064a335c4f683dd1399149600f8031047e1492291c59d170a148c5be4427802a109c3098689845a00b2309c1ed01f20ba43a084070806146c174801f004e02541368e23006214960f3810a884f020427880f905d2) (ReplayFast.packedGroup 6 0x12ac22283ff124a36746fd92f7279a22cc45888b50b86176448b914511361ff447888f709e606a41c888db119604742b941b18cce12ac22283ff29ba19aa0d0c1b30ada2104463852083330f44a29418d807e12ac222810526b505ae6fd94b525ed058e082892482c3104c3f7888e82bb00fc255844505064f346fd92f71b3a22c445a87310a12170c44d87fd0bc606a41c888ed023a0ce4ab541598b2a19aa09cc231114e092c32a4135895611141418dfb25ee367445888b50e62170c11e889b0ffa178c85091c10722239c08e85428263062c59541258de61e444da84da8247550446c41178cce07e4413884710b21a4cae3821a82270ae46d491328223128c02c8467245224343bf9210820b018c25888b1116a42ec3fe80b9016e4c8c8ff82b7056a046c51540fd8bf6355207dc01501ca017401a40f9831e2d62079c2d505ae1f6a066c1ab0976060490240c58e8a2aba05ec66703f2438444b888f0fd221c40b087da81671e5c14d40ada0860a147b940ab87d2412c2238ed6815333540164069876a1a3a019c0c1024d005600a80bc806312ac96d9281085d009e255959509ad007e01f8ee0802b03cc018801f08da005200fc027006618fc326803108da045c39b806908fe007c2f393a902620ecc1d680af01f20e840b54033806211b423f84872219009e39b8069089200cc03480310922007c0138487080a00b4054861709ce15642a68541022e0494316864702c61b7c04a8205015a02ac4fe895915aa2b1456880830d7211da055c74f0f9a0f3c558897316522d9450a82d3015502b65708ab9166625fc50f8b6f079e0b4c3a980ab81060cd408e823d12464b9a054c0a9006601a4018847f003e13a4275864d0c7e045c05585030aa614ec43f80ed015a2d8c4bf8a1f03622a142f7869b05ee02bc1d08a4a815b1d3c5548ac91646259c50482d307aa020c19a811d026a208c811823b047a298c0668b3a8157063408b40a98f4e01a601885c10062121c172403181f601a40558031018a00b2019c2db0ef602a2018c1e7015601a407d847f003e00cc05780310a8a02b434e8523005902b607d80330062151c00f847f015e02ac0568069015600c407d854503ba1a22056d3a903e900c607d80ab00d200c407e840c806302ac03480fb01fa02b405980ab091e01a424385af01f600cc06880c7087e00c40b781050dd6192c31a909d1c9241747f28edb0a323dca082c0ab091e01a424385af01f610fc2488487080a3924726905d1fca3b6c8268f730a320454a6c40ad8156123c03484870b5e00cc23f801f015e1a74ad780ad020a43d420690371fca060c1aa8996816700cc00f80b308fe02bc34e80ab091e01a424385af20aa1034082c02d03ba185a059c0ab091e01a424385af0066031c06883fb080a415c82a904b1ee23b6420684b300ca15ac0d295bd016d00ce055806901f600b401981ed0ab608b2019c02d015601a407d843f0922123c2018033003e121c01880fd0b6a05bc0fa80b30a46194431c86450aa2151436f810d081a251c1198d950612075c1d88696816703ec0ae80ab00d202cc07e81f5087e1e24019801f0062193c320933301b219f434e8aa7046208fc08585a703ae066408240fd805a0774062c6170c9608b2059c0ab00d200b424784870e6e08b40ee85b5015601a40168737045a1d0407d8407080a158429a831506420fe43cd81cc815b123c0188a1d02e605bc3bd81dd01520e12055c0ab01f6155405983b70a96155c00f8031015a26fc66640ad805a02ac07d8555016602b40348491090e0c4c188833f1302190434e8635050a261c4f040b381f601a405581e9018a02cc0188557003e152c08689470d1502ce0188557003e152c08689470e86123c01985550c8200b417481110c9e02cc1188305074605cc0ef80fd02461f2c4bb8ab5148a044c5ad4123957225fc5258b630227056407a820d1f210316055803103d203ec2ab801f0a9604344a3806915c225645608555073614fc562811d128e2b643d1859703be273a059ca1f14321f2c4fe40ab83d203ec2ab806903e602ac059877b0a96267c4c9899b128a1cd409c822921fa24842aa89b105d21d7a059c02d01f6152c06280ab0ef61da40f980690aaa044405981df01f902ce0898ad914fa2a744ac872706ee02cca0a8228822706845e181130f962a6442d897e82272a4c55a873513f6505405940fd93ce273c3e589ec8157023405581f300d203ec21f87890066007c054802d05d2260443e85570a961b4c3278641018a08cc07e828b0d3a08e207ec3bd01f9044658f8b190f962b0207ec033003e08cc0ed81d71f4d02ae016806905b602a40f9898105d202ac07d847f003e2c0c07e80af02220f841b2811319ae1e6c0f785a70da603146f381811b6d044e23f801f015e073407d411185b602a4013848701860da41b380d906460dac04989d719ae4ec439f83a103c628b207ec6e70d3a1bf431a8d408157123c01881df02dd02a63aa873713ad01a605481f3022201a41b587a680d302a43ba80690eae0e0407e81130e5202aa089c1e9015103f601681110eea044c3ab83810f3e40e481a873f04d21bcc5ab8b73151e177453b40a98246007c03487570eea0e0401980fb0152192411a8093022211fc07f933301fa02bc0c883d9074e076e3828a9d0c5e)))) (q (q (ReplayFast.packedGroup 6 0x3eec0e6919d1f6505760cc815d039a3e4a0aec15d039a13cc33e84d3050a3d5413481591f7113ce0e680d11d6d0b5e92f90c124324d4c1eb8241023e06cc479884082bb13cc0e682d702ba3eec0ccca3f0c0505768f8817702ba142445b866a82bb081415291f102ee07347c984a502ba1bac25583ff0cd615c40cc44f385ae13cc040840b00523f9a279c4ab07fe13cc301850901ba457444791852172535a279c1cd1f760204205802885af03440e68ebf05ae3ada278d1a128a5139e333926e8053073406380291eda139c75644eb83224762273c06507fe3d547b2822d28a613aa014c4ab07fe139c76a851924a20ae4336880f261a49dc42c901120863f7c8b08191037a0a2c0148c2a89cf0ffc27384f124a219b4407930d0cd513c633e84f289cf3adc1eec8330c0508a63a881e2839b034411481cd088211142788445088210fc8fb8ed48453139c114819b07ba148c33886f50a42040485d91d524be122426581a521e23b6c1348ebe8a4308a40e685208a4b44b4087452387ba139c0e682291dba148635984f3a5b603de01f88b3116208f43ee90bb113605749ce84132182486428380f687bb139c11483dd274213cc76a86b30a334d4411e901089e749ac1ee44f1a4ca3baa1eec1cd07b913a611e901889cf139c063926508fd139e27384e925b513ae0ac8f7289d3031c27381cd0452066c02a88b310621f747ba93a10dea461c0a484e91d56012c20885032bee043475480db02ce10dc75744e991661f749ce95950a06183a273c0c724ca3db2184c3250f4107360689265085e073493284e707fe199c184842b1db50c26333929506123afa273c4e7036317240d844e787fe199c273842b2085139e33392951fbe0c262b8830900590736932867d0452134c0e684999d5a0a1476a41cd8cfa1acc2698499050a37746ec81cc8933031c7b64491a78a42aa0e6c5c90399121e333842ba676514a192c4cb085508a606883250452124476e432584520c940688ede864b08a49328325088210360688ed4864b0c0c06380d11d5908a69328229090e134c24c840d090e08a4932849900ca111407684ab1cb2411c7bb84e720361774a2c93050c4e223c19c90bb1136430492f81a928e2047c192911a89cf3ddc72e8e59040a075c26ec4ef0059075e01f8065088a4b140eb84308933031c2229441116a1ff445987dd00ca066c02a83ff04260c0c7ae944d1ed908a624392650932031c11442438306090a114c445208a39547288f7504524ad40164499890e418a248c0550336031c8f891870516121c247cedf062f3b2418b8eac890f467403280550336461c14591f1018e123c2438f6d02264042243c055033647c4063848709223d9470c8e1d031912460328445007e021c0a48dc7007e019422284ab07fe0a0c6fd92f7116a081c281810d01b61f82247c19b23e2031c72c901b208e3ddc10dc21b25b5121e3fe8a0e88ff11042228eb088ef0a8c984444988823cc2217c44514b5073601f81cc885715e433c8364884f22c416a440d850a411a09ac03f026a4f320b0c04b08820584204c4ab0882012c6fd440792223d42202d19d208d08363c8820d0d19100e8be893b09961b8c90886210c5a1edc0a085630b46159a0cbc14d01ca065c4b643fba5ae406a1f2c0971cae4b5a08bc4ab022e4d421efc7510ea610aa1eed26520890f66265932913410f56337887487a301aca2086ef11624b1485d81d724bd0f3e00d9272879722d43fe8065007e472445988b10fba226c2098b79085d0f26265837107710ef630d8dfc8773132c99390d906c90ed6a0f802c876719c426590b124e21b8c3d887b70c3617ac38f876306750ec637993be875f014cacd8515029a174448243a7916212321d2c5c91be10e6e0d282b32261056e2e484da802b00540ad4385802a2aea1c1c01525c5048600a8120843b005410e4381802a480a1bbc01512bd0dc600a92de86df00548ed4367802a434a111c01504450d9600a8498806b005401a43598b364ae219ed17d0f661e1a19bd543103a1232198c4691e510cae1519390864301b4a824319851a44ca18bc06b02250c2625886f3250d02f602580bc842b095410a4213ab3e510208bc2e3008e07e414a83ff116622c44239145022e226c109856f0ada176c78d92188607494494494408513199c25583ff09ae22cc4588859228a4c3485d889b051215bc92f9353023e1b22176c571228a22cc174d52f00590b9651f945885af110446a42d5891a00b2169d28928a50ade4ee88b0856b00b414dc79527aa4d42134c1ab086105968b4816484bb11d4871424b90a638aa121c66d0ae20d5454f82dc847f1114379952f0f224f346ce88b304aa18344138b6d293108f601e806507fe22c4079821b9162086c44d875128e108e63ac9532846b2274ada88a0845b00f445988b1116a1f743fe84130822021c10393a283c700f4255844507fe22cc45890bb11361fbc860925f28e206a49e682bb0d7e0af408f825910ea46e40f1422989560ffc45988b1116a1f7485d889b0ffa4304a38831f0d7e21c210dc03d00ca12ac22283ff116622c445a90bb11361ff4860925f28e206a4043824107ae047c12c881b10ee210447c86150b8a21d498685710365078e40d85712bc5076e01d810483af36741208445279a33a419c86bc839b) (q (ReplayFast.packedGroup 6 0x405a164c4670ad60b2402182790ce21bd47418229051648ac46c42799dba09e4222805d0a2a0524a298609116623bc7f342c9a0324634164427989563b7413c8fba859312ac7648fa504f3111489f4125813209e46cc830b0ce21bd4a1284a10af2007428983bd0771003e25581250196003c7b24125862e12ac1ff83a525720a74404880115be1fa445981251d5a3b6c26781c50cce21c42b4857105923afa092c12500590e962558ec9056a00e41cdc18703190c5e255839b001e0ad67648fa50072017428a81490c1200b47ea81cd83020ec2097c0f100523cc40148467011a3c046e18099099e073479c86710dea509425085f92b9a0dc420f812f22f9073601480cb1d361114233867d02823cdc2de83a1055a337a0a0c445090d04be00e83bc81e30c5c0e680f1074a404482184cb008638dc046806b095611bc1f290450ce21bd409788012176226c05c925f0566069437286e30f6e183430d8621028210cc28e85bd056904be33188c3025e14621f2c4ab001d0e9623580532346023403584ab074a395c80c905d0802132c0cb880115be42ec45980b909b60acc37586e50dc61ec430d8402832f010c0cb83dd91863f9a1e8c8010cc50e96255800f095600b4379879109b64ef445988b11f4a234485d91591c1a497c2408fd5034a44e2078c317039a03c48088043074a411437a90dd005a01ac02180cd1fbe165425583ff217602e492f82b3034a4f2440390e5075e03fc0c981f90fb6036c0b6816f06c2122493843af8316507a1d2d0110086522c1d240f1a34601ac01483ff07a2406402180cd1fce065c4048801109605448d1901900860ab41d081f90fb6036c1d78fbb030e51ac0788bb303d22e3a0cbc6632a163eec0cb80fe87a30e6c1e88043053a0e921e8cfa50a2a00b4a3d86f30f223f540c08198873715ac2558041030e198c9de917b0d02200218bc1cd00523cc418b8f37071f132c01491a31e7211ac0298dc3011a12ac2698151080216f46ab802d0de6136c45c88b1115a42ec144925f0f521edc3d881a50fae08f40ed875d16aa17b45898dfe862f00a48d18f3909560ffc2b5802d0de60ba6a2b93b484df132c235805300d605442de85d303b612043d88b450b5e06940e081c704de1474253925f0ece20442b3889f082e0b96585843285af2c4c1e742b58b6215943b1838e851301ac85d889b01720e6c92f423d890215dc7ce8a2e845312842fc95cd23a6106a10cd17d2849076e8be85e8839b134c01480b101b106c60148f30831b0ec4016408180523a6a026cadf05cd00a60688081031a00a4063847e805306340d880810052134c026819123e205720c6c081085e00a4026819123e206c404082051caa4114728818d1db906c60d88081085d06c60408029018e07347b681b11d59073610281cd05d222cc3ee86031daa38d471881da839b07341028eb71be637bc0eb8fb2810300a44e1843f0101045e3db86e48053034408b842f005106662b593d52769045e0688029088a045c0638eac822f00a421f890d088a045c2fc8edc822f00a422281cd0cfa045c75b8ec90a9e3afa08bc0b1005210fc7098503088a025c25583ff032224f4145808d1b360c5c3338edf25ae00b476d879125d90206a23802981a206640638117010208640148f7484330b947b64199818e02047b24161a9b63ef208bc081022e031c8ce8f74822f03440638ead009a031c0c8893d05163d941ff8065007a121c7b981bd25ca30ac1a980db05690206040804d02aa073408b822903320f440b08303208e180c10c82d7111d0666359823d1f4a06648084229822e0204144806b07fe0f4401e823d28821bbc4588d9d01e608a21e8c30320350a2608b80810d66102c046852100760a2411ec23d05d10a2604b8e1d1c32387c96b9017020a514a08bc081009a064405883d101a224f4764828b091e365c0e68eb7009a055435981f9022e0a220b0cfb31f7a17740b043d181020f440688ec887a30b94206408187ca01340c8806b010224f4145919d2032044c83142d7a176226c16b408187a20734040904507ba3eea1f2c3fb07a21acc044919d09d2514c1f2905c87f70f4435984ab07f6411407b84d687f70f44040c08100510f461e880d1233a3b721e8c0d100523b72176c61b0cee173a15ac1f92b89075e2e481d682bb339c7ba404d809a13cc0ae84ab07fe0ad41e8944709560ffc1769044856b015c2a180ff056a0f46a238fde856b15c406e91f102ee4e845ae8404811f067c0fe404d89e6057402680d10a46023c7ea8fe71d7e0ad40638f5c856b382c046809706063fa411e92d728a63f92047c08f07fe05f4046809708ce384c28188b7018e377c7b98f7525ae084c7bb408f811a025ca0e808f1c32387c70e8ec9202e406401d83d107f5023ea0e806b09560ffc15a80ff033e24f4145808d011e044c82e83e520c5153e3da8edc856b05f42b882b48a4712ac1ff9011208a3b547ef804700ca4a12026c4f302ba148c8d1804d0a8603fc8088fdf0a9e15460658f6c8a9f0ffc0358cc88a87067cad744f389e605740e694471f6513ce27981cd018e3d52291d19d00510ade15b945289e703442794519a3463eca279c15d039a0ffc27985190a42084c7c94521839a025c7d9808d1f4a37d47de823d28a64b5c7dc4519839a3ada279c15d039a) (ReplayFast.packedGroup 6 0x9b4028846f02a2284c98d807107ee0bbc1a8415782ae41140ab800b04da022404084ab0bf6411c37a8197087e05ac32b80ff0c1a062c149802d01461e5440088072176226c872941f0b1e410c2b484cb01963db4035925f0866069428e9134832f002c2fd826d0102065c28c847701fe062c14980a315be0a0a0b5c26d0dea229c10085fb11c601441518af5065620548e3929b05f21e6404a871f0a92154c280415783ae02040228441001609b4028820509560ffc2fd830300d60bf4af681770516471c11881f7020242ec44d87db2182497c90c82b3048206940ab860d02d61bac94d88f502de519c7f4430381021104255830301fe0a4c4514303801609b42fd8441010211dc06591b71ea9065e0cb808083af020417e8441001614448db816383163f9c7dd80ff02b30514a44414190660e2a09ecfdf291203fa08fc13d064d0456794854b232d03de0f48d28810f1ec408a4081828200a4043811f001608146de8dc11e62075c014844501021acc07b945302b23cda0a0c087023e002cae986012b3611140058205005236f46e08f391e1a00ec2e48162823f0504043806b005212ac1ff83031e62110401686f32a5e10c496288b311620f5c44d811f26a50c0e0a0808700d6020400580291e723a6c79885fb0dea09b423784410606195a0a0c087001616dc28180810052050474d838f1e6e00b43798cd511fa4ed20a0c00b00523ce41988e9a810f00a478080870cfa00a426982851e62021c18584670016017c300841f090216dc0408201005202346e1814122fa0b5479b408780523c0418584450102002c01483370102111435980290956135c6de80871e6103f6a5080fc866f0224100805f2ba6180423385b7083e3744acd850322fa120478b82d51e9a22dc0bb817d03123c8c81c835d28f90c2e014830b1e010c0e306803085ab16f43d89180847f1454a7a4087807e019422284ab07fe22cc45a87dd05aa1ff49ce84130062021c28385051e3506a617b819d263e043c0178503298235520d0c5030abd04d62b894f2810300a40408f3a823f047c333914524ee07340d04081826a00a40d484411e6206a4222823f00161804040826d02a2284c40a828b066e00b20d4c1a9005208fc1818f00835300a40d4844529f106a601484d3050a3cc4065800b0c02017c11f94411162226c3308029087212ac1ff8e9b035214741098f190372119c20f81cd08fa06c479b431783260d740b8423f80523ce20d8c4670b7a57cc20f4135826a00a479d4135826a06c40148449005212ac1ff823f1e624944336880f085649dc3ee94fd1e6d08fe0148f008363574c005401b80364d5209ac0291e760c2c11f800b0cfa08140d88dc7026906c600595d3036108fe11f830b8196020216ac56f07a90ad62f8841a850712ac94e427989420d9a134cfa52bfa3f5210dc5710fed08361f590a683c7290c92f40198bf21284233841f003a0064a1285130ce20ef41e495cc824b0a3c9a0411d828617a2013d4650dc5002e014800b024a3c9c6de804b03c6009c780811d041a3a6c01686f1043508363758029088200b437892db1e7622cc45886710fba475420886030996140c7868f3728f609a478c411d805212ac22082830bfe047445885030a123a6c44d8f0d08de05449a9947b0a3a3c642af82690b7a3cda013c00b024a00a479381e30096370c04684410956032c74d8065023a1bac01686f125b6481c01880271e7622cc1e581290c1a1d9c2a28671099e1f743718603057e48cc78680e3837e038c03a8126823b00a402584ab1b8236f42208283081217fc9e688b9116222d42eb85df0a0a142412c8257115a226c3fe81a9268604740998823105a00b448a902312561eac3c587610fad078e22080291e7228fc8704125801611040928e1d1c32078c33e820d1eca46dc2888fa51faa20cc9cd82eb0a0651ec764420d83c619f40928e191c3a002c06582eb1d91078e092800b09a640641428f65039f0a5caf64125801611042559362801f0fd4092400b8052003c16a800b1e4e073c74d80291e76083479c8dc70052509411f8f370b7a128423385f9083e005c01e8dc11b7a24946ce93cd03c6183412a8f012ba21964a8484cd038a14ec890423f888a0c2a106c03d088a00a479d843928824f344598827005a0834ac841cf80523cec8d18f391e4e032c5b08f00839b4c34a3b400b85aa003c005901b039a3b7c02184d3062e3ef48c69063005a1bf414e823e839b468c831901b008612ac0e78fbd0a2a51ec01681cd1fd1073e80d91a320c6010c255839a80170b5400581cf1d9212ac18b82b51f4a463480c41cf80160b540078359008612ac13c83a51b8e010c0e743a5a31a00a42228e63025e027a13cc46709a63b74222827920ba16f401686fd09de356218bc445032f12ac89f400b85aa065c8d190190196002c7b2419785aa032c8d183591eea56dc0cb430b8cda10aa0e7c28f039d0b56808800f208e00a479893c9025f2b7c45982d481e30f8c05c400f801e04bc078855109563b54808844500724faa092d2330599003e09780f1001e04948d182c981963dd2092c08908ce0b2409286710dea509425085f92b9a144c20f8019003a0ef41e48f731c9e133c1b8917c824b02241648125008600a42558edd088a0e84448412588ce40647b28e1f024a))) (q (ReplayFast.packedGroup 6 0x37c09982fd9046368c87d891724450b962fc959b0101099e7018e010e3d083e15181cf005e389207cc1b901f1047e00591a3208201140468081029a11bc08f90150bf609b4a82816b1b72205481a802d05c20a2cab6879511024154092d2951fc5047e00591a320820814092800b01963dc4035846f234641040228e47011a020437a8801100e42ec87290c10566047c011806f076600b482a83af019a40d47f1819d029651bc5ba411f80163dc485d925f034a01ac8d19041008a391c046804f0dea19c4a4f811f04ce4154066820f1fc5047e85d925f034a4304159806b096e226c37a867109961b8c93891d50c1a18843db843f0866246c28e811e85af03940c791dc841f44e401a8489247600c20fbc1c71231055e036826d00a201dca2f408181021bd4338800b07fe0b9425b8157041e061c3318801100e42ec87290c1208207dc25095cd1fc60e043c482d720a9055e172806b096e02040058425008a02347db81870cc646dc8f68509240a200421f80ab0ba2069485d90c10566055ca35905482af054437a86710996543c2de927105f20bf435581570d4d0b9604086f50ce2002c10781870cc6201c8728f710132133c18582e520810c2e0058f710102083c21291b7019602aa16bc56b05ad0b96ae691cd0f1215a416bce710b2109fe36d92330ece194a129c3810b7a06f417c4241a91a0b5c0ba40ef864a0ee2040c253001609fc11f820f04824e8437a867100161424024901507d23b64301808103f2226426591850ffe415417280ef23fd0c0e221808085fb132c1b2891916aa2c4c54342f989961bd42408b45123216c45aa87b10a4e2c4c2f5865705df197431088c885cb15ac97d429f82ea07540b9427f81a208fa129c00b047e031c7b84241a33a410211fc00b1e69083e0058fb683ef42e42b88e7f04fe21c20d4c18306aa05960d5816482c7066c8f8415b829206a20abc7b7026b1dd476985a9026a18a48b88560826b0eeca6640358136039401a4081a3aa250a018d5c90dc500a601f92690825002e25580810062111401c800b052e2242005c00b02c600a2005c031088a12ac04080650052002c3008135030e198c4968801100a1bac44d87fd2bb64e5a09ac00b0052574c7dd4031801600a4ace81351d6e020402084ab073600c20a3c149047d05060208b8282030a8c8c14031826a3b7400595d3005300a40ad81470062020400581570052056c0a382e5006311142558081007201ac1ff88a30202226c07983df00623c240a0415b826a3b54040844105fa062c8db81351d6e0a7c07f414782b60202014c08100520914040814702b7111425581f6828f056c1208029048a0202014c0810016051c01481871f66055e0a4813c8053020401481470956056c01c818c828f00a433e81350102134c2208285093246dc0ab829f1ea900a6107825305ca05dc04481350102002c01484ab0302051c222803905de1b0444842ef888a020400584ab05464a649e1414780b63ac46cf8ec1013206e48dd80e529121224a37813b028e0bae1c182cc85cb0bbc0404253841e094c14fc081008a11040bb8135001612ac0c088a3051652fc44c87ff27863afc137c1492911094e220808109a646dc12982851eb1094e0408135088246dc75b814f00630194040844100621d44175420f84820204255815b088a07de43590ee82b704d476a41578956110404092f31002226c1ef8adf1166201444987fd23fa51cc03282530d6904d6005815b2b3a07dc005826d02b6055c0408145026a05dc10795ed027b062c0c0813c841f0a2c14f94e501fd04d604082fd02b605140058157005212ac1ff820f01fe0a7c3cb80a3100e439495d9043252a04d47ef420f8cfa52243608fdf0cce473c05141f783ee002c0ad8081028a032c0c581810d9507de005815b2b3a055c04080cb03ee3db20e7c2f7033a4c7a0adc08102b6061c005826d039e11ac30088e3011a056c040818103163e4c07f81b184da05440cb83cf28dd056e25580810362010404f8adf1166056c0ab41b184de01ac0e7800b0c0228bc23e846b276609b40ab8051010212ac0a88a13102a0a2c0518801100e42ec44d90e524be083c0d281b1005a21247dc426f82ae020425580cb1eaa01040c6406984da054450985651b722054034868f0752281a107c51d0a760b920e7c081041e0bbc1378157039e0202137c20f010209bc177c1871f6509be10781570cfa02042698285030e3d52107c15701020bf47d98081008212ac0c641f78b92083a0b1d59d0015055e00581630c02566c0fb815701023eec097866282c707dc822800b03ee02040b1824185fa02020fbc1f704de055c040800b04da17ec23b8241048a020400584d301fe0a4c19080a325660e4a120c00b0bf609b423b8081048209160c580fe8483002c2fd826d08ee020412080ff0cda0a4c2158243048909be005833104de02040c3800b0bf63ecc005826d0102032c7aa95ed05160b2640a95e884df002c1988157010209041378041013e200485d815724a21542137cfb3048302046e3820e82af055c0fb824120c5058e0c3818102c50906120815703ee395c044800b00a202042558601040216dc2008a2f2b36140c2428fbb28d609bc82e4283829a08fa120c15703ee0b22118c515029a043a0fbc3310015075e4cc8c3a832f) (q (ReplayFast.packedGroup 6 0x3c14d82a7086e129408f8035047e0d647768eb90ad63a0c8c18dbf1dce17443c4835686b30d64007429b849a0a6c01a811f1dad0a6e007867d011208fc2528671012e132c1b285770ad20c941c08367049a047c01a86f5264e17ac66183090e82108c07f8f6f1fc240fc016818301560a6a11fc367049a1bd400780350ce20e0c2fc91f72b9a108c21f87890a06413411f9452870700d47b7904d1c7a38e481f81ad88f606b21b3c0c7001d0d8e07f81891d6d0d6604b84a523de131c33886f50c3e55f21a1c17d05f90d064f993fb06c50cee03c8d910a7e10f219bc1c70f6e16ca168c0550336461a12cc07d0061093637a833704b2003c04b84a523de131c33890c90c3e0b441268030866f003c04b84a523de096403c82d1898e187c715843d0efe2b5a13cc1911279096637a800f098e19c404b84a523de15ecad0422d87d64b02007c00f006a412ca2786f5098e19c430f8ac721920b0c03e924c845301e48e1400f823e003c764800f1e4e003c01a9013001e08b4a2782590ad612b426390c92bb2187c1598f691c5608a44154259abb25144813422d8072003c22391b704b212b4a298891116622c41458adf0fba42ec877929f273a104c0bb818b0a06174413c90c90dea0acc354929b105608b213cc2d104b3514480b422d9ea63d6c7b381490cca5632007c22d04f2003c08f8ead0962131c19b856b2192187c1598e2b0f52493422d806104b2457a19bd4511db508b6116800f098e0cdc2b590c90c3e0acc71587a9095a0a3c12b89bb100210fc45482a922bd0cde1168279001e131c33e80890ce2432437a95d905664c9c19d83371056254c2d5433b867620ac4078adf0cc63ecc0429042867751447c04337a8a23dca168c56b095a01e4263861f278238ac21e843f0f5214743f984d684af010c0fc828f1376224412b8808855314742cc422d845a09e6a27800e84af11cc8b7422d801e131c33e80890ce209e415486f52bb2187c1168ac704ae187c6d984290ba2493422d91f31bae194a154c2a928a23cda154d5d905521bd411642a988f637046de81ac84f3047c00784c71d2612c4864861f056638ac3d49451249a116c752806122be15ac12cd33f0a3a4e0212bd4511e0908b6781822d28a23d0a116c0630962131c338856b219e187c1598e2b017208a63d488132176237c458859928a6147421f915e840f17c469f40198312507a007c11f067600641148207088e08b437a8035209a111c8db8fb5099e19c4993867d01124a547f0929f030223844038adf23fa140c87288b3066e003c15442078676006402184cf013200d433886f5207e081c8c681871f6908b625693ec845300d476b4207a39a57342b4840e8033047c01a8f33040e00640a78ed71ede38f40558fe1236e0b4494f4019823e00d47998207045219f4044903f209a1bd400c4229806a010c7b78fe1264a0332103c035040e08a482680ab236e4a547da4229829e055401a8ed71ede38f40d64207806a19c4103903f04f2413208ec5bd0239081e01a80430ce212b481f856b0dea081c44880a1087e201c8728228840f0a2c74141ad888e0ff401e806328a645ac45988b5045a06b40d787dd0ffa4e7420993230a0a096412b82070fc9047e065811e867700d479943378ba2164a198c28f1e65047e0689239023d0c86016956d20a90c7e1479118862706049bf92f486232b7ca3b904286170a3c7b242ff83164efa08fc035023e412a17cc2a90d51047e01a9013006a468c799903f05fe3dbc37a846f008a19f4044867109620c2c1458e3f005a047c7f092f50ae20604400880722f627749df90e50f121f4c82695030d5a16f47da82f9033a077461d430b89624d0440390e51012212c0a8846f008a224408f8fe10ae20604a8193851f6a140c027819d029b04344e88255079d047e71f867d0112047c0a68fb50a120b9217fcf33207e0a3c9a0880721ca19f40448e3f01fe00b4ab68795209a38340a68fe085fb15ac54b93b485cb4134a358fb485af12b42588f848277016c17b819d02764c72129c56b25f108fe45988d12a6105fe022817e846b0a8c9b442038d4a0dc489641a98ae206049c5416b9eba3d540bd80fe829b11bc129414b88de05aa06fca13293e0d0a01ac0352742037a085c149041d02060c18f20806b002c04080df0296109401a810b20a900d6259800b02963b64032808101be10dc81a80550dea1094063819b1ee200d40d48fe282171294338809709960d9437a9327064a42c421b8055018e05240cd84950bd6330c8b88524806b052407282d702160c541898767068201fc01a82032476195206fc0df047d003e09f84cb029206740e285bd021e07d4178800e81c7133c37182bf01c648ca0a5c00b01be034479a411f829a11bc072804f0dea094c304818f0a2e143c08f91a9029651bc38f82ff2636186c5898e2b09124f1208fc0e5029a013c0c7810b0c12143c23791dd243e0c54188833b0a6a17ac2b2857f03be44e208cc3250bd6460a076c0412a51037e08f800b0d663b6417290410102037c80a828f046a110c01c806507fe4d0422c932f100a096428287fd11260e441c582070fc2046417e942081bf016c076844300ca002c7228e41029203f481a818b25e651cc8fe8801100a140c28290b911361ff44498609164a0e4418f8fe30672) (ReplayFast.packedGroup 6 0x12049c8828b079219f401a842b2ba64e8404a80e301be040c1be81df03d2152c2ab81710186089408780910811030e26795070186008c00b810d0d2e094a081c6710dea003c2fd86a709020cac9c883c9006a4e84453837d044a077c0f4824d02e20de421440df8516025406f80e3a10e3d2c83995132119037e3b3828b012a27cc267932700ee026406f821f044e194431d86e3158e09fc0a181b70242038c1b940df899e4c9c03b8767037e1d8c4f9820101be155431c85450ab607d407181031b12068a06fc4cf264e01dc0df82010cae1b6c06182cd0046005c9ac87b306021c7c0a4850f021a07a4ab14095824e02542398459206900ce00786f527220a2c00184cf0ce20f2433e803508564c9cae993a124e20b04019811f210e3d2c839908d095a228c0ab8ef28067000c2678e2b0c761bd493882c10ce2003c2fd86a709024e4419583c90cfa00d421593272ba64e840ab82c1099e4c9c03b82010ece1d8c193807501be03ac29585010aa600ca06fc4cf264e0c9c03a828b01321c7c3c3822306ce006c0e4816f02ee063c28d825301be049e779907281bf34f404a84590a123f1a04ad0690f2a0252001c0df0dea19c40a584cb00060f6c00793a1006a0f2433e842b0bf60ef409383f9068e0cfc1a4935914260362093c6f50ce2132c99383db040217ec08082a306560ee4240832f045e4b7411b853301d607042d881f1024d052e00786f508ba09b40a5838f88de229a1b3c783071d0d16244957c847b15e411e4211868a08421aac4cd084904062fd810085ab15e416a40c58eb603121a0c67906cd0cee264833a85af12ac16b40fb813603ea197c33f065d0c2625c843a859718ac2f442c38b7a0b2a14fc67d0741082e1fe915c82ff062c28f414b8006003c37a85fb029605fc9d0803507921e241f3809507de0d2c41791e50dc218e406c81511b720b8479980ff268220244418403072d05fe33882a30f3223d485483bc8297000c00785fb27421bd433e8035079210ac338832b27221a9c23e83db264e396c4e68a8326b20364028945e8007000c06fd5d3001d02567a0906920da0feca0280a28007003c2fd86f508ba09b4a52800f0bf619c437a867d006a0f24215845d0296000c31486a709024e84136929300a211bc3b38151012a1edc98d40958ece1d8c23789f307ce09b4028820102a236e41e78a1326360b84347829f00c21ecc81f871f0a1e04340bb80951e664d0440488011106037c7c582c32119037e3ca956d072a0d547ff40959e7e3df481b8fef008a0332001c00f0cfa00d41e4842b08ba052c13685fb00061cdc237842301be02543528308812b000c007867d006a0f24215845d02961cdc3d0877b0ef217ec37a826d252601449d0846f08461d9c32b86a501be0dc425486dd08de0f9c0a88095079e4c6c030829f07da40fc0d280ff1e664d040bf88011f16423410582c393ba40120bfd341100242ec05b956d1f09037e1368051004200ac06f82328007003c2fd86f50ce21a9c23e84811c9649c471582c305661c2ca05863907661e1c00785fb0ce21bd4353847d08ba00d41e4800f274219f4215814b07ce17ec37a826d2526014410086710ec6054438f80951b720f3c030868f0682143c0868177000640fc2248f4b02fe4012224c3e700063ccc9a08801089211fa001cf3f1efa40dc0018fee8767132c2408b450a820eca23fd56d210111ce22c825f2ada3d1222ec00f27420362018c2650c7600c21f4c3e90302061c7cc424b8dea19c412544458852062c222445984be3bcc2238ea11dca1136149956c889342ec99f87e31ec111160c18f1e8207006c081868e8873062c8bd4431849a00b2131c4cb089a16f45aa891904c51036a8486db081910be6ad8d390f96357a215c0891cf510a679f81811fdd10960e291348847014440a9110882f03ac09343738346102434b8c2d188a0dcc61c440f9dca471479f440d8b7a4602204cf3f20d246dc7e040918d2e0242202c52b024d094e81f904d04a63ed21efc3eb00360f7a201c2451e650fee0c58f4087d7006c98f43e99e2605f478f42e585ca3cca1f3c0ff05263cca1f2c7570efe1c7c27f84fb0ac50f7e0b6869687ab357c6ae87c31ab50f2e090853487931bd4338800f0bf6131c30f944f006209948f943bd87b60b0a1ddc07308ba44421dcc671264e1aa43cd888c87670a6c3db85b887530d1c11a43a5807e01240228e94873706e40b7436da412496c19340f781ee350c1b68d1287270e0c79a437f980e336c60542df837251f40b6857d0ef20b7c33f801a86f30de462d8cff06fe34321c7c9f327f643ca1becde106fa35dc3ea8d4687070c84820437d8fa61f3c6a24379988a30b41bc8c1c8123024460c8c2906e6306a1baccb50b1a32ca0e9c04503a50d9e2bc94c286bf145c08741ff80b6026c07281ff21550d666a490f91aee1f1c6a243578eb648da1a0c29b264e36241af834080f701ec8bb42c39c960b0c3724081810240d214dc3eb07ce1b92105c18b041502060c58080849b310461c87d5188508fe7478d7f1ae21f2c6a1420b83063c9208cc119199e0df468583751a39047e6a685a11a96082c3e78d5282330fbc6c18cce801f00d4126904b001e00d41269012801f19f4044800f05360a9c08f84a50ce2025c26583650aee1bd49938118823f))))) (q (q (q (ReplayFast.packedGroup 6 0xcea025c00320b200d4025808881bf111c45140898006411c07f844d018e3cea025c0350006012c823808901963b7a044c0c71e7612b4ad9404b806a000c025901b018e3cec2fd810b01c5012e0019046806b00d482a804b011200d482083fd0ad63dc425c80d11db2018c1d591f90171022601a808d001e405479a8f710096091c820404b806a000c82c4035800619f4044800f0096037c82f86f12086405c7b984af09b622d40688edb088e00d206fc0df01ce00ac7b640e98cda0ae4203831881cf19f4044800f0096037c07386f1095a000c07484db11662164078831901fd03c63d686f1094a000c1b582a7092e35d40f781df03e62f8464c8d4f023606bc19a83f1111644a40998137088e4eba074c6f1095a4ed445890bb01a23b5403180f081cf00ac80840df809619f4044800f000639648238f7720360344074404b8cfa0224007800301be039c82f90171ee6012c3788e071e6d039e33e8089001e037c073802b8de20ff401540eb895a3c9c2b58045277e184400581811f4a404c1108fd481cf000c80d8f7701ce000c0758f3b01df002c828822106263fa2075ce5901d339740d68ede81cf000c79d80e39dfe3ef206fd0430006411c378907b09b622e4487800307c619b47a840c98ae25602062c7950871030ea8590e7075d024e25e90bb125e5512038d34f27c64c1a01ac06322e6044a015c66d0399006e6578cbb1979003e001801b12f200ac04b84a523e24e94152841902ee079c0c8819b03c2075438782c721ea0fb401a903d01260c1c2fd88f506e21c6c3d0822f25ba1cdcad282650ace030c21f80710016003c7e4817b2009024e8cb8e430eee45c2038d079201a05ec7e840358056106400d91f1094a000c38781e7054a4e944bc823f0eaa1cdc2fd91de805700b406c801b006a07cc0f381ed005601c4049826d000625e40388adb00e20144001955d09a2038c1f582030191024e0f681e703e61e6c3cc82f7041e10b40e7810f0c0e17cc04980e7018a2cf2038c0fd00e100d606c8051003600ac0a2803500e2037a071c6a106e24552038c7370f421c5402880030bf609b4a82846f15da01c4a304035833a0a8c3cc8035041d00ae06c80df01b2014400d80030e6e17ec13680e30546072c352868f0f4208cc3bc802b06ca0eec26840e384da0b2206fc26d071d03262fd81388187116c1ab836c818302ac8204095832605c2048c77b07461e8203bcd3b1ac21f2c6b1403585ee55ec98f810f2ac20da427e83230c09006eae99391054a0a2c195803527220a942fd801500360362036cf3b2ada417a01ac02d01fe0e4c005903f1e6655b4826401b88be014413692eb114d005623e951a801f3e0c83e82b71ff5000e0608671079219f401a842b0036000c04c86f5001e080404a86a501de1cdc267932700da00548b88381043a080c04888e9038a4e84ae980770bf608142de8143023a04d42b0843f1c5614bc31e832726ae0d440f3869708123c3c6238bed0eda3082060c003003619c437a8091001e133c1e4867d006a10ac99385fb0d4e12040e28077099e08042de82d500662d5438f8765064e08dc17a935908190256001801b001e0f2433e8035085601b433886f50122133c99385fb27224a6c0e284cf0b7a0b545aa912d046e08ba048c4cf0582045a036c00f020212042fd8201079219f401a842b0dea0a8c00184cf0772006c019c52706a9006e37a86710006133c01983db001e08041e48099264e17ec03683f9062a0d1c19f834906964d641178a9b2a0e006c1ce870f0d4a14d410e83710b0245c416f81eb0ac1006e03686f50ce2000c267803307b6003c1e4803507f20cfc2fd834700361a9c240809121e60d2c453843f06924e841f395d301c6079c0f981dd07be253a048c1e7073501b61e4867d006a10ac00785fb0066000c37a8671099e0f6c100932700ee0a8c19583a907720eb419381bf25ba03ac0a184048067000c06580330006133c125800f079200d437a95d3274217ec036809107ce1c3c04a80e301821dd496089f3045a44b410693590046018496e82550c7a103c352821d0b0205b40f480f71a721f546ad40c1879200d4001867d08561bd433884cf264e00cc0078099040217ec938823f058203040f488e901861a9410e83710b020b7c0b680e9046d030e007800300661bd42679271058223a49d083c9006a08fc0f480c107ce17ec94d837f02e21112048c06d0066000c267824b001e0f2401a86f52ba64e842fd82a30f3202443c492c106c20834abd8023102a4b74a37863d0e36030c1f4843081870fa40618fc31e8241b402080c88187097c1d2856b257645ec4698f131d423d1444992fc8123003c2fd8201079219f401a842b0dea0a8c00184cf077200cc1258671264e01dc93882c10bf6050c048826b046e06fc03a852b082d02460a182a3046a471c40a8e53037e1012036c0330006133c125800f079200d404c86f52ba64e8439b863900da0f9c31487a1012a0dc407186a519c233943e68cd880db00cc00184cf049618ec1e4867d006a10ac37a8671264e003c03b8201274217ec08082a3077211dc11a8481238e205403683270536429a036c52b0a02140c1724033801e000c37a8033099e19c41e4867d006a10ac993809100da08340ab4091801e000c37a832b006627cc33885fb0d4e) (ReplayFast.packedGroup 6 0x256c403847921ca04c2117c00b09b23ccc45988b10fba180c786822124a63c6460489dd1e6d08ae005903f24a60c449e44215895e3dda106c0ff008a403ca90815d11fe3d920a6c26d0bf6108a0a2c145029903c6005804501e20f9c6f840f180163df40788f8883e748e437e40ed833a013a034c0ed234601a2076c0ed00d200b49298034822f22cc24640ed80d2468c0348003005a03b408b80d10196002c81f8f6f20a23ccc25886f1008a07ae00593bd05fe4efc7da80ff030207aa08bc0ed2082412c03480cb000641641d58f7100d612dc0688f350172203c56f815925e503b6034802d000603b4005903f20a2002c809848d1166034456f8f3306624d02076d04101a23cd403490150196030e7b88003048e4162034c069022e030a034c0690186034479c9019008600b482b80cb04563dd2061c20d00d303b406195e700d105660c0818703163f8c7db8159206901a6016806901da032c061806f02a2014c0e0406f80161bcc7998f6f09624ef426d8fb511660a0c56f8403132901a607680c303e6391c2348151011a014c01686ed20b208042008a1304da18042db806f2b2e42b4acd94990a7645f42a6876708fa01a486b813283e703b401687911e6a030c0f982831f6e549433141f3805a1e443d39035031608ba061c0d101da07cc22980cb005a030c379805324a60eec0cc82151e6e1e4426d88b311a254c4281893b284611f431893d083331bcc1188f65202e1e442588199277a06041344231853a010c95c8df115be51dc7b941f3818607cc06181ed019600b4061829d0086002c086d53d1edd030e01680c304621bb491c90588187412c07680cb1ee201ac25b846902a200b43c88f35202a0a74723808d00a64ae44048801127e212c85d9543017241641598401018616f426582890dc61ec430d81da818741542b580c321d240d40868fb68463405479a92b9101224fcacc802c842b12c42568f04821b11a40a880530a2a0674118893b021a0b842e88215079d04f623c90e881db0344076813d208a0574119800b022e413a119d0190016413c79c8045005a08ae91c84ef1c0d04f6119822b01da00b4379855102a23cc425884db11662b7c7309119014604f47d94233845608cc02880ed02a207040f6423381da08cc142805102a2070411ac00b1edd08ce0228185830a00b2115c22b1e624044021948b01da00b43798df10aa108ae076822b1e4e17740058f3324723cec14f926284570a14076802d001608cc7b78f65247208ac7bb4233808a061637982971be1030606084da81db0344016905720820a147b88f3504663edc0768e47011a061c2848669202a0614376905908de48e40d8904b1fc612dc3339318830b142414b81870f22446412d880708f254e2076c02d04663edc82b90411e6a0a5c81a80ed100e4394402889303ca41640c287931c8e023419094630a12532c2c8843f24c217442b4901504c60abc2114233846606740a290411e6a415c14b810b009e4052119d041050a3dc4016905704661bb482c9239209612dc79a9057052e40d41c1929504ba3f8a119c02d20ae40d43c98f35052e37ac820414d85ee0faa027d341100a224c404884b009e2474930843f0a0605320b8c47902e1042e0a88a130046042a117cc6103d235ca116c3f707ea0c9a113c3ff096e438a092c187030204947db42258cc24c62111c2fb06bd087e7de8eff20bd03be7bb80ef20bd08760c5880284333b7482b84ad1ca239540ae9045035a11ec223935b007e40647f388b326e6015c3ee81290c064e74a918fba841b415c005904e8407498c17e828b04e907ce005901283e3252c76f41efa37e3ef20abc66702ae2e0a0f6c00b1e6507ae0ac8fe083c3002c07f84030f2e06620e5cf7f20d23fd49ba880109ed072601f8df8838309b4576407f863a0c6c03f8376837f1b044dd41bb8ad60ff425682e8835f159c0d78564836f199c94b41af89f20f2a0b8c18723da14248b1416d9002201caa290e50d0650b20abc0070399052e33081cc827349142484137833a25c209ac89b086502560dd835b012904ce371829b14d1049e1459262824314341a784510c3e131c13d832d086a14ec5738271061e295c4428344823b14ec329411780a209b41dd410b828a073a081c6730cea0862048c7430121039e01f84471bf5030645c88b1121e22a418440898d861662025c4c900f21eb425688b101ce4eec45482b30c1a2cc42cf843c806b012c82a8035018e012c79b804b20860224060903681ef11c48bd40c1808a030437880f1895e0bfa044c0f1095e00d402580f70112410c0819017051e35ac0658eda8207012c9de826f1f7103de0259055009600d40638f3701e219b407884af0096410c98c8fe481e3012c060c00320bd022602580030de2417a025c089006a03dc044904107fa012c02280c1233640d2060c08901e2012c01a856b20821894400888f0181040631288ce8183011406592f301421844060817705160a3c7db94bf202903de0638f3481e303c401a804b099201e43d6856b07fa12e4336887511ba166422d925881e3022482040e7899201e437884b90f5a22e445893bb121e22a43068f51087a11e41544089811200ac0254089806a012c3d686f1000602243df93ff03862cc4071c00b207d02266ba84b90016136c81f93bb0c1a)) (q (ReplayFast.packedGroup 6 0x47341b883e50afe1e1401695cd06b20f5431b8a9b0fce08b41ba80ff0346020c787412183023f52088c4a10cea45fc15a40fb81f203ec1249494816702cc269800302223dd41e384a3011a04847ae84511c2600848a085031ee617241a18f548243377c2518097011a1144442890d2c2e41aa088c063098e134c00183c700b2128c04b808d024e059c145845104f6187c4868e13086a14740109141080217442fe850320d604842b481110dd60acc086933f1fca41747dc880f02fa454a0b4c2d3269d059e26380590946025c046893d03ce067c0cd80ff08a20d3c4868435080248a42fe906b06e20c143c28118824f131c1e384a3012e0234228827b121a10d429485fd19a5043625893b5029a22c2059c3c7021a059c0b48f5d1eee3dd43778059094611441a7890d1eca174405980ff033e049c05741699eea3ddc13c828b22b6498a086c3c7094602340b3810d08a20d3c4868e130ba2140c01081691fd2418c82f80a9a69e203c46880a882d3018c0b8816920b905c60b88fe70dde080a0b8c071005904360b38063028a0f1c251808d04f20084228834f021a417482f816981a2405a086c90d0ba20644145806300b2128c046856b02d2418c72f901b2c2e00f433382ab24520c5c1ae81a503be07640b98dab021a036c4079149108e2594041821682d3018c93181132031059eaf283c682c303dc0164159895a056401c81611eea055c7ae416182b200e403180cd026e3f9a0accf011e323ce49a785c927bd055e0c0818c82a3023401041378b9204da0a6d0bb115202e42cc82b32965052e8d88fa4828b12c410a413d9d3a3a5c0398ea6826f4ed44598adf02ad04c6458800da1760ae40068a8c800f1bbc2578169000e4efa092c6ef095e00e44328b8280fb039409b402188a21314489852d0b7a10d403e8021038e4e341b64117a85251aa010c4c50b7a244c2969021002e00843de878c821b514c57494868217061c07bc79101ee0ec2078c25529c903be2278e13121a128c04b93d7064a171a076c5710cda562c14687e908ea21ca008c571095e19b4afc880f106221d4008816681a30a4408940c188b610d2039c29504b901be85d95f880d310fc6c840538b7a4082021c0432b6e4f1a027c0c101a2013c0f68f34809f032c0298073018201b4027860100de09b407680690dd603aa039c04f00a61804037826d01da468c03486eb20ae3edc333829704b600b2029c0c10196014c03680690dd601cc075c00b277a3ed2039c06900e6013a029c0eb009e11ac8d1805300d21bac80a905700860a7409280a51012201c49f90e50cf61a5434885d108f2272c21040ed833a0512075c04f08d6468c0378069006e0544075826d1426180491288e3102a4d645178197076e0e7c24084830dfa080419e40eb81da013c06580c12346034403486eb00e607b416b802d033203aa076c0d11e6a01a402780732346415c80a9055005a3edc14e94bc81d74ef47dd40c3a1da20049f4406f819601bc060c04f00a601a406183ba80df01bc027806923461bf2037c00300d200b4027807301a203b4005904f00d2013c0688003005a01cc07687a700163ccc07f86eb01d601bc06082b102fd03b607f879500d21bac82b8fb71e6a098414b813c81d7002c0f0904c818718dc321898d08fa4b3a060c03708d205442de8969047a07dc2658073034607542da89f3048101ce23481512b36190c31f83cf071207a44b640519f7a3ee42b587ad258d013e06580d1009e3cc482080c100e601a4375805104564042039c0d1009e030c81f806920823db43758f3100e60544509901105321e92061c04f00164102060c04f208201a400581f3207d01b6255932a809f0344036804f018611bc034802d00061bac075800b1e66494c79b8f011e76119415c80c081d70144034800307fa1bac02280ed24a603ac077810b095e494c9df818101e208847ae410b8dd6381a078c4db11624ef40b040ef81de087a076c2350016414412390128187013c061806c81d315c40c0931125e9030e79a805101864052028c46f05460532027c0e907fa01a4375804f1e72002c0a5404f82a203a403486eb008a013c02881c100163dbc25881ea809f0544074806d01da05747b2829d0bba532c7aa819d009d03b603486eb001603b4809925301d503b600580690dd603b40f9904f2b4e3ed2076c00b02a20674027904f0462494c11088b120ba55dc7f3404f853a013a074c46f20ae3cd47b88e4700d201b401b815101d2405402881590382042c0d892f320963edc7f18807096e4c64872817081d3054482b8399053a532c0768fb680db04c40748069021a000c375806d1e02119411740e980d20434016800301fe1bac098844101e23c0479d8f3302a201cc9298a131e6e03a479340f182620434036c15100d200b400186eb01e201cc929806d142603ae075901680db03fc147950b00da2b7c08b41319e6a04347b880ff000656ec82c410d82a2043409880690dd6061478084b1045d0616022820d00a20704005904f1af23dba086c13108820ff403486eb021a3ce40a5cf332472494c79d814b1e6d04360a88441008a043402881c1209e06147b7410d808a110403486eb201e4d0456f88b3046200b437e9239021908c682793b524a64172098c06901fe3cd482b8297008a1bac0c58797014a) (q (ReplayFast.packedGroup 6 0xc25280c7028a007c82884c5106a3fa40428fbd0c0614240bd817d0416225497b80c181fe197c87286eb054e0dba042c4d30006002c0289050803f134c0018007088e004406381450016165401f801f1ede38f471c8063010a3ed43018509111e226497b90bb0ffe430c99f91ff057a0aec35b812d02560c34421820b036502162698003028a058c21b9295202603fc0768fe0803f134c00180070022031c0a2801f1b8e020a028c08d009713140608084803f20d40088007088e007c093816a803f377c04680848023001c269801100a24ccc01680070816134c33e8003006a3cec3758447256a3cdc005801f1e66012c78040518022001c2058051015a4d6c06280ea815b134c25884ad0159031601f844708160ff426980df26b622cc45888b515be1f7485d87fd25e6104c2c288750d0a057472a8e5122e624c2028c007088e46dc00584d3005a004401f840b000600d407786eb01be4bdc17f935b277e0a2c28180ff116205dc59a80d909a6000c02890510c4a4132028c6eb09a6000c046845b099251fc03c85d519a2147429885290c4618743198051045a05242178223021e4ee438f82f10f320f0c3894011800e111c0088dc3011a002c79988351e3223540428f0c802300b400384d32666134c00180d9000e111c8db800b007e03147da8fbd106a0042062c007007e16f40e280c501fe53ec266800b088e023494a8149027e067470d822d07ea0fdc166824f0022531c8284011801612bc95a86f1002222e40c0890f05863f82062c00b018a062c2b4801120424142077c4af095a417a075d4b71165038e3fe80e180aa0652068c4b1007e111c1fe86610dde5104a4892f701ce22ec45988b90b06209c487951f29263c2205bd453035a0412049c56b28a6024c458401f80c612bc01f844707fa13646fd92f70392007c45d88b31162141c284850506721f7485d81fb21864cfc3ef83d702360aeca1088232046038423d8dcc810700fc22392f7003e140c094957080fb46c4808404783f20a44899804723e901be6e980b880d3072c8364011895e1bc49df400780223b54003806900fa01bc6cd808d001603bc76b406f9db6134c0018edd0b923ab425884a30016136c76b88b3106201bc75f81ab22da3a0475b406f89a6000c76e85c91d5a12c426d88b3104e09e4145800b1dae3b742e4844f121a174486640698022001c76a807d1d3601bc75f818109a6000c75680691dba3b6c2e489dd27b901f6359800b03e23b5a037c4d300063a6c00d8edd252a398c75b802d008203da00dcedd026e3b6a003c0111daa001c063801a80d3023400580211dad006e0058ed71dbe006c0348edd1d5a12bc08f406980b2002c8cc8ed6800f004476f8ed51d3601a476e806f1d7e15c40c0800680df0f1c0058ed700de0f1c0058ed7099208a403c8edf1d3615ac00380fb1cc501a60088ed5078e002c76b806900df510c76d406980163b5c90d800b1dae3a6c08b8eb68037054476d40118022006c03480e3018e002c799803909a6000c827806f1fc206040b0405f80be0e1c2fa8539083d01ee2338f9d083501be799803909a6000c8278083294e41342e481e100fa03aa034c01101c6004400d80c700163ccc828803900de002c8288f33013201a4266857b00f60494827407b801638fc0468103239901a60059051095e3ccc03d84dd00d101ee2509141001639c4172401b8022006c071807b09a6000c0058e3f011a0a04005904f209a17249da88b308ce511c413890d202617446c5407b803600440058f6f20a2018c8ce904f288e0344809401b802201b426980e300163ccc01c801b0006413c03d80b702ae3f8205bc0390107002c2698003209e4a54016810b1f6901ee005806d1e66413c82685c902b201a6afe80ea8037002c79980391ede01b4828801b00d201be0598fe080d3002c94a8fb50cc601bc400401b80163ccc01c8063209a03347f095fd01d60b9473884dc8023006ca27801080370044063801b00223cc401c9047095e01a47ef81811b8e4efa034cf31208e12bc04184c900f2470c15981b91e6238dc046814901f2039403d83e103fe40441628257049e01a2008c01b002251447b6811109a6000c82284c700c612c482185c90ad64ed445890bb016e0694a5881910c3e116c926915f004614740b784930219044679884d300064114a2881372085004600d90471eda018c2588e37011a044441a8fdf0022069405b880f106245b40428fb28023006c82381110b7a14b47b6806309a616cc3d48011208a137c33083e30d8d004600d9047078e044441a8011024f493c2a140119fbe411c7b6801101fd044682181111ed9047e09893a6822312c4016800d074d02ce09788c281073ecc6e393bc803702cc4a584512886364430684d3018e044426e801b01060acc01684dd023e4ed4246905e823f137445988b915be243c08f866303de3eea08fcf3b00963cda041cd910c464d7c2648079011a08a459893b9034a07640e193450ece159c281807705fa3f9479b821b1f7101de12894128037031c228935f0a62510c6c884c900f214540a4959b005a1bf4912862d0c62159c0f493b9021e4ffc3f3811f00ee006c3d383b701060e845da411188a24d7c29485311b22188c30e84c900f251fc04c808d0942486ca1381110a2645f46ea85370a7a) (ReplayFast.packedGroup 6 0x5b4058821b042d08960db816d099651442de80c50443110c301888f11364abc28e84b700c60ff43338b168437110c10689428433132c2218391039a1fe20dbc2191f7205b40db8219043612ec2b5821f89861be423685c11282120c1fe80b11bde37cc0f98fb50886483448e82e71002223c43a89bb0d0a0e2a10dc1b704320354786421982da086c10c81b7016246dc22181f32099086e10c81b702da1be426180b108da170406a8941090607cc1818f46843344ac0db80d5016206dc0b684c30df215ac0ef821783e63cca0efc44303be250a0dbc10b01e612ec1fe85090ad600b43c881b682db07ec76a81fb02da3b72106c6f903e311b4013416d83f607c476b81db02da08340fd809d1cc607fe37c8773090207fcb05416d841a07ec04e83fd1d6e3b6c731816c842b127c109c6f90ee508360ed820381aa07ec74d41ff8b76130c9cc843f004d05b628491ed0cc615ac0b640278b76130c0af84810906009a0fdc0d7009d009e03584b72176226c92f90c1034a0acc01341f183e2170405881c883e717040e441f1a47202ca0f7d42b002e118c0ca84bf287a115a0f6c29303a507ae7618c011d4103c60cd803f054252fc44c87ff23fe03c499141e989ce03420f3d48903b243c20f0c49b1ad1077e25b83ff10e2197c8ea41db809e02ca0eac6672b5907369cc84932419072637c8d67090607220e5cf331e32089c07f41c98986187c12c93f6838f0a8ca7240878f6e120c240848509860e14271829b168901be33c808680bb3bac6d68daf0936118c02e83250b0e5814578401189820042021c043202d00168d88092800312f415c890b052e0014000806e8387223c9cd4163897a02c41688163051605ec86a818c81e304a4078414d89760532099c2390265017e3ad805e817b0a4405e400d897a0032019c57700650706199800283771bdc00141b388ce076a09cc18f027106c60c58160835b15fc18b419987fa12f43308198834f20dc8c741a3857213d20cbc4bd032d06669f39260832f0ae486a90b2832b118c2fc8c9a831b44cc042408182f602e2003c00701010616003861882ff001c133417b800e0eaa0b9c0070a1505c60038e8a82d7001c8494169800e38520b3c0071d0d0586003903482bb001c7444159800e3bda0abc00721050546003908e828b001c84a413f800e3f3209bc00720ad04c60039040825f001c82c412d800e3912095c0071c81049e0038ef4824b001c774411f800e41d208dc00720f1045e0038fca8227001c7e74111800e3aea086c0071fa1042e0038fb6820b001c83b40fb800e424207cc0071df103de003909681e7001c82a40ef800e3fda076c0071f3503ae003900881cf001c80540e3800e3f6a070c007200d037e0038ec481a3001c7f140c9800e4212062c007209503060038e7c816f001c84340b3800e3b62056c0072049024e003902a810b001c80a4083800e3b3a036c0071f5901460038f348057001c7b8401f8b9603fa003c4d3009e001a00dc7ad16f500462bd83648017199c8768d8e800f004400384d300360a1476e800b1db617240dd800680170044756800b1dae007c21f94511dbe1984008800b1dae514476f938700c214b426284b1000e0ff42de8b17084d007e008800b1dae007c41a8ebe803f00440058ed7000e0ff410994511dbd006e008800707fa134c0018edf00363b6c3368dc70399006e00d84d30022001c015800b1dae10fc9c380170a8603fc0018edf095e0ff441a801f1d7e3adc1b180c8805700440058ed7098a134c0018edf095e006c2528097000e20d475f801f1d6e180c284820b266205f40bd80c11129007e008800b00a23b5a00dc0111d36007c0088edd000e134c1428ead00163b5c258801b28a220d476f82251d7d006e008801a803f004426980031dbe001c00f8edb005600b200fc011000e134c0018edf1d3601140058ed7106a02cc75f4011803e0044003803f088e102c269806d050a02b405b85c909b24bdc07388b3116a14242ee87dd0ffa02140418df31bde0412042c03f088e01540cd8093018a018c0708084816f001c20584d304324172042c085007e111c7f28e051c1202da042c063081602b4223847b1c923934042905c818b102c05684d3050a002c7b7815d0292172497b850328ba4932049c40b015a00fc22381490126031406895f70a06137497b40d19fce03447f440c5888e0ff423d857120be524482e409389a60a1420580c51eee0574a8a95f680db007c0088007007e111c1fe84d3000603bc063806d0106018c06f8093032247c40718603111e226444990bb01e61ffc45a90c3267e47fc991945304760f5c096812b1c9a1b5a071cfb91be637bc0d68fa4812703bc1fe8fe91fca3e4c049865a81bf018c077844708f6417c7dc86030a124cc4105888f0d6e24ca041cf7309e23d52036c4d30006001c223816305a20a2c03680630106514c0b488b3116222d43ee80e30c4a3fa2041d05f0226405a036cf7329fe3dda00fc007007e111c269800b003e0a140419451209e01b47b780df1f6a14242e492f681bf002c0318e391c7a111c94a80851fc1020e26982850016020c8278f6f01a24142041c447106a03142698285028a137404140c589a60a1420583fd02ba13541098f5c810b00b437981a72a5d007e0058011012e001c01f844709a6)))) (q (q (ReplayFast.packedGroup 6 0xbc2dd8213004e035c0438a3507b203d4018819b201e01740e6806880bb00c4075802f0b76009c07a83d90426021c0cd929501ae052402e900f2682201c872801f1c1a3f8202ec5bb03fe01ac7f8403181d600bc2dd802701ea035c51a80b1027200c40e6809d01ea01a4a4581bf00b901a607a89bb03820172018c0b102724a5401880690146413a034c46d0b764a540588139006205240ce82230986084c2408107013a035c24183d921624d0440090bb00d229ec0fa87b1045a1c7c3ce885d0c42173c2e883f3055a140c60140a3853a404a034c149034a077403482b30dca04cc2d68767069a53ba034c0b5266e00240f5403183fe07c44009341035e0a74090402f81d611b42e08941090203d4017818f143a04ea017c0eb08da17044a0848301ae00bc261802700d23fc4822803125e501a6075802f004e03d405882970212087405188012176072c0344109852e170406b8149268220040e4806b852e4d04400889b21761e9c23689410906130c04e84b700d64834860882105661b8c37282af06ce1834219851d1642157c316882f180a04241df413b88da17044a084830902052426181671b4a0534ab9402f811a03ac23685c101ea05244b480d7004e00bc0a8813b208a522c0e088012176072c7fa957720d9072e05894b124bd070695c89bb1d9504ee04e86c101ea073c011813b033a3b544dd88012176070481f402f81d611b42e08941090603d406b84c3004e054401781af0063200485d80312176483492f8ec703563bf20d7c04507b900c67779001269e4222017c0f5004e03ac0a8846d0b82250424180d7098602c401781af006220040e4cfe12aee4132018d325006106be07a8149004e12dc03580311002201485d889b241a224c86082b30dc61834219851d0abe140c9308ec88063011495c8fd5019a405a017c04508da17044a08483146a05240ce84c300b60bdca7b81cf0a0600bc0d791fb100a224c20a85d100620faa0e0d25f2182069415981f5167208b20a8c46d0b82250424184810292130c072946f02ce56340a6c14d06c2392a09ec4b7018503ae01380bd809e02c404e80d880ab04dc055805480df03d4013804f02925224a7b850300de0f3447080ea80df0a5c055932e80ab24740424027817a514402a80bd2ade015437c805501aa3cc402a80d51e72015405e80270426120c06a81c109860542013c055017a009c07a929501ae035409e402780aa1be402a80d51e62015406a8f3301ea052402a85c108da02f40e4803f033a088c2618443004e01bc447879d0822140c61f41c9840601520e0c0f500b602f402a85c101ae02c4ab794510df2084c51a83d9010e01fc09c819b840242c494a90f30f4e1d2c1a0871e827b5144ab78ea1096e04f209cc05b01ae514437c85c1146a01fc109808709060f64100846d2162130c0a4819d044604eca7b871f046e1ec438e83bd14f61b7c372853b24f2435a05ec0bd00aa170406a846d03823ce205ec055025201542e080b10392015406a80bd0272130c37c846d0b8213b4241815082cf063c9e2414d88da25a4193876729362c8209cc05501aa04e405e932107fa035c7528e991d3a12ec2b585dd0f2e002a05ec0f50272015426180d501ae170437c846d146a13b4240848300b602c40e4807f017a072a09cc05501aa3cc409c80f5033a01542e080d701aa05320a8c03f1e663c9c221920d0bba51d20a6c0b103923a6c33e82ad1e663c9c22183c4827303d402a8149039e008ca4480d701aa4fdc99e83fd1e6e139c78c40bda64e04e4ab989f31c95015602a8051000604dc05e80f5252a05245c3804b028b05840688227018902f60988003026e051407a8149170e013c94a804b0166018c1fe80d1018a021405584b70179051607a814903362e1c2de93d90276523c24089ab03ee08da02ac05102620154001813707fa013c05980f300c607a202ac0f502922e1c0cd8055009e000c07295f723ce140c28781df02c208340a8815902ce15ac031803f149205143ca858b272a233c21f83cd22be131c30f851d029908360ef83fd02c203d40a495f70a0603cc333879709764bb20efc0f5029257dc281800304de04dc0429261111e0ff4333910901e500a62e882550051070e1fe9124834314740d040f581ea05b600185c108da070207ac0f5208a05b407a8fb282db070c0b680f50262514433181cd9002083481f41c382da070c10a80f50261070e07a8f3082db03d47d9816d01ea410c3318187100e43940dbc849005905b607a81310253035479840f582523eec0e681df025205b437c80d5042e16fc10d844303fe08640db80f50385086ea28904e842f514410d8f4883bf04a47dd816d0252073406a81df016246dc2218eff03e642220efc1cd0df2130c094816d01623d342b581f303be3d220e6c129026d06de2658443039904a61158217036e05b4a2882251f6a04a425b820d03fe223c9cd8585043d08962218fb4825316ec265803f28a2084c23686f9093e36d47898443041a01bc10c888f0252438420882251e1508ae10b810a844b140c10082ca842f089437c816d042e06dc03185bb042611b424180870436142433191ed030e4adc40088070ba2439485d83d928a2132c1fe808d202600b43c8859108e211e405c8b17056614bc371823705dd085e11281b701aa) (q (ReplayFast.packedGroup 6 0x14013845527ae16ec29681490aca18b49558503009618ec748837b256e389a017c0411f7a41440fd8005252a396472e80d91fd1009e0178027001607ec07c8e5902ba05c40208113000a4a5407380d900960322017c1fb000a002c020811301f200e472c81710b2a015494a84b7018215c4461818115be020c21f921d009a05aa014c211280220a417c400f852e04da002c029000200140218b51001e00bc014905d016e4112021c00f008201147dd400f800a00bc0148041001e2d444e3814a801f00a4036800f012201f4049818b206e09bc02140939c9a00142e08091001e053c0178029097a4bcc3f68adf034a020c89c843f01e902460178029008202dc7dc40838072018c02087fb101e4fc203ec06d005e02dc014400f801e00bc01480b71fc901b60078fdf005e00a425e81a3008201b403e826f1f6501f6017807d005101b614980fe800b020c002802f005201b48d880e280db00bc03680392c21020e0368005005e00e402080832c2203b2041c06d000a00bc014809d010614549f794f7000d020e01c9611016e03ba036c00501c2003e0178039005246b44614005805e00a4007806d040a0012036c041001e045c036816104de024a036c02f007200a40c591ad013d003e01780390052003c0b0818b016a027a007c02f00c600a402080b1011a020c3d68091057219b48d880010d8e01b409f86eb001d0246014802f04de57f48d880b70159020e020810d2bfa02dc08d402f808200bc0888127005202440d580df2bfa049412395bb014a020a048c00102b219b415c8041022212f405d8ccb102e020c8c581c3024900be0178ed7008a211476e4045800200a2017c02f1dba00a41ff84bd0cc23b6c2b58875254d00be07280eb101e2b7c3ee80cd25e64d040bb828b0b820524022846d0df64af424488f51c22174420a8503021e0244ab9802e819b033476a40eba4a200a2072c0411d6d03360208b511d6d02de25e866d0062463a014c00b005201047de4029801600a409740a584de0582014c00b019a3fa400580b701d600a482380a501ca418c95c901a81cb15ac25d880120c60ff487640a5814a002c05b80eb208e09bc072824525e50396072818f02924c7c179826f0b82369440090bb1b5606941fc81f4805321140059051014a018c07580cd016e002c72c8105208e110c0838e17071a05240bb8ff3041e00a40e341078886396472e838d04de0912082d0471fd2406c8da8dab034a17040c7846d21e203d624492be81d7002c82f40cd814a002c01c8063019a417a06cc039118620143fe88012176010425b83912aca533a05bc0a5001600e40318041016e03347e98b5101f502de02080b70183039c5a88fa0816f0104afe8fbc816b003440040a98cda1b1a053c49b08c2057a051c6ed1ea1026e09b95d30109010605a80410117002c0974055819203ec0ae8020804f009c0824041816a0154005846d0146018c020905f030e198c25d808b0fda200440288071fd2069485d90e51696026c0db90628137417c2e092bf08ae122482883ff287609f43f080db02de064c07f80190059015623685c109824afc0c380a7016e028c04e943f07424652008c49b02be00dc01085c100aa130404d93030af60044293852f1b9e1df424d9229248e56aa053c0b70152002c05883e3014d02de26085c108da4afc236800b015202dc020904720c6414424d815f0dd60304a1f8fe9005a406c04d80110f220a7432f89748183061c0208571009902de0468021208d02a605480b5834e028a054c00b014614248db844320a220d4ab78fe920c600b42b887910151029e05184bd106e2d2a051c0a701ae028c052c00b1dbd028e05180a7014a271c8628ec88147028c76a40a9830e0ca2053c04f0146049405295d3009e02940418003218a03e2052c1db0016029406b8ede814b029406b8edc814b035c0518ed5030e0104a1f8ec9053a0294404893f2a8600b2051c1fb014e028c1fe80a91db62a341e840a9aade076a053c1fb1dba372c051c0a301ae076a051c40b004e3b7a04bc18b1155021e2b880a510160b7203fc187030203b2037c09905d501ae2b882dc80d312ec0c181648017009c005805d8b82078202ac96903b253ea005c003026e02f402a8051012e009c251832500b216f4027800b0162119ca2891411c26243403f850d0a2617b4140817f02d20304a7d80dd02fa15c40d281e280ab014401384a300b2002c233841d0a0603440ed80a901e5002e058800b013a013c06c400b804e002c26580a7037a15ec4d7828100a1002e0058051004e119c0138e130a1a144c013890d094603142638435011a026c669400b800604dc013805104f20a2c233890d0ba203cc25b83ff0ad619ec005404d87fe04f2018c8170385009e05880eb03e6009a017cedb06263afa013c02f0df204c401786f90062009c022802f03761bac0ab80b70f220752018c02f0df2009c01781bb01ea00c494a8055025a04ac09b81db01a2247402692f480ab013c0554031809e02ac01781bb004e013c096812b01e6076c02a838d00de06c2017c16d004e027407a80b101d6130c236802f0b76084c51a8481010e052406b929500620b6416d830f06361c4438c807f0f3a016c138885700ba0fe41588119207239a40358e6c80bb05240ce83c1021e0774225403181d6) (ReplayFast.packedGroup 6 0x1834062807f0152014490b8801113610cc25a812e807b120c914402f80f239bc3dd857900a5007603785bd230215e40e2802f0dfa2d1406385b30a5a147424981b5019602cc09780c501a2014403284b5007201d404681c50b7a53ec01985eb099a02642e9807b003a45f46fe860d015a230a017c06f038a16f42d9852d0a3a46042bc8569092606d45a294fb0066032c059808d099a0264016812f018a0344032805f010a00f40578131005e04dcaf888fb0ba6550c02c829d00a100be03780cb011a00cc0e285bd29f62d148c084930af216cc28e852d036a034405980c500ca017c042803d015e04c41ff80c7005e014403f919f021502be062812f050a02ac063936b00a222742f5818115be4ac4355405f8a3a15e402f807580ea04c2056c1351001029e0e2857b036a05d4a3689f280eb034409780c5015615c405f91c080df02342de80a70f620714a7d80ad00ea00cc03740a7838a53ec0568075230215e42bb806f80de029a056c0cf0006028a03fc07f02e501d60678003050a04c40e285bd29f60b54019808d1f3a01d2054c00f00a101d60e2803305aa02342de94fb03a2542415f814300ea13342339229036610842408b450c3616c48c9811c80eb16f4a7d801d1f3a0bb40d9406f80ea005c01181c50b7a53ec26681530152023403740a98b7a1edc19b8b450a8e3a32053c025002e3e74200909b0365029625980c281470a140984095852e0132049c0c701230354005408f81ae002a045c1b70055020e06b829700da062c07f89bb101206040c381770902020c02b81e700cd020e3f48181030e019c02b84812b1a0d4c40c81f900a902060c38149008901f614980508003000418540778002378a039c0011f0d01c60008f7480db0004756406980023d62033c0011ea9018e0008f5e80af00047ae405580023d92026c0011e01011e0008f62808b00047ab404380023dda020c0011ef500c60008f6c805700047b9402980023e32013c0011edd00660008f7e801b00047c7400b800200aa002c28f151a20049a04001800203540024001800a035c0008e9b001600047988063001a000402084bd0cc2009c79b81c3102e2dc2005c00b001b00340008f3880170104013800500321704330800508c2126c006800b000200b46ab87ad006200a48dc4031919e23ecac48b1d19a900a65a68979168d00660008f36801b002c0008019001a3cda00cc0050b8207ec00c8595006200040588e9b005a1eb423692bf091201c478c82b9012a0b1c3df8cf4803300b401887ad0ad61654002800101fe17043ca80291e62010c2c5858f0032140c0bb8c091e1a05245484043820200c2014c0ff1b8602345a889c71e1a3c9c17189c708c2170424e81ef0df617e408180290d4e25e468b403180023cea006d56f0009002633080a2800b0004028800d011602c40bd8005026e009c21b80f302c200c40688185030601a400480668063022c33680b102f600c40064005811619b4058817b001a0014018c08b097a4a540ed95fd01e6018c09880310171001604584bd01a201cc0b081db000a018c079819703d202141fe808f02610036021816102160014079800d01e6062446783b4801b003404540438086067c042808b097a02c48f881fd026e04c4330800503b603cc03181c3102e0202021c1db008a067c0214045826e018c0cb808a8087018c04580b1004e0a9c079893d005a00d43d686eb02f602a201bc4430825009e000803700a2001601b800507fa011425e81fb0166018c01f802702c6042c284804301a215c406e817d0cda2d7445781611072217c3f584191cfe09dc0c6404383f602cc41a819109d603148f880db230a07e4042402783f600dc0598045000a16f405881370cc2009c02b804701a24a5441a819109c2042c06280ab06a60884301847d112e02bc3f4817b0085011e0228037026e19840fd84bd000a0ff42de857124ee0b3c4528871121220e444988cf008e042c284817d221e082c8b68591087e02ac0d2868721ed011e01b8137000a07ec0598155004e023402580ab01e20512013c045006e04dc330800503f602cc03184bd011a0ff4042804701a215c40cc88a50a12224c085802721c1011e04283fd252a13ac08580db008d011601b808a80870a2c143403781aa130400285bd000200dc01f8041097a55bc2368f390cc2010c7998443008a3c6494a93031e1a14743019179255d01161fe80010ae249dc10588a5113a3c34449935302920684208404380023ce43308005011a12f41fe883500963c6403b8f0d0ae2142443888cf1aae1642020c00100163cea01bc00101ae3a6a002c0010082035c06a8e9b00160014020801101aa000406b80a7006e008499e80431e7655bc01e8b51000212f47868f331e323ce401680dd07fe15c433082cf10e61fac49f95890412550a021c00500820354000943f1e4d004623081bd00210106002800100a2511c020808d00420312020c04101162d8404240418082467409b404180020142002c1310252000600081fb000a55bc05e402f8a2a081a013c04b015500060008137004e01048228b511f75009e017808d004d00be0208fba804f07ec76e8e511caa07ec002929500963f9c06c904e8003000400581fb1dbe00bc0208fbd004e2d44823402f805e01047de81fb000a009c2dd845703f6))) (q (ReplayFast.packedGroup 5 0x201bca9b000100ce4a5800080634d7c000402f850a0002015ccd1000100a6a278000804f2cc40004025a7720002011c5f7000100860dc8000803f1324000401d80f2000200dc6ed003653a200cc0cf0001005607d87950526551a005c03910750006047800b08da0004069800100e20054048804d001611b400685c11282020c00e92f2802b00c400a800b01ae000200ac05d0015000600a8001001a00a2000c0010122013414b804300021bb43c8866100220244362804c802b00440218091009a000400a8595001600c45a88067030e006400ec80721ca022a00cc00b16a2050403340158ad600e41fe94e9111e025c07f80152a6a00b200ac03921c2104430180550a0653dc0334001801601c4236942f0022010c048804d00e200742b5801f0df6005447a85fb000212fc2b589bb1002202c3128018802b15ac0108503097e122437d828b1376200440390e5004600543c490e90b1e3834312818b02ee0092011c8051126202c2e88022804b020402280630082043c1cf9572804700e40118037004d008e2b58018804312fc24586fb093a00e4010828b13762014403880b112643942c587890d4e174420a801985ba0062010c48b007223d435685d10f12162c4698893082a00c200fc6fb009a00442fc81950a0650c400a88f50f120a2c091858a803b0034015401787fe0292008c06d019e02ca006c00d2ade0072006c017011a0044013800d0096019a006c017003a0354026802100ae0034018850901d1004600b801d0022005c00e80d700da00340188443002e01c400680310042015c14b818100e2518c0e983d300ce140c2ee805529ee007ca414021802e01c40068031003a4a540108067009a142402480232232201444980d7106a01b489e80268047005c04a802181aa0072006c01d002e0034008c0d50099003600e9433003a16fc0f0801d002e008c01c802500ee0034017809f10160044010804700d601ca017c0170302061c023929500d10096012801700850096011801d002200e400b808d0042015c01385711b8a230a011c01d01ae005c036401d8016005e06780c700a201bc09780cb016600e400b8023018a04c4055801d28c6042c94a80d10302021a00ec06f0046031425a83ff002e04c406580ab01460074923829302c219b414784e5010a03442b8820b114a042c449815a804701bc00e81c5005d005e03784cd003a005c3be80990af2473406380cb016602a402880390142202449f8137005a550c097401780de510c00e80c7006616f406580b30eae02343dd8e6f0046005c0128061007a029c914848109420d5428e8f9d08ce566c210917d0b9e) (q (ReplayFast.packedGroup 4 0x14404d94250a060a3c0d440098032000c0978661001a03cc000810b04e6431c88c83ff034a2024062890f004e0acc004802c800f0064028867d0002042c0bc800d01e615d4001812f0972076c01d80a901864fa4863801307fe20240d280c50fd2009c15980068007006400680f30ad6000c09b80010216076c01d809300a2061c00780170189003e0198005803204c2000c005018a00a400780112436024c22d80310a3a00ac016800d01e615ac028812f0c1a007400f80350f5a18cc9f282b30002009c01b8025004603449a3818103ad004622d80310a3a00ac306800d001e00b4079812f026e12e43d686610ad60222007c00f026200bc375800d006a00b2007d21b006604dc09786ed0059001e92b8136800b00540028007231604c2003c0050072001c098926500a1001e002800f000e004201cd59d02350046002959d0079001e04e804f002200343c880f3026215acafe8147000e002a00ac005009e0044006802f0006024c0a480fd02c2014401c801501ed00e6002802f0126014407e816100fa013c0088443007e001402d800d07fe062c8cd824303da548c070400580720ffc0428131005e024c028800d01e6000c002812e807b00bc08f4039a4ca014401c918d026d00e604292b9100e439401695fd0f22383406840018452) (ReplayFast.packedGroup 3 0x320034079856b0006024c02880010c22042a001c02d0032024c02880010216061c00680f30ad6076c00181610f2a0a4c0054003800a006400680f3000604bc3d6800701a2024c02880010216061c00481370042064c0d687b918aa26dc08a8a8d010a200418f40098032001c068809300a2000c097800d01e60004085867d0cc2061c01686ed03ca212412d86fd02c2233c1458193166a006a003c019001e04dc00380090021001e0028019001e04dc0099447000d004e00c8085053a00460498050801f001400c80010216076c01d867d0126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38787 : (runProg 6 (evenMask 217) (s38787,get4 s38787 0) p38787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3899 := (m.poolC true [11] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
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
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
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
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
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
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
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
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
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
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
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
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h46 h48 h52 h72 h80 h85 h88 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s38787 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,Z7367,(R u1 Z3 1)⟩,⟨(R u65 Z866 65),Z4278,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5090,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2583 116),Z6202,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z141,Z3602,Z7771,Z141⟩,⟨(R u21 Z1060 21),Z4436,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u101 Z1891 101),Z5255,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2755,Z6589,Z2755,Z2755⟩⟩,⟨⟨Z484,Z3814,Z484,Z484⟩,⟨Z1356,Z4588,Z1356,Z1356⟩,⟨Z2112,(R Z5591 u48 48),Z2112,Z2112⟩,⟨(R u57 Z2917 57),(R (R Z6889 u24 24) u88 88),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u46 Z680 46),Z4122,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1511,Z4724,Z1511,Z1511⟩,⟨(R Z2325 u110 110),Z5870,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u121 Z3144 121),Z7132,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3417,Z7519,(R u65 Z24 65)⟩,⟨Z911,Z4314,Z911,Z911⟩,⟨Z1762,(R Z5120 u48 48),Z1762,Z1762⟩,⟨(R u116 Z2627 116),Z6366,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3651,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1138,Z4476,Z1138,Z1138⟩,⟨(R u101 Z1937 101),Z5337,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2796,Z6722,Z2796,Z2796⟩⟩,⟨⟨(R u91 Z554 91),Z3859,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1388 91),(R Z4622 u48 48),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2193 u44 44),Z5667,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2946,Z6924,Z2946,Z2946⟩⟩,⟨⟨Z714,Z4158,Z714,Z714⟩,⟨Z1532,Z4919,Z1532,Z1532⟩,⟨Z2411,Z5993,Z2411,Z2411⟩,⟨(R (R Z3207 u110 110) u128 128),Z7186,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,(R (R Z7644 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u27 Z954 27),Z4356,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1819,Z5153,Z1819,Z1819⟩,⟨(R u116 Z2685 116),(R (R Z6461 u24 24) u88 88),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u72 Z334 72),Z3713,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1194,Z4520,Z1194,Z1194⟩,⟨(R u101 Z1986 101),Z5425,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2824,Z6769,Z2824,Z2824⟩⟩,⟨⟨(R u80 Z596 80),Z3959,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1422 91),(R Z4662 u48 48),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2255 108),Z5724,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2978 121),Z6992,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4196,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1549,Z4986,Z1549,Z1549⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z6055 u24 24) u88 88),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3263,Z7239,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z88,Z3563,(R (R (R Z7681 u24 24) u88 88) u128 128),Z88⟩,⟨(R (R Z1014 u24 24) u52 52),(R Z4394 u48 48),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u108 Z1855 108),Z5188,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u37 Z2703 37),(R (R (R Z6489 u24 24) u88 88) u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z429,Z3756,Z429,Z429⟩,⟨Z1307,Z4552,Z1307,Z1307⟩,⟨(R u72 Z2047 72),Z5469,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨Z2854,(R (R (R Z6828 u24 24) u88 88) u128 128),Z2854,Z2854⟩⟩,⟨⟨Z637,Z4088,Z637,Z637⟩,⟨(R Z1494 u85 85),Z4690,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2272 108),Z5783,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7059,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4236,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u91 Z1590 91),Z5053,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2562 u52 52),Z6134,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3321,(R (R Z7334 u24 24) u88 88),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3378,Z7374,(R u1 Z9 1)⟩,⟨Z890,(R Z4288 u48 48),Z890,Z890⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5100,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2587,(R (R Z6247 u24 24) u88 88),Z2587,Z2587⟩⟩,⟨⟨(R Z166 u8 8),Z3615,Z7788,(R Z166 u8 8)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4448,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1895 101),Z5290,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2766,Z6622,Z2766,Z2766⟩⟩,⟨⟨Z504,Z3820,Z504,Z504⟩,⟨(R u27 Z1365 27),(R Z4596 u48 48),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u46 Z2135 46),Z5596,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u57 Z2929 57),Z6901,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u46 Z690 46),Z4128,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1515,Z4732,Z1515,Z1515⟩,⟨(R u46 Z2348 46),(R (R Z5906 u24 24) u88 88),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨Z3158,Z7143,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3436,Z7528,(R u65 Z28 65)⟩,⟨Z924,Z4324,Z924,Z924⟩,⟨Z1785,Z5125,Z1785,Z1785⟩,⟨Z2646,(R (R Z6449 u24 24) u88 88),Z2646,Z2646⟩⟩,⟨⟨(R u72 Z285 72),Z3665,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z4488 u48 48),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z1958,Z5357,Z1958,Z1958⟩,⟨Z2801,Z6732,Z2801,Z2801⟩⟩,⟨⟨Z565,Z3863,Z565,Z565⟩,⟨Z1394,Z4636,Z1394,Z1394⟩,⟨(R u108 Z2198 108),(R Z5689 u48 48),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2950 57),Z6948,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z738,Z4172,Z738,Z738⟩,⟨Z1537,Z4939,Z1537,Z1537⟩,⟨Z2424,Z6009,Z2424,Z2424⟩,⟨Z3211,Z7205,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,(R (R (R Z7651 u24 24) u88 88) u128 128),(R u1 Z44 1)⟩,⟨(R u91 Z973 91),Z4366,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5163,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2689 116),(R (R Z6473 u24 24) u88 88),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u72 Z383 72),Z3721,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z4528 u48 48),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z1997 101),Z5433,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2831,(R (R Z6794 u24 24) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4060,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u91 Z1426 91),(R Z4668 u48 48),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2259 108),(R Z5737 u48 48),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2982 121),Z7006,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z761,Z4204,Z761,Z761⟩,⟨(R u27 Z1554 27),(R Z4995 u48 48),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2519 121),Z6070,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3269,(R Z7264 u128 128),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3569,Z7688,(R u1 Z100 1)⟩,⟨Z1029,Z4402,Z1029,Z1029⟩,⟨(R u108 Z1859 108),Z5203,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u37 Z2712 37),Z6494,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3776,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1330,(R Z4563 u48 48),Z1330,Z1330⟩,⟨(R u72 Z2056 72),(R Z5492 u48 48),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2858,Z6840,Z2858,Z2858⟩⟩,⟨⟨(R Z644 u5 5),Z4098,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1499 u85 85),Z4700,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2276,Z5813,Z2276,Z2276⟩,⟨Z3105,Z7085,Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4248,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u91 Z1597 91),Z5061,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2567 u52 52),Z6177,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3326,(R (R Z7341 u24 24) u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3385,(R (R Z7502 u24 24) u88 88),(R u1 Z16 1)⟩,⟨Z901,Z4296,Z901,Z901⟩,⟨(R Z1734 u38 38),Z5107,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2613,Z6257,Z2613,Z2613⟩⟩,⟨⟨(R u72 Z180 72),Z3633,Z7810,(R u72 Z180 72)⟩,⟨(R u21 Z1102 21),Z4458,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1899 101),(R Z5296 u48 48),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2777 u38 38),Z6702,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z509,Z3825,Z509,Z509⟩,⟨(R u91 Z1379 91),Z4604,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2152,Z5630,Z2152,Z2152⟩,⟨(R u121 Z2934 121),Z6907,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u80 Z699 80),Z4136,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1519,Z4907,Z1519,Z1519⟩,⟨(R u46 (R Z2354 u38 38) 46),Z5962,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R u46 Z3172 46),Z7174,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3443,(R (R Z7633 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z932,Z4332,Z932,Z932⟩,⟨Z1789,Z5132,Z1789,Z1789⟩,⟨(R u116 Z2677 116),(R (R Z6453 u24 24) u88 88),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z300,Z3689,Z300,Z300⟩,⟨(R Z1147 u88 88),Z4500,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u37 Z1962 37),(R Z5398 u48 48),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2805,Z6738,Z2805,Z2805⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3875,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1398 27),Z4646,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2205 108),Z5696,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2954 57),(R (R Z6972 u24 24) u88 88),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z745 u16 16),Z4180,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1541,Z4949,Z1541,Z1541⟩,⟨Z2430,Z6030,Z2430,Z2430⟩,⟨Z3251,(R (R Z7227 u24 24) u88 88),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3512,(R (R Z7658 u24 24) u88 88),(R u65 Z64 65)⟩,⟨(R u91 Z982 91),Z4376,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u116 Z1847 116),(R Z5175 u48 48),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2693 116),(R (R Z6481 u24 24) u88 88),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3743,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4536,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2009,Z5443,Z2009,Z2009⟩,⟨Z2839,Z6803,Z2839,Z2839⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4072,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1446,Z4674,Z1446,Z1446⟩,⟨(R u108 Z2263 108),Z5750,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7037,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z770,Z4214,Z770,Z770⟩,⟨(R u27 Z1564 27),Z5034,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2541,Z6092,Z2541,Z2541⟩,⟨Z3277,(R Z7271 u128 128),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,Z7739,(R u65 Z117 65)⟩,⟨(R Z1036 u88 88),Z4412,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1879 37),Z5235,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2729 101),Z6534,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z463,Z3786,Z463,Z463⟩,⟨Z1345,Z4570,Z1345,Z1345⟩,⟨(R u57 Z2067 57),(R Z5567 u48 48),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2867,Z6854,Z2867,Z2867⟩⟩,⟨⟨Z668,Z4106,Z668,Z668⟩,⟨Z1503,Z4710,Z1503,Z1503⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z5847 u48 48),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u57 Z3118 57),(R (R Z7110 u24 24) u88 88),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z822 80),Z4256,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5070,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2573,(R (R Z6186 u24 24) u88 88),Z2573,Z2573⟩,⟨Z3335,Z7350,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3401,(R (R Z7509 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z907,Z4304,Z907,Z907⟩,⟨Z1758,Z5115,Z1758,Z1758⟩,⟨(R Z2619 u52 52),(R (R Z6353 u24 24) u88 88),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3641,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1112,Z4468,Z1112,Z1112⟩,⟨(R u101 Z1904 101),Z5309,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2790,Z6717,Z2790,Z2790⟩⟩,⟨⟨(R u27 Z515 27),Z3839,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1383 91),Z4612,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2163,Z5644,Z2163,Z2163⟩,⟨(R u121 Z2941 121),(R (R Z6920 u24 24) u88 88),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z705,Z4146,Z705,Z705⟩,⟨Z1527,(R Z4914 u48 48),Z1527,Z1527⟩,⟨(R Z2403 u48 48),(R (R Z5982 u24 24) u88 88),(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3193,Z7179,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3449,(R (R Z7640 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z936,Z4346,Z936,Z936⟩,⟨Z1814,Z5138,Z1814,Z1814⟩,⟨(R u116 Z2681 116),(R (R Z6457 u24 24) u88 88),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3694,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1164 21),Z4512,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1972 37),Z5403,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2811,Z6755,Z2811,Z2811⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3899,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1402 27),(R Z4654 u48 48),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2251 108),(R Z5710 u48 48),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2974 121),(R (R Z6979 u24 24) u88 88),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 Z752 80),Z4188,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1545,Z4979,Z1545,Z1545⟩,⟨Z2434,Z6038,Z2434,Z2434⟩,⟨(R Z3258 u128 128),(R (R Z7233 u24 24) u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,(R (R Z7665 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z1003,Z4384,Z1003,Z1003⟩,⟨Z1851,Z5180,Z1851,Z1851⟩,⟨(R u116 Z2697 116),(R (R Z6485 u24 24) u88 88),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3749,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4544,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2034 u8 8) u38 38),Z5454,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2849,(R (R Z6821 u24 24) u88 88),Z2849,Z2849⟩⟩,⟨⟨Z621,Z4080,Z621,Z621⟩,⟨Z1470,Z4682,Z1470,Z1470⟩,⟨(R u108 Z2268 108),(R Z5770 u48 48),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7050,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4226 u48 48),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u91 Z1580 91),(R Z5040 u48 48),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2558,(R (R Z6121 u24 24) u88 88),Z2558,Z2558⟩,⟨(R Z3288 u48 48),Z7310,(R Z3288 u48 48),(R Z3288 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,(R Z7747 u128 128),(R u65 Z127 65)⟩,⟨(R u21 Z1049 21),Z4424,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u37 Z1885 37),Z5245,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2740 101),(R Z6566 u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z475,Z3792,Z475,Z475⟩,⟨Z1351,Z4578,Z1351,Z1351⟩,⟨(R u121 Z2093 121),Z5578,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u116 Z2891 116),Z6861,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z676,Z4114,Z676,Z676⟩,⟨Z1507,Z4718,Z1507,Z1507⟩,⟨(R u101 Z2316 101),(R Z5851 u48 48),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3137 121),(R (R (R Z7117 u24 24) u88 88) u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4264,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5082,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u116 Z2579 116),Z6194,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3351,Z7360,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,Z7368,(R u1 Z5 1)⟩,⟨(R Z878 u85 85),Z4280,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5095 u48 48),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2584,Z6204,Z2584,Z2584⟩⟩,⟨⟨Z161,Z3603,Z7773,Z161⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4442 u48 48),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1892 101),Z5256,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2758,Z6594,Z2758,Z2758⟩⟩,⟨⟨Z491,Z3816,Z491,Z491⟩,⟨Z1357,Z4590,Z1357,Z1357⟩,⟨Z2117,Z5592,Z2117,Z2117⟩,⟨(R u57 Z2918 57),Z6891,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u46 Z681 46),Z4123,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1512,Z4726,Z1512,Z1512⟩,⟨(R u46 Z2335 46),Z5871,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R u121 Z3149 121),(R Z7136 u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3432,Z7522,(R u65 Z25 65)⟩,⟨Z914,Z4316,Z914,Z914⟩,⟨Z1763,Z5121,Z1763,Z1763⟩,⟨(R u116 Z2630 116),Z6369,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3658,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1139,Z4480,Z1139,Z1139⟩,⟨(R u101 Z1938 101),Z5340,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2797,Z6723,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z557 91),Z3860,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1389 91),(R Z4624 u48 48),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2194 u44 44),Z5669,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2947 57),Z6929,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z722 u110 110),(R Z4162 u48 48),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1533,Z4921,Z1533,Z1533⟩,⟨Z2414,Z5994,Z2414,Z2414⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7187 u128 128),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,(R (R Z7647 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u27 Z956 27),Z4358,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1822,Z5154,Z1822,Z1822⟩,⟨(R u116 Z2686 116),(R (R Z6462 u24 24) u88 88),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z352,Z3716,Z352,Z352⟩,⟨(R (R Z1195 u85 85) u88 88),Z4522,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z1987 101),Z5429,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2827,Z6770,Z2827,Z2827⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4050,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1423 91),(R Z4664 u48 48),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2256 108),(R Z5734 u48 48),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2979 121),Z6996,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z758 80),Z4198,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1550,Z4988,Z1550,Z1550⟩,⟨(R u57 Z2490 57),(R (R Z6056 u24 24) u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3265,Z7248,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,(R (R Z7685 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z1018,(R Z4396 u48 48),Z1018,Z1018⟩,⟨(R u116 Z1856 116),Z5190,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u37 Z2706 37),(R (R (R Z6490 u24 24) u88 88) u128 128),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3757,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1324,Z4556,Z1324,Z1324⟩,⟨(R u72 Z2052 72),Z5471,(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨Z2855,Z6829,Z2855,Z2855⟩⟩,⟨⟨(R Z640 u5 5),(R Z4094 u48 48),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1495 u85 85),Z4692,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2273 108),Z5785,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7065,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u80 Z815 80),Z4238,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u91 Z1591 91),Z5057,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2563 u52 52),Z6158,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3322,(R (R Z7335 u24 24) u88 88),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3380,Z7375,(R u1 Z10 1)⟩,⟨Z894,Z4290,Z894,Z894⟩,⟨Z1712,Z5101,Z1712,Z1712⟩,⟨Z2592,(R (R Z6248 u24 24) u88 88),Z2592,Z2592⟩⟩,⟨⟨(R Z167 u8 8),Z3616,Z7789,(R Z167 u8 8)⟩,⟨Z1095,Z4452,Z1095,Z1095⟩,⟨(R u101 Z1896 101),(R Z5292 u48 48),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2768,Z6623,Z2768,Z2768⟩⟩,⟨⟨Z506,Z3822,Z506,Z506⟩,⟨(R u27 Z1374 27),Z4598,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2141 u44 44),Z5606,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2930 121),Z6903,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u46 Z691 46),Z4132,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1516,Z4904,Z1516,Z1516⟩,⟨(R (R u46 (R Z2350 u38 38) 46) u48 48),(R (R Z5907 u24 24) u88 88),(R (R u46 (R Z2350 u38 38) 46) u48 48),(R (R u46 (R Z2350 u38 38) 46) u48 48)⟩,⟨(R u46 Z3161 46),(R Z7144 u128 128),(R u46 Z3161 46),(R u46 Z3161 46)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3437,Z7541,(R u65 Z29 65)⟩,⟨Z927,Z4326,Z927,Z927⟩,⟨Z1786,Z5127,Z1786,Z1786⟩,⟨(R u116 Z2674 116),(R (R Z6450 u24 24) u88 88),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u72 Z287 72),Z3666,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4492,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u37 Z1959 37),Z5358,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2802,Z6734,Z2802,Z2802⟩⟩,⟨⟨Z567,Z3864,Z567,Z567⟩,⟨(R u27 Z1395 27),Z4638,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2200 108),(R Z5690 u48 48),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2951 57),Z6949,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z739,Z4174,Z739,Z739⟩,⟨Z1538,Z4940,Z1538,Z1538⟩,⟨Z2425,Z6010,Z2425,Z2425⟩,⟨Z3215,Z7206,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,(R (R Z7652 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R u91 Z977 91),Z4368,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5167,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2690 116),(R (R Z6474 u24 24) u88 88),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3722,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1199 u88 88),Z4530,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z1998 101),Z5437,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2833,Z6796,Z2833,Z2833⟩⟩,⟨⟨Z605,Z4062,Z605,Z605⟩,⟨(R u91 Z1427 91),(R Z4670 u48 48),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2260 108),Z5747,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z2998,(R Z7008 u128 128),Z2998,Z2998⟩⟩,⟨⟨Z764,Z4206,Z764,Z764⟩,⟨(R u27 Z1558 27),Z4996,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2523 121),Z6082,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3271,Z7267,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3570,(R Z7696 u128 128),(R u1 Z101 1)⟩,⟨(R u116 Z1030 116),Z4406,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 Z1860 116),Z5205,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u37 Z2714 37),Z6497,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u65 Z447 65),Z3780,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1331,(R Z4564 u48 48),Z1331,Z1331⟩,⟨(R u72 Z2057 72),Z5516,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2859,Z6845,Z2859,Z2859⟩⟩,⟨⟨Z647,Z4100,Z647,Z647⟩,⟨Z1500,Z4704,Z1500,Z1500⟩,⟨(R u46 (R u37 Z2278 37) 46),Z5816,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u57 Z3106 57),(R (R Z7107 u24 24) u88 88),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z819 80),Z4250,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u91 Z1598 91),Z5065,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2568 116),Z6178,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3327,(R (R (R Z7342 u24 24) u88 88) u128 128),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3386,(R (R Z7503 u24 24) u88 88),(R u1 Z17 1)⟩,⟨Z904,Z4298,Z904,Z904⟩,⟨(R Z1735 u38 38),(R Z5108 u48 48),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2615 u52 52),Z6261,(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨(R u72 Z186 72),Z3635,Z7815,(R u72 Z186 72)⟩,⟨(R u21 Z1103 21),Z4460,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1901 101),Z5298,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2778 u38 38),Z6713,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z510,Z3830,Z510,Z510⟩,⟨(R u91 Z1380 91),Z4606,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2157 108),(R Z5634 u48 48),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2935 121),Z6908,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4140,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1520,Z4908,Z1520,Z1520⟩,⟨(R (R u46 (R Z2355 u38 38) 46) u48 48),Z5965,(R (R u46 (R Z2355 u38 38) 46) u48 48),(R (R u46 (R Z2355 u38 38) 46) u48 48)⟩,⟨Z3173,(R (R Z7176 u24 24) u88 88),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3445,(R (R Z7634 u24 24) u88 88),(R u65 Z33 65)⟩,⟨Z933,Z4336,Z933,Z933⟩,⟨Z1791,Z5133,Z1791,Z1791⟩,⟨(R u116 Z2678 116),(R (R Z6454 u24 24) u88 88),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z320,Z3690,Z320,Z320⟩,⟨Z1148,Z4502,Z1148,Z1148⟩,⟨(R u37 Z1969 37),(R Z5400 u48 48),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2806,Z6748,Z2806,Z2806⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3881,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1399 27),Z4648,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2209,Z5699,Z2209,Z2209⟩,⟨(R u57 Z2955 57),(R (R Z6973 u24 24) u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z747 u16 16),Z4184,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1542,(R Z4959 u48 48),Z1542,Z1542⟩,⟨Z2431,Z6032,Z2431,Z2431⟩,⟨Z3252,(R (R Z7228 u24 24) u88 88),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3514,(R (R (R Z7659 u24 24) u88 88) u128 128),(R u65 Z65 65)⟩,⟨Z985,Z4378,Z985,Z985⟩,⟨Z1848,(R Z5176 u48 48),Z1848,Z1848⟩,⟨(R u116 Z2694 116),(R (R Z6482 u24 24) u88 88),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u72 Z392 72),Z3745,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4538,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2011,Z5444,Z2011,Z2011⟩,⟨Z2840,(R (R Z6818 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4074,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1447,Z4676,Z1447,Z1447⟩,⟨(R u108 Z2265 108),Z5751,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7039,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z776,Z4218,Z776,Z776⟩,⟨(R u27 Z1565 27),(R Z5036 u48 48),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2547,Z6094,Z2547,Z2547⟩,⟨Z3279,Z7285,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3577,(R Z7740 u128 128),(R u65 Z118 65)⟩,⟨(R u21 Z1044 21),Z4416,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1880 37),(R Z5240 u48 48),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2732 101),Z6536,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z471,Z3787,Z471,Z471⟩,⟨Z1347,Z4572,Z1347,Z1347⟩,⟨(R u57 Z2070 57),(R Z5568 u48 48),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2873,(R Z6855 u128 128),Z2873,Z2873⟩⟩,⟨⟨Z669,Z4108,Z669,Z669⟩,⟨Z1504,Z4712,Z1504,Z1504⟩,⟨(R u37 Z2290 37),(R Z5848 u48 48),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3123 57),(R (R Z7113 u24 24) u88 88),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4258,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R Z1631 u16 16) u24 24),Z5074,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2574,(R (R Z6187 u24 24) u88 88),Z2574,Z2574⟩,⟨Z3337,Z7351,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3403,(R (R Z7510 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z908,Z4308,Z908,Z908⟩,⟨Z1759,Z5116,Z1759,Z1759⟩,⟨(R u116 Z2621 116),(R (R Z6354 u24 24) u88 88),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3642,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1113,Z4470,Z1113,Z1113⟩,⟨(R u101 Z1932 101),Z5323,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2792,(R (R Z6719 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u27 Z518 27),Z3841,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1384 91),Z4616,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2168 u110 110),Z5650,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 Z2943 121),Z6921,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z708 80),Z4148,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1528,Z4915,Z1528,Z1528⟩,⟨(R Z2404 u48 48),(R (R Z5984 u24 24) u88 88),(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3202,Z7180,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3451,(R (R Z7641 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u27 Z941 27),Z4348,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1815,(R Z5141 u48 48),Z1815,Z1815⟩,⟨(R u116 Z2682 116),(R (R Z6458 u24 24) u88 88),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3696,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1167,Z4514,Z1167,Z1167⟩,⟨(R u37 Z1973 37),Z5412,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2813,Z6756,Z2813,Z2813⟩⟩,⟨⟨(R u80 Z592 80),Z3903,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u27 Z1403 27),(R Z4656 u48 48),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2252 108),Z5713,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2975 121),(R (R Z6980 u24 24) u88 88),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4190,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1546,Z4983,Z1546,Z1546⟩,⟨(R u108 Z2466 108),Z6046,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨(R Z3259 u128 128),(R (R Z7235 u24 24) u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3521,(R (R (R Z7666 u24 24) u88 88) u128 128),(R u65 Z69 65)⟩,⟨(R (R Z1011 u24 24) u52 52),Z4386,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5181,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2698 116),(R (R Z6486 u24 24) u88 88),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z406,Z3750,Z406,Z406⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4546,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u48 48),Z5461,(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R (R Z2035 u8 8) u38 38) u48 48)⟩,⟨Z2850,(R (R Z6824 u24 24) u88 88),Z2850,Z2850⟩⟩,⟨⟨Z628,Z4082,Z628,Z628⟩,⟨Z1476,Z4684,Z1476,Z1476⟩,⟨(R u108 Z2269 108),(R Z5771 u48 48),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7054,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z810 80),(R Z4228 u48 48),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u91 Z1584 91),Z5042,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2559,(R (R Z6122 u24 24) u88 88),Z2559,Z2559⟩,⟨Z3317,Z7312,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3593,Z7761,(R u65 Z129 65)⟩,⟨(R u21 Z1053 21),Z4426,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5248,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2748 u85 85),Z6570,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z478,Z3810,Z478,Z478⟩,⟨Z1352,Z4580,Z1352,Z1352⟩,⟨(R u121 Z2096 121),Z5579,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u116 Z2897 116),(R Z6862 u128 128),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z677,Z4116,Z677,Z677⟩,⟨Z1508,Z4719,Z1508,Z1508⟩,⟨(R u101 Z2317 101),(R Z5852 u48 48),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3138 121),Z7118,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4270,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1659,Z5083,Z1659,Z1659⟩,⟨(R u116 Z2580 116),Z6197,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3352,(R Z7361 u128 128),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,(R Z7369 u128 128),(R u1 Z6 1)⟩,⟨Z883,Z4284,Z883,Z883⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5096,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2585,(R (R Z6245 u24 24) u88 88),Z2585,Z2585⟩⟩,⟨⟨(R Z163 u8 8),Z3613,Z7774,(R Z163 u8 8)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4444 u48 48),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1893 101),(R Z5278 u48 48),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2760,Z6618,Z2760,Z2760⟩⟩,⟨⟨Z497,Z3817,Z497,Z497⟩,⟨Z1358,Z4592,Z1358,Z1358⟩,⟨(R u46 Z2122 46),Z5593,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u57 Z2924 57),Z6896,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z688,Z4124,Z688,Z688⟩,⟨Z1513,Z4728,Z1513,Z1513⟩,⟨(R u46 Z2336 46),Z5872,(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨(R u121 Z3150 121),Z7140,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3433,Z7523,(R u65 Z26 65)⟩,⟨Z920,Z4318,Z920,Z920⟩,⟨Z1765,Z5122,Z1765,Z1765⟩,⟨Z2632,Z6382,Z2632,Z2632⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3661,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1140,Z4484,Z1140,Z1140⟩,⟨(R u101 Z1941 101),Z5347,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2799,Z6726,Z2799,Z2799⟩⟩,⟨⟨(R u91 Z558 91),Z3861,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1390 91),Z4626,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2195 u44 44),Z5670,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2948 57),(R Z6931 u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z724,(R Z4164 u48 48),Z724,Z724⟩,⟨Z1535,Z4925,Z1535,Z1535⟩,⟨Z2418,Z5997,Z2418,Z2418⟩,⟨(R Z3209 u110 110),(R (R Z7203 u24 24) u88 88),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,(R (R Z7649 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u91 Z967 91),Z4360,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1825,Z5155,Z1825,Z1825⟩,⟨(R u116 Z2687 116),(R (R Z6463 u24 24) u88 88),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u72 Z380 72),Z3718,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4524,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z1995 101),Z5431,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2829,Z6771,Z2829,Z2829⟩⟩,⟨⟨(R u80 Z602 80),Z4052,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1424 91),(R Z4666 u48 48),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2257 108),(R Z5735 u48 48),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2980 121),Z7001,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z759 80),Z4200,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1551,Z4989,Z1551,Z1551⟩,⟨(R u57 Z2499 57),Z6062,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3266,Z7254,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3566,(R (R (R Z7686 u24 24) u88 88) u128 128),(R u1 Z92 1)⟩,⟨(R u116 Z1019 116),Z4398,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1857,Z5195,Z1857,Z1857⟩,⟨(R u37 Z2708 37),(R (R (R Z6491 u24 24) u88 88) u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u65 Z437 65),Z3763,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1328,Z4560,Z1328,Z1328⟩,⟨(R u72 Z2053 72),Z5472,(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨Z2856,Z6830,Z2856,Z2856⟩⟩,⟨⟨(R Z642 u5 5),(R Z4095 u48 48),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1496,Z4696,Z1496,Z1496⟩,⟨(R u108 Z2274 108),(R Z5800 u48 48),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u116 Z3093 116),(R (R Z7083 u24 24) u88 88),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u80 Z816 80),Z4240,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u91 Z1592 91),Z5059,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2564 u52 52),Z6162,(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3323,(R (R Z7338 u24 24) u88 88),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3382,(R Z7376 u128 128),(R u1 Z11 1)⟩,⟨Z896,Z4292,Z896,Z896⟩,⟨Z1726,Z5102,Z1726,Z1726⟩,⟨Z2594,Z6250,Z2594,Z2594⟩⟩,⟨⟨(R u72 Z173 72),Z3620,(R Z7790 u128 128),(R u72 Z173 72)⟩,⟨(R u21 Z1100 21),Z4454,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1897 101),(R Z5293 u48 48),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2774 u38 38),(R Z6626 u128 128),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z507,Z3823,Z507,Z507⟩,⟨(R u27 Z1377 27),Z4600,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2145 108),Z5615,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2931 121),(R (R Z6905 u24 24) u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z692 u16 16),Z4134,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1517,Z4905,Z1517,Z1517⟩,⟨(R (R u46 (R Z2351 u38 38) 46) u48 48),Z5954,(R (R u46 (R Z2351 u38 38) 46) u48 48),(R (R u46 (R Z2351 u38 38) 46) u48 48)⟩,⟨(R u46 Z3166 46),(R Z7166 u128 128),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3439,Z7559,(R u65 Z30 65)⟩,⟨Z930,Z4328,Z930,Z930⟩,⟨Z1787,Z5128,Z1787,Z1787⟩,⟨(R u116 Z2675 116),(R (R Z6451 u24 24) u88 88),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u72 Z289 72),Z3668,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4496,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u37 Z1960 37),Z5360,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2803,(R (R Z6736 u24 24) u88 88),Z2803,Z2803⟩⟩,⟨⟨Z579,Z3866,Z579,Z579⟩,⟨(R u27 Z1396 27),Z4640,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2201 108),Z5693,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2952 57),Z6951,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z742,Z4176,Z742,Z742⟩,⟨Z1539,(R Z4945 u48 48),Z1539,Z1539⟩,⟨Z2427,Z6018,Z2427,Z2427⟩,⟨Z3219,Z7207,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3508,(R (R Z7655 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R u91 Z979 91),Z4370,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1845,Z5170,Z1845,Z1845⟩,⟨(R u116 Z2691 116),(R (R Z6475 u24 24) u88 88),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u72 Z386 72),Z3724,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1200 u85 85),Z4532,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1999 101),Z5439,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2834,Z6797,Z2834,Z2834⟩⟩,⟨⟨(R u108 Z606 108),Z4064,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1428 91),(R Z4671 u48 48),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2261 108),Z5748,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7028,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z765,Z4210,Z765,Z765⟩,⟨(R u27 Z1559 27),Z4999,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2529 121),Z6083,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3273,Z7269,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,Z7736,(R u65 Z115 65)⟩,⟨(R u116 Z1031 116),Z4408,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5227,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6498,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z459,Z3783,Z459,Z459⟩,⟨Z1332,Z4566,Z1332,Z1332⟩,⟨Z2058,Z5526,Z2058,Z2058⟩,⟨Z2861,Z6851,Z2861,Z2861⟩⟩,⟨⟨Z665,Z4102,Z665,Z665⟩,⟨Z1501,Z4706,Z1501,Z1501⟩,⟨(R u46 (R u37 Z2281 37) 46),Z5829,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R u57 Z3111 57),(R (R Z7108 u24 24) u88 88),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4252,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1603,(R Z5066 u48 48),Z1603,Z1603⟩,⟨(R u116 Z2570 116),Z6179,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3331,Z7343,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3388,(R (R Z7504 u24 24) u88 88),(R (R u1 Z18 1) u5 5)⟩,⟨Z905,Z4300,Z905,Z905⟩,⟨(R Z1737 u38 38),Z5110,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2616 u52 52),Z6264,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z191,Z3637,(R Z7816 u128 128),Z191⟩,⟨(R u21 Z1104 21),Z4464,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1902 101),Z5304,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2779 u38 38),Z6714,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z511,Z3833,Z511,Z511⟩,⟨(R u91 Z1381 91),Z4608,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2158 108),(R Z5636 u48 48),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2939 121),Z6909,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z702,Z4142,Z702,Z702⟩,⟨Z1525,Z4911,Z1525,Z1525⟩,⟨Z2382,Z5974,Z2382,Z2382⟩,⟨(R u46 Z3174 46),Z7177,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3446,(R (R Z7635 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z934,(R Z4342 u48 48),Z934,Z934⟩,⟨Z1812,Z5135,Z1812,Z1812⟩,⟨(R u116 Z2679 116),(R (R Z6455 u24 24) u88 88),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3691,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1160 21),Z4504,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1970 37),(R Z5401 u48 48),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2807,Z6750,Z2807,Z2807⟩⟩,⟨⟨(R Z589 u44 44),Z3888,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1400 27),(R Z4650 u48 48),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2222,Z5700,Z2222,Z2222⟩,⟨(R u57 Z2956 57),(R (R Z6974 u24 24) u88 88),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z749 u16 16),Z4186,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1543,Z4962,Z1543,Z1543⟩,⟨Z2432,Z6034,Z2432,Z2432⟩,⟨Z3253,(R (R Z7229 u24 24) u88 88),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3515,(R (R Z7662 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z989,Z4380,Z989,Z989⟩,⟨(R u108 Z1849 108),(R Z5177 u48 48),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2695 116),(R (R Z6483 u24 24) u88 88),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3746,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4540,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2032 u38 38) u48 48),Z5448,(R (R Z2032 u38 38) u48 48),(R (R Z2032 u38 38) u48 48)⟩,⟨Z2841,(R (R Z6819 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z618,Z4076,Z618,Z618⟩,⟨(R u21 Z1455 21),Z4678,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2266 108),Z5752,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7041 u24 24) u88 88),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4220,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u27 Z1566 27),(R Z5037 u48 48),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2548,Z6102,Z2548,Z2548⟩,⟨Z3282,(R (R Z7308 u24 24) u88 88),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3578,Z7745,(R u65 Z125 65)⟩,⟨(R u21 Z1046 21),Z4420,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1882 37),Z5242,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2734 101),Z6538,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z472,Z3789,Z472,Z472⟩,⟨Z1348,Z4574,Z1348,Z1348⟩,⟨(R u57 Z2083 57),(R Z5571 u48 48),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u116 Z2886 116),Z6858,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z670,Z4110,Z670,Z670⟩,⟨Z1505,Z4714,Z1505,Z1505⟩,⟨(R u37 Z2291 37),(R Z5849 u48 48),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3132 121),(R (R Z7115 u24 24) u88 88),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z826 80),Z4260,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u80 Z1635 80),Z5075,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2577,(R (R Z6188 u24 24) u88 88),Z2577,Z2577⟩,⟨Z3339,Z7353,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,(R (R (R Z7511 u24 24) u88 88) u128 128),(R u65 Z22 65)⟩,⟨Z909,Z4310,Z909,Z909⟩,⟨Z1760,Z5117,Z1760,Z1760⟩,⟨(R u116 Z2623 116),(R (R Z6355 u24 24) u88 88),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z247,Z3644,Z247,Z247⟩,⟨Z1114,Z4472,Z1114,Z1114⟩,⟨(R u101 Z1934 101),Z5327,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2794,Z6720,Z2794,Z2794⟩⟩,⟨⟨(R u27 Z522 27),Z3854,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1385 91),Z4618,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2170,Z5661,Z2170,Z2170⟩,⟨(R u121 Z2944 121),Z6922,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 Z709 80),Z4152,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1530,Z4916,Z1530,Z1530⟩,⟨(R Z2406 u48 48),Z5990,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7183,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3456,(R (R (R Z7642 u24 24) u88 88) u128 128),(R u1 Z38 1)⟩,⟨(R u27 Z945 27),Z4352,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1817,Z5146,Z1817,Z1817⟩,⟨(R u116 Z2683 116),(R (R Z6459 u24 24) u88 88),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R Z326 u5 5),Z3697,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1168,Z4516,Z1168,Z1168⟩,⟨(R u37 Z1974 37),Z5414,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2815,Z6762,Z2815,Z2815⟩⟩,⟨⟨Z593,Z3907,Z593,Z593⟩,⟨(R u27 Z1404 27),(R Z4658 u48 48),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2253 108),Z5721,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2976 121),(R (R (R Z6981 u24 24) u88 88) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4192,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1547,(R Z4984 u48 48),Z1547,Z1547⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z6053 u24 24) u88 88),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R Z3260 u128 128),(R (R Z7236 u24 24) u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3524,(R (R Z7679 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R (R Z1012 u24 24) u52 52),Z4388,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,⟨(R u108 Z1853 108),Z5184,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2699 116),(R (R Z6487 u24 24) u88 88),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3752,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4548,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u48 48),Z5462,(R (R (R Z2037 u8 8) u38 38) u48 48),(R (R (R Z2037 u8 8) u38 38) u48 48)⟩,⟨Z2851,(R (R Z6826 u24 24) u88 88),Z2851,Z2851⟩⟩,⟨⟨Z630,Z4084,Z630,Z630⟩,⟨Z1483,Z4686,Z1483,Z1483⟩,⟨(R u108 Z2270 108),(R Z5772 u48 48),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3052,(R (R Z7056 u24 24) u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4230,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u91 Z1585 91),Z5048,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2560,(R (R Z6123 u24 24) u88 88),Z2560,Z2560⟩,⟨Z3318,(R (R Z7332 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,(R Z7762 u128 128),(R u65 Z130 65)⟩,⟨(R u21 Z1055 21),Z4428,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u101 Z1889 101),Z5252,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2753,Z6572,Z2753,Z2753⟩⟩,⟨⟨Z480,Z3811,Z480,Z480⟩,⟨Z1353,Z4584,Z1353,Z1353⟩,⟨(R u121 Z2100 121),Z5587,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2909 u88 88) u128 128),Z6875,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u46 Z678 46),Z4118,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1509,Z4720,Z1509,Z1509⟩,⟨(R u101 Z2320 101),Z5854,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3142 121),Z7119,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4272,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5085,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2581 116),Z6198,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3353,Z7362,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3376,Z7372,(R u1 Z7 1)⟩,⟨Z887,(R Z4286 u48 48),Z887,Z887⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5098,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2586,(R (R Z6246 u24 24) u88 88),Z2586,Z2586⟩⟩,⟨⟨(R Z164 u8 8),Z3614,(R Z7775 u128 128),(R Z164 u8 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4446,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1894 101),(R Z5285 u48 48),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2764,Z6620,Z2764,Z2764⟩⟩,⟨⟨Z501,Z3818,Z501,Z501⟩,⟨(R u27 Z1364 27),(R Z4594 u48 48),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u46 Z2134 46),Z5595,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u57 Z2926 57),Z6899,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u46 Z689 46),Z4126,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1514,Z4730,Z1514,Z1514⟩,⟨(R u46 Z2339 46),Z5879,(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨Z3155,Z7142,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3434,Z7526,(R u65 Z27 65)⟩,⟨Z921,Z4320,Z921,Z921⟩,⟨Z1773,Z5124,Z1773,Z1773⟩,⟨Z2639,Z6394,Z2639,Z2639⟩⟩,⟨⟨(R u72 Z284 72),Z3663,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1141,(R Z4486 u48 48),Z1141,Z1141⟩,⟨(R Z1957 u110 110),Z5349,(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨Z2800,Z6728,Z2800,Z2800⟩⟩,⟨⟨Z560,Z3862,Z560,Z560⟩,⟨(R u91 Z1393 91),Z4628,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2197 108),(R Z5688 u48 48),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2949 57),(R (R Z6947 u24 24) u88 88),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z735,Z4168,Z735,Z735⟩,⟨Z1536,(R Z4930 u48 48),Z1536,Z1536⟩,⟨Z2420,Z5998,Z2420,Z2420⟩,⟨(R (R Z3210 u110 110) u128 128),Z7204,(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R (R Z7650 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u91 Z971 91),Z4364,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1831,(R Z5158 u48 48),Z1831,Z1831⟩,⟨(R u116 Z2688 116),(R (R Z6464 u24 24) u88 88),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3719,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z4526 u48 48),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z1996 101),Z5432,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2830,Z6776,Z2830,Z2830⟩⟩,⟨⟨(R u80 Z603 80),Z4058,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1425 91),(R Z4667 u48 48),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2258 108),(R Z5736 u48 48),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2981 121),Z7004,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z760 80),Z4202,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1553,Z4994,Z1553,Z1553⟩,⟨(R u121 Z2516 121),Z6066,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3268,Z7257,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3568,(R (R (R Z7687 u24 24) u88 88) u128 128),(R u1 Z99 1)⟩,⟨(R u116 Z1025 116),Z4400,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5196,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R (R Z6492 u24 24) u88 88) u128 128),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u65 Z441 65),Z3775,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,(R Z4562 u48 48),Z1329,Z1329⟩,⟨(R u72 Z2055 72),(R Z5474 u48 48),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2857,Z6839,Z2857,Z2857⟩⟩,⟨⟨(R Z643 u5 5),(R Z4096 u48 48),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1498 u85 85),Z4698,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2275 108),Z5812,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7084,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4244,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u91 Z1596 91),Z5060,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2565 u52 52),Z6172,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3325,(R (R Z7340 u24 24) u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3384,(R (R Z7501 u24 24) u88 88),(R u1 Z15 1)⟩,⟨Z898,Z4294,Z898,Z898⟩,⟨(R Z1733 u38 38),Z5103,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2606,Z6251,Z2606,Z2606⟩⟩,⟨⟨(R u72 Z174 72),Z3632,Z7809,(R u72 Z174 72)⟩,⟨(R u21 Z1101 21),Z4456,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1898 101),(R Z5295 u48 48),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2776 u38 38),Z6682,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z508,Z3824,Z508,Z508⟩,⟨(R u91 Z1378 91),Z4602,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2147 108),(R Z5618 u48 48),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2933 121),Z6906,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 Z698 80),Z4135,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1518,Z4906,Z1518,Z1518⟩,⟨(R (R u46 (R Z2353 u38 38) 46) u48 48),Z5961,(R (R u46 (R Z2353 u38 38) 46) u48 48),(R (R u46 (R Z2353 u38 38) 46) u48 48)⟩,⟨(R u46 Z3170 46),Z7170,(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3441,(R Z7560 u128 128),(R u65 Z31 65)⟩,⟨Z931,Z4330,Z931,Z931⟩,⟨Z1788,(R Z5131 u48 48),Z1788,Z1788⟩,⟨(R u116 Z2676 116),(R (R Z6452 u24 24) u88 88),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z298,Z3670,Z298,Z298⟩,⟨(R (R Z1145 u85 85) u88 88),Z4498,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u37 Z1961 37),Z5369,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2804,Z6737,Z2804,Z2804⟩⟩,⟨⟨(R Z586 u16 16),Z3868,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1397 27),Z4644,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2203 108),Z5695,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2953 57),(R (R Z6971 u24 24) u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z744,Z4178,Z744,Z744⟩,⟨Z1540,Z4947,Z1540,Z1540⟩,⟨Z2429,Z6020,Z2429,Z2429⟩,⟨Z3221,Z7210,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3509,(R (R Z7657 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u91 Z980 91),Z4372,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z1846 108),(R Z5173 u48 48),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2692 116),(R (R Z6476 u24 24) u88 88),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3742,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1254,Z4534,Z1254,Z1254⟩,⟨(R u101 Z2000 101),Z5441,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2837,Z6798,Z2837,Z2837⟩⟩,⟨⟨(R u80 Z608 80),Z4066,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1429 91),(R Z4672 u48 48),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2262 108),Z5749,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7029,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z768,Z4212,Z768,Z768⟩,⟨(R u27 Z1560 27),(R Z5029 u48 48),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2537,Z6084,Z2537,Z2537⟩,⟨Z3275,Z7270,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,Z7738,(R u65 Z116 65)⟩,⟨(R u116 Z1035 116),Z4410,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5228 u48 48),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6501,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z460,Z3784,Z460,Z460⟩,⟨Z1344,Z4568,Z1344,Z1344⟩,⟨Z2064,Z5529,Z2064,Z2064⟩,⟨Z2862,Z6853,Z2862,Z2862⟩⟩,⟨⟨Z666,Z4104,Z666,Z666⟩,⟨Z1502,Z4708,Z1502,Z1502⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z5844 u48 48),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u57 Z3112 57),(R (R Z7109 u24 24) u88 88),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4254,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1606,Z5068,Z1606,Z1606⟩,⟨(R u116 Z2571 116),(R (R Z6185 u24 24) u88 88),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3333,Z7344,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3390,(R (R Z7507 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z906,Z4302,Z906,Z906⟩,⟨Z1755,Z5113,Z1755,Z1755⟩,⟨(R Z2618 u52 52),Z6287,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3639,(R Z7817 u128 128),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1105 21),Z4466,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1903 101),Z5305,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2788,Z6715,Z2788,Z2788⟩⟩,⟨⟨Z512,Z3835,Z512,Z512⟩,⟨(R u91 Z1382 91),Z4610,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2159 108),(R Z5637 u48 48),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2940 121),Z6914,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z703,Z4144,Z703,Z703⟩,⟨Z1526,Z4913,Z1526,Z1526⟩,⟨Z2401,(R (R Z5981 u24 24) u88 88),Z2401,Z2401⟩,⟨(R u46 Z3178 46),Z7178,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨Z35,Z3447,(R (R Z7638 u24 24) u88 88),Z35⟩,⟨Z935,(R Z4344 u48 48),Z935,Z935⟩,⟨Z1813,Z5136,Z1813,Z1813⟩,⟨(R u116 Z2680 116),(R (R Z6456 u24 24) u88 88),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3692,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1162 21),Z4508,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1971 37),(R Z5402 u48 48),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2810,(R (R Z6752 u24 24) u88 88),Z2810,Z2810⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3891,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1401 27),(R Z4652 u48 48),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2250 108),Z5705,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2973 121),(R (R Z6977 u24 24) u88 88),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 Z751 80),Z4187,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1544,Z4967,Z1544,Z1544⟩,⟨Z2433,Z6036,Z2433,Z2433⟩,⟨Z3257,(R (R Z7230 u24 24) u88 88),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3517,(R (R Z7664 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z992,Z4382,Z992,Z992⟩,⟨(R u116 Z1850 116),Z5178,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2696 116),(R (R Z6484 u24 24) u88 88),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3747,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4542,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u48 48),Z5452,(R (R (R Z2033 u8 8) u38 38) u48 48),(R (R (R Z2033 u8 8) u38 38) u48 48)⟩,⟨Z2843,(R (R Z6820 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z619,Z4078,Z619,Z619⟩,⟨(R u21 Z1461 21),Z4680,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u108 Z2267 108),(R Z5754 u48 48),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7043,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z807 80),Z4222,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u27 Z1570 27),(R Z5039 u48 48),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2551,Z6114,Z2551,Z2551⟩,⟨(R Z3285 u48 48),Z7309,(R Z3285 u48 48),(R Z3285 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3579,Z7746,(R u65 Z126 65)⟩,⟨(R u21 Z1047 21),Z4422,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u37 Z1883 37),Z5244,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2738 101),Z6564,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z473,Z3791,Z473,Z473⟩,⟨Z1350,Z4576,Z1350,Z1350⟩,⟨Z2086,Z5572,Z2086,Z2086⟩,⟨Z2888,Z6860,Z2888,Z2888⟩⟩,⟨⟨Z671,Z4112,Z671,Z671⟩,⟨Z1506,Z4716,Z1506,Z1506⟩,⟨(R u101 Z2313 101),(R Z5850 u48 48),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3136 121),(R (R Z7116 u24 24) u88 88),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z830,Z4262,Z830,Z830⟩,⟨(R u80 Z1644 80),Z5076,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2578 116),Z6190,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3341,Z7354,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,Z7512,(R u65 Z23 65)⟩,⟨Z910,Z4312,Z910,Z910⟩,⟨Z1761,Z5119,Z1761,Z1761⟩,⟨(R u116 Z2626 116),(R (R Z6356 u24 24) u88 88),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3645,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1115,Z4474,Z1115,Z1115⟩,⟨(R u101 Z1935 101),Z5328,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2795,Z6721,Z2795,Z2795⟩⟩,⟨⟨(R u27 Z531 27),Z3858,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),Z4620,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2188,Z5666,Z2188,Z2188⟩,⟨(R u121 Z2945 121),Z6923,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4156,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1531,Z4918,Z1531,Z1531⟩,⟨(R Z2407 u48 48),Z5992,(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨(R Z3206 u128 128),Z7185,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,(R (R Z7643 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u27 Z951 27),Z4354,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1818,(R Z5150 u48 48),Z1818,Z1818⟩,⟨(R u116 Z2684 116),(R (R Z6460 u24 24) u88 88),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u72 Z333 72),Z3708,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1193,Z4518,Z1193,Z1193⟩,⟨(R u101 Z1985 101),Z5421,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2819,(R (R Z6767 u24 24) u88 88),Z2819,Z2819⟩⟩,⟨⟨(R u108 Z595 108),Z3931,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1421 91),(R Z4660 u48 48),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2254 108),Z5723,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2977 121),Z6983,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4194,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1548,Z4985,Z1548,Z1548⟩,⟨(R u80 Z2470 80),(R (R Z6054 u24 24) u88 88),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3262 u128 128),(R (R (R Z7237 u24 24) u88 88) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3525,(R (R Z7680 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R Z1013 u52 52),Z4390,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u116 Z1854 116),Z5185,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2700,(R (R Z6488 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z417 1),Z3754,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4550,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u72 Z2044 72),(R Z5466 u48 48),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2853,(R (R Z6827 u24 24) u88 88),Z2853,Z2853⟩⟩,⟨⟨Z634,Z4086,Z634,Z634⟩,⟨Z1489,Z4688,Z1489,Z1489⟩,⟨(R u108 Z2271 108),(R Z5773 u48 48),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3074 u52 52),Z7058,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4232,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u91 Z1586 91),Z5049,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2561,(R (R Z6124 u24 24) u88 88),Z2561,Z2561⟩,⟨Z3319,(R (R Z7333 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z3599,Z7766,Z139⟩,⟨(R u21 Z1057 21),Z4432,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1890 101),Z5253,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2754,Z6581,Z2754,Z2754⟩⟩,⟨⟨Z481,Z3813,Z481,Z481⟩,⟨Z1355,Z4586,Z1355,Z1355⟩,⟨(R u121 Z2102 121),Z5588,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2916 57),Z6876,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z679,Z4120,Z679,Z679⟩,⟨Z1510,Z4722,Z1510,Z1510⟩,⟨(R u101 Z2322 101),Z5869,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3143 121),Z7128,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4276,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5086,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2582 116),Z6201,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3359,Z7365,Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38787 ok38787)
