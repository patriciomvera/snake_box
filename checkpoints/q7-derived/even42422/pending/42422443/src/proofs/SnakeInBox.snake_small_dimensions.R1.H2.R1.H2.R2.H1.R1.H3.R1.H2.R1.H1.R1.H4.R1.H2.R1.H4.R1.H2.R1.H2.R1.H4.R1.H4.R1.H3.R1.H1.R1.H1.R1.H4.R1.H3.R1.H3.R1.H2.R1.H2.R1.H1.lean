import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s30644 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 88253503491431971867082756) (lf 9371702679952213475356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1459212463588810756) (lf 135804451029084) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 139104396091627) (lf 891820486949388356) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1206988891270258692) (lf 878300894658461736) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 33538124849165) (lf 1008911876090232876) (lf 33538124849165) (lf 33538124849165)) (node (lf 12544308438262509879364) (lf 8117261023746805940236) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1693419988264583224)) (node (node (lf 88520954929289) (lf 1135014321366990912) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023609) (lf 1144052859924365436) (lf 2023609) (lf 2023609)) (node (lf 16846119067) (lf 8707745992987516633114) (lf 16846119067) (lf 16846119067)) (lf 3383707)) (node (node (lf 52231030448159) (lf 92368640770088) (lf 52231030448159) (lf 52231030448159)) (node (lf 95509714830349899919622172) (lf 135800692539428) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13134604257418382426180) (lf 8707745998485074772004) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3440961))) (node (node (node (lf 873787397950718084) (lf 107214867136570) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 8265006121918684200988) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 693629116787933192) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 958547) (lf 1062958370958999622) (lf 958547) (lf 958547))) (node (node (lf 11879456909) (lf 107215269134380) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622121) (lf 139654083887148) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206597) (lf 738667312084975628) (lf 134705007206597) (lf 134705007206597)) (lf 9372081034554964132026)) (node (node (lf 1270046982769180699) (lf 1117009268907638868) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4362543145) (lf 98415418392584) (lf 4362543145) (lf 4362543145)) (node (lf 139103053717661) (lf 7305649331493499338784) (lf 139103053717661) (lf 139103053717661)) (lf 3162395)) (node (node (lf 18144022470681) (lf 837768496401563700) (lf 18144022470681) (lf 18144022470681)) (node (lf 1135012671898681500) (lf 98418102747184) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 130307497435301) (lf 999889284612472868) (lf 130307497435301) (lf 130307497435301)) (lf 3473749))) (node (node (node (lf 1613957) (lf 878300893584719896) (lf 1613957) (lf 1613957)) (node (lf 26940786647049) (lf 1117024659453181980) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490495625) (lf 792708306576998408) (lf 13490495625) (lf 13490495625)) (node (lf 8389599349) (lf 120954869743696) (lf 8389599349) (lf 8389599349))) (node (node (lf 14295474329) (lf 131954482987054) (lf 14295474329) (lf 14295474329)) (node (lf 1080969475564880040) (lf 9298167925027583557696) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14430150857) (lf 8191246158425383026700) (lf 14430150857) (lf 14430150857)) (lf 139104127525053)) (node (node (lf 51129237069837) (lf 131956697751652) (lf 51129237069837) (lf 51129237069837)) (node (lf 9150449853405299277976) (lf 999897532962947084) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699579551) (lf 8117450185926272122912) (lf 140202699579551) (lf 140202699579551)) (lf 3375401)) (node (node (lf 106113677910169) (lf 1026930675867746376) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325179) (lf 107764152909892) (lf 17114325179) (lf 17114325179)) (node (lf 16712081639) (lf 96764405874736) (lf 16712081639) (lf 16712081639)) (lf 3440993))) (node (node (node (lf 9740205152082650513412) (lf 1008913529384468508) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12416589993) (lf 9297996775047603634216) (lf 12416589993) (lf 12416589993)) (node (lf 1062970472097415308) (lf 891787501600555016) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16980549813)) (node (node (lf 14429642899) (lf 963877535123947578) (lf 14429642899) (lf 14429642899)) (node (lf 12416622757) (lf 9298185950421209350228) (lf 12416622757) (lf 12416622757)) (node (lf 15101141145) (lf 6051252716781923729434) (lf 15101141145) (lf 15101141145)) (lf 70927023841401)) (node (node (lf 121508719730843) (lf 85771571003420) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026797) (lf 882803943993278496) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010214945) (lf 990879887542419488) (lf 70925010214945) (lf 70925010214945)) (lf 3359031)) (node (node (lf 8265006124671624773784) (lf 1144037460319125600) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557171377) (lf 120958292295760) (lf 106115557171377) (lf 106115557171377)) (node (lf 1117024664420122792) (lf 8707755018878469062716) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3285391)))) (node (node (node (node (lf 286727) (lf 3441021) (lf 286727) (lf 286727)) (node (lf 88255274414894044227608580) (lf 1026906483658686492) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412670172896167502018) (lf 129754385465452) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139104127590605) (lf 107759522152516) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112160656195725) (lf 954870334661230632) (lf 112160656195725) (lf 112160656195725)) (node (lf 1433647) (lf 1135012667535654956) (lf 1433647) (lf 1433647)) (node (lf 14832804051) (lf 6936696424625011425292) (lf 14832804051) (lf 14832804051)) (lf 2056315)) (node (node (lf 12416458905) (lf 1008916280780783688) (lf 12416458905) (lf 12416458905)) (node (lf 1564839) (lf 806241099449761800) (lf 1564839) (lf 1564839)) (node (lf 53332555767837) (lf 990876586591518746) (lf 53332555767837) (lf 53332555767837)) (lf 3326217)) (node (node (lf 122606352326811) (lf 98965710602284) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472891) (lf 135800692785188) (lf 139101174472891) (lf 139101174472891)) (node (lf 15369789637) (lf 8191246171619522560036) (lf 15369789637) (lf 15369789637)) (lf 3227973))) (node (node (node (lf 4630585349) (lf 117660831580246) (lf 4630585349) (lf 4630585349)) (node (lf 11342766243) (lf 1080973872201269276) (lf 11342766243) (lf 11342766243)) (node (lf 44535120453701) (lf 720650712538939400) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056437) (lf 8707854103567829532742) (lf 2056437) (lf 2056437))) (node (node (lf 97316510998665) (lf 123158389325868) (lf 97316510998665) (lf 97316510998665)) (node (lf 1369121227842879528) (lf 9298167915131978907694) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 52232641372183) (lf 792710505600253964) (lf 52232641372183) (lf 52232641372183)) (lf 70926889492573)) (node (node (lf 102815008776339) (lf 1026938375871692886) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639529) (lf 1112477078286237708) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811278492) (lf 8707601881097975398432) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3359007)) (node (node (lf 35736342732825) (lf 1008905282241953844) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523358271) (lf 1112496872717058108) (lf 8523358271) (lf 8523358271)) (node (lf 13208400242012121219142) (lf 846773494351364144) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408215))) (node (node (node (lf 1122439) (lf 1008913529116033048) (lf 1122439) (lf 1122439)) (node (lf 10920724719606218145800) (lf 1080956280149180446) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1794253) (lf 792708308590264328) (lf 1794253) (lf 1794253)) (node (lf 8389566565) (lf 129749754937424) (lf 8389566565) (lf 8389566565))) (node (node (lf 810733705035399300) (lf 878307492533633076) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 483379) (lf 1144046259633373248) (lf 483379) (lf 483379)) (node (lf 16711950551) (lf 990868890010124300) (lf 16711950551) (lf 16711950551)) (lf 1139548160517701820)) (node (node (lf 51131384602653) (lf 131956831969382) (lf 51131384602653) (lf 51131384602653)) (node (lf 94905178124558541550665754) (lf 135799082319884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144037465621446814) (lf 891800692518862880) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3440943)) (node (node (lf 123708011454623) (lf 1144024266179592264) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 135802974240838) (lf 1581121) (lf 1581121)) (node (lf 16711999657) (lf 990888682427482160) (lf 16711999657) (lf 16711999657)) (lf 3391845))) (node (node (node (lf 92919001391241) (lf 1144021518205829148) (lf 92919001391241) (lf 92919001391241)) (node (lf 12550791331) (lf 9298113868637915480104) (lf 12550791331) (lf 12550791331)) (node (lf 778311) (lf 74774173319176) (lf 778311) (lf 778311)) (lf 9298276040562678857908)) (node (node (lf 7895918115861830975622) (lf 131954483085370) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16443154597) (lf 9298185957018279116896) (lf 16443154597) (lf 16443154597)) (node (lf 1117015867253227672) (lf 720660608143589402) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70927023808577)) (node (node (lf 103914654638221) (lf 1008892088102420508) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860085) (lf 135800424103968) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321377) (lf 1062937480372518944) (lf 15101321377) (lf 15101321377)) (lf 3522871)) (node (node (lf 1335331) (lf 1135043455203901560) (lf 1335331) (lf 1335331)) (node (lf 7121298999747529801888) (lf 135804584968272) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1117024664285675688) (lf 103361475641404) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 3244417) (lf 1335429) (lf 1335429)) (node (lf 125905424130181) (lf 9297942725255005323292) (lf 125905424130181) (lf 125905424130181)) (node (lf 8412670172895966150788) (lf 630578719991365640) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1135039063399416012) (lf 990899677543759940) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 11745353873) (lf 1035935127954047016) (lf 11745353873) (lf 11745353873)) (node (lf 12819243183) (lf 1135023662652096556) (lf 12819243183) (lf 12819243183)) (node (lf 14832804051) (lf 8117288045344570212364) (lf 14832804051) (lf 14832804051)) (lf 17114833147)) (node (node (lf 1515673) (lf 1117002671837872200) (lf 1515673) (lf 1515673)) (node (lf 2023591) (lf 1112496869227397128) (lf 2023591) (lf 2023591)) (node (lf 1567305453124878364) (lf 84670985928730) (lf 1567305453124878364) (lf 1567305453124878364)) (lf 3260685)) (node (node (lf 14966595743) (lf 116557896908844) (lf 14966595743) (lf 14966595743)) (node (lf 106115557138589) (lf 882803945067020336) (lf 106115557138589) (lf 106115557138589)) (node (lf 16443613413) (lf 990882084149657636) (lf 16443613413) (lf 16443613413)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 16107724944) (lf 9463472261) (lf 9463472261)) (node (lf 11745419427) (lf 9298113862040845713436) (lf 11745419427) (lf 11745419427)) (node (lf 1477224663142154308) (lf 6493992579054663139336) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2056439) (lf 999907976310145094) (lf 2056439) (lf 2056439))) (node (node (lf 1237139) (lf 138551552344108) (lf 1237139) (lf 1237139)) (node (lf 106114751783057) (lf 1080987067951611956) (lf 106114751783057) (lf 106114751783057)) (node (lf 14967038163) (lf 8117414146134136815628) (lf 14967038163) (lf 14967038163)) (lf 114852675792889672658288700)) (node (node (lf 981886983952629915) (lf 1144031966183538774) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416622745) (lf 846775145632071692) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701911) (lf 7305703374689027883040) (lf 69825498701911) (lf 69825498701911)) (lf 3211553)) (node (node (lf 10625756950164884652056) (lf 954865385248292922) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228243487) (lf 891820490371940420) (lf 4228243487) (lf 4228243487)) (node (lf 15504007367) (lf 882802291370393648) (lf 15504007367) (lf 15504007367)) (lf 3178845))) (node (node (node (lf 1368199) (lf 1135014318682636312) (lf 1368199) (lf 1368199)) (node (lf 11879653543) (lf 7379508364282998194206) (lf 11879653543) (lf 11879653543)) (node (lf 1925339) (lf 882780299124572168) (lf 1925339) (lf 1925339)) (node (lf 7852564533) (lf 999920070938050652) (lf 7852564533) (lf 7852564533))) (node (node (lf 954862087519223940) (lf 1026927929504596020) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1466515) (lf 8412670170690432434248) (lf 1466515) (lf 1466515)) (node (lf 16711868569) (lf 76974404534284) (lf 16711868569) (lf 16711868569)) (lf 70927023726655)) (node (node (lf 88521223397517) (lf 136355549569144) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685107355) (lf 891811142845382682) (lf 12685107355) (lf 12685107355)) (node (lf 70925010329693) (lf 891800695740088352) (lf 70925010329693) (lf 70925010329693)) (lf 3260721)) (node (node (lf 123705863938193) (lf 1135023663994601556) (lf 123705863938193) (lf 123705863938193)) (node (lf 70922862567457) (lf 1112511167039520838) (lf 70922862567457) (lf 70922862567457)) (node (lf 16711983305) (lf 96765614080048) (lf 16711983305) (lf 16711983305)) (lf 3408231))) (node (node (node (lf 7379454313395251101828) (lf 963877533244899358) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15704998050) (lf 9298167911833444024360) (lf 15704998050) (lf 15704998050)) (node (lf 5839167571) (lf 999873891449683976) (lf 5839167571) (lf 5839167571)) (lf 974935)) (node (node (lf 1261025489527685128) (lf 900827140743299136) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 466967) (lf 1144046261780856928) (lf 466967) (lf 466967)) (node (lf 14967087323) (lf 738675006653104154) (lf 14967087323) (lf 14967087323)) (lf 70926889394241)) (node (node (lf 14832345229) (lf 1134992877669023772) (lf 14832345229) (lf 14832345229)) (node (lf 35738221977645) (lf 135800424497184) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504023779) (lf 8117360116132747804708) (lf 15504023779) (lf 15504023779)) (lf 3506491)) (node (node (lf 15235063971) (lf 9371657643955939688476) (lf 15235063971) (lf 15235063971)) (node (lf 869299194036617376) (lf 12013387856) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925347) (lf 999902478752006204) (lf 1925347) (lf 1925347)) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 107213659177000) (lf 1597575) (lf 1597575)) (node (lf 1026913085091496068) (lf 8412553052910864777244) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12027736550504451858438) (lf 630578723212591112) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1648386740300070958) (lf 999906878006476868) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 11678236816) (lf 1144021519011135528) (lf 11678236816) (lf 11678236816)) (node (lf 1433767) (lf 1135030259721961516) (lf 1433767) (lf 1433767)) (node (lf 1810645) (lf 7231862344203410636812) (lf 1810645) (lf 1810645)) (lf 17114816747)) (node (node (lf 12416393353) (lf 1008922877850550356) (lf 12416393353) (lf 12416393353)) (node (lf 4362543157) (lf 98415418146824) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218709) (lf 999883787054333978) (lf 139103322218709) (lf 139103322218709)) (lf 3408153)) (node (node (lf 14966579351) (lf 16107307052) (lf 14966579351) (lf 14966579351)) (node (lf 864795044787683484) (lf 98418102501424) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 16443547813) (lf 90168544067620) (lf 16443547813) (lf 16443547813)) (lf 3293521))) (node (node (node (lf 1155205) (lf 878287699444989976) (lf 1155205) (lf 1155205)) (node (lf 15503515783) (lf 1080987066340999196) (lf 15503515783) (lf 15503515783)) (node (lf 1646791) (lf 8191093033839028895752) (lf 1646791) (lf 1646791)) (node (lf 2056371) (lf 108860241985606) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 900827139535339566) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607913) (lf 9298113881832055013440) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430036119) (lf 8707745985290935238668) (lf 14430036119) (lf 14430036119)) (lf 139105067049149)) (node (node (lf 18143888236557) (lf 1117015865977405536) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 1112497969007476748) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195735) (lf 8117414157129253093408) (lf 123710025195735) (lf 123710025195735)) (lf 3195173)) (node (node (lf 88521357631633) (lf 1135009370343440442) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953575583) (lf 1112510067393658948) (lf 12953575583) (lf 12953575583)) (node (lf 16175128805) (lf 891809490625151024) (lf 16175128805) (lf 16175128805)) (lf 3293533))) (node (node (node (lf 1122313) (lf 878300893853155356) (lf 1122313) (lf 1122313)) (node (lf 11879653541) (lf 1026913080728453160) (lf 11879653541) (lf 11879653541)) (node (lf 13758931085) (lf 891787498379329544) (lf 13758931085) (lf 13758931085)) (node (lf 16712114389) (lf 1062971565232980062) (lf 16712114389) (lf 16712114389))) (node (node (lf 5838675991) (lf 1144021519816441908) (lf 5838675991) (lf 5838675991)) (node (lf 11363716797751741530148) (lf 9371972920119112007752) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16711852233) (lf 990868892426141708) (lf 16711852233) (lf 16711852233)) (lf 140204511772894)) (node (node (lf 12684861595) (lf 1144050657881211000) (lf 12684861595) (lf 12684861595)) (node (lf 16845856923) (lf 1112511164086730778) (lf 16845856923) (lf 16845856923)) (node (lf 70925010329633) (lf 87968312852512) (lf 70925010329633) (lf 70925010329633)) (lf 3391797)) (node (node (lf 123708011454617) (lf 1026943870007279712) (lf 123708011454617) (lf 123708011454617)) (node (lf 96718788228421268288241712) (lf 135802974486598) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16712081577) (lf 882808889648119868) (lf 16712081577) (lf 16712081577)) (lf 3244397))) (node (node (node (lf 1155085) (lf 1116999920575774750) (lf 1155085) (lf 1155085)) (node (lf 59926672416805) (lf 1144046258022760488) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569875) (lf 6936669403027247153164) (lf 14698569875) (lf 14698569875)) (lf 2023639)) (node (node (lf 1261038684137005064) (lf 1026927930309902400) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1515699) (lf 1117024664285020260) (lf 1515699) (lf 1515699)) (node (lf 14967070931) (lf 7305757414586021543962) (lf 14967070931) (lf 14967070931)) (lf 3252619)) (node (node (lf 1302559) (lf 1026907586123563038) (lf 1302559) (lf 1302559)) (node (lf 68723570810909) (lf 1112496871106445348) (lf 68723570810909) (lf 68723570810909)) (node (lf 59930162520133) (lf 846766897281597476) (lf 59930162520133) (lf 59930162520133)) (lf 3309885)) (node (node (lf 29140078370853) (lf 7822176177757792567324) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 16576938064) (lf 1728707) (lf 1728707)) (node (lf 200119438647396) (lf 8117459212916736180292) (lf 200119438647396) (lf 200119438647396)) (lf 3473785))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 88255274414894044227608610) (lf 900805692213264412) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1459221259681832964) (lf 1062971569863491678) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 139104127639781) (lf 990899676335702084) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 85771571798148) (lf 878304193193394216) (lf 85771571798148) (lf 85771571798148)) (node (lf 59927477723173) (lf 1026926274868150316) (lf 59927477723173) (lf 59927477723173)) (node (lf 1531274456545771588) (lf 8191048000041778364428) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 1693423836756623416)) (node (node (lf 10805780631) (lf 1144021520621748288) (lf 10805780631) (lf 10805780631)) (node (lf 1564851) (lf 9372081032898448162936) (lf 1564851) (lf 1564851)) (node (lf 9224371956933029675162) (lf 891797393983979546) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211529)) (node (node (lf 86441664369572614550798358) (lf 900812294115098664) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 95509714830349899516968988) (lf 1112510065246175268) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13134604257418382426148) (lf 882795694300626980) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3547567))) (node (node (node (lf 1089541) (lf 107215269789760) (lf 1089541) (lf 1089541)) (node (lf 3154452519) (lf 8412580074508629049372) (lf 3154452519) (lf 3154452519)) (node (lf 8486466154191170060422) (lf 6051252706886319079432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811091) (lf 108859033780294) (lf 811091) (lf 811091))) (node (node (lf 10805715081) (lf 109964249595948) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605737) (lf 1135043453861691436) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832804037) (lf 738667313292935180) (lf 14832804037) (lf 14832804037)) (lf 2072701)) (node (node (lf 1270046982634954770) (lf 1135023667417153620) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 4362543129) (lf 806229005090111500) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811344076) (lf 738678305187987488) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3195163)) (node (node (lf 35736342749213) (lf 864790094165835828) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592315) (lf 98418102894640) (lf 4362592315) (lf 4362592315)) (node (lf 134705543946405) (lf 90168544313380) (lf 134705543946405) (lf 134705543946405)) (lf 3490133))) (node (node (node (lf 13221798021) (lf 878307490654584856) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061833) (lf 1135039057962696732) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490495625) (lf 8117360100739585015816) (lf 13490495625) (lf 13490495625)) (node (lf 8121131109) (lf 1062971565098647632) (lf 8121131109) (lf 8121131109))) (node (node (lf 12147957893) (lf 1116999921649516590) (lf 12147957893) (lf 12147957893)) (node (lf 1080961229026295952) (lf 9371954901322555981888) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16711868629) (lf 8707754992490189996044) (lf 16711868629) (lf 16711868629)) (lf 1139548161054703836)) (node (node (lf 51131384569883) (lf 1117018065000661092) (lf 51131384569883) (lf 51131384569883)) (node (lf 1531963) (lf 1062947927746248716) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479638) (lf 8191237162221244547104) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3424553)) (node (node (lf 123705863954585) (lf 131954818285640) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819226783) (lf 135802840268868) (lf 12819226783) (lf 12819226783)) (node (lf 16175128777) (lf 96765613834288) (lf 16175128777) (lf 16175128777)) (lf 3490145))) (node (node (node (lf 9740205152083657170950) (lf 131954482839580) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879653513) (lf 1080969474959999016) (lf 11879653513) (lf 11879653513)) (node (lf 663623) (lf 990866690986868744) (lf 663623) (lf 663623)) (lf 16443547861)) (node (node (lf 10671546503) (lf 1008913531397734458) (lf 10671546503) (lf 10671546503)) (node (lf 134702591025317) (lf 9298276022413756923988) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711950489) (lf 6936696432321592819738) (lf 16711950489) (lf 16711950489)) (lf 70927023841377)) (node (node (lf 10805813389) (lf 864776900026302492) (lf 10805813389) (lf 10805813389)) (node (lf 35738222026781) (lf 1112496870838009888) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450596896) (lf 8707863089876363362336) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3408183)) (node (node (lf 8265006124671624773776) (lf 1117018061578109028) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557171361) (lf 120954265763920) (lf 106115557171361) (lf 106115557171361)) (node (lf 1080990369708572840) (lf 891816087694917692) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3309935)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 131951864676380) (lf 125905424130211) (lf 125905424130211)) (node (lf 7822338331541218279556) (lf 5903588682303826657288) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9298240007368016167116) (lf 107760730112068) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112160656171140) (lf 963877533915988008) (lf 112160656171140) (lf 112160656171140)) (node (lf 11142328850567662002214) (lf 1144019866924613676) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14295916741) (lf 7231844329804901122060) (lf 14295916741) (lf 14295916741)) (lf 8523849851)) (node (node (lf 1319065) (lf 1026930679290298440) (lf 1319065) (lf 1319065)) (node (lf 1564823) (lf 1112485874110955528) (lf 1564823) (lf 1564823)) (node (lf 68725987057693) (lf 999883785980477466) (lf 68725987057693) (lf 68725987057693)) (lf 3178765)) (node (node (lf 10805829783) (lf 102264245534764) (lf 10805829783) (lf 10805829783)) (node (lf 103916399665309) (lf 98417297588260) (lf 103916399665309) (lf 103916399665309)) (node (lf 130307497681093) (lf 8707755005684329529380) (lf 130307497681093) (lf 130307497681093)) (lf 3260741))) (node (node (node (lf 2483134469) (lf 123158389719136) (lf 2483134469) (lf 2483134469)) (node (lf 11745435815) (lf 9298059818845317169180) (lf 11745435815) (lf 11745435815)) (node (lf 40136939708425) (lf 8117288043145546956808) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007267) (lf 990900777055387718) (lf 2007267) (lf 2007267))) (node (node (lf 792721505079361672) (lf 125357412614188) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1369129474381430828) (lf 8265006135112823734324) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12618104422856248672278) (lf 8117360102938608271372) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70926889492541)) (node (node (lf 120409073901723) (lf 131955758227542) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639513) (lf 806234502648332300) (lf 8120639513) (lf 8120639513)) (node (lf 9298154428528259072156) (lf 738678307201253408) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3440927)) (node (node (lf 53328528777241) (lf 1116991673299042356) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228341807) (lf 1112497972228702268) (lf 4228341807) (lf 4228341807)) (node (lf 13208400242012121219110) (lf 7305793455477668479024) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424599))) (node (node (node (lf 10134560903) (lf 1026927927625547800) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824421) (lf 963857187447603230) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925325) (lf 7231970428395444469768) (lf 1925325) (lf 1925325)) (node (lf 8389566549) (lf 129750962896976) (lf 8389566549) (lf 8389566549))) (node (node (lf 954848893111255172) (lf 900827139937992756) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1482931) (lf 9298276011418640646208) (lf 1482931) (lf 1482931)) (node (lf 15101255833) (lf 999876089399083020) (lf 15101255833) (lf 15101255833)) (lf 1139544861982818492)) (node (node (lf 51131384569869) (lf 1117019164512288870) (lf 51131384569869) (lf 51131384569869)) (node (lf 11585104751532957909018) (lf 806241100657721370) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1144036915530088606) (lf 8117459193125526880288) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3457327)) (node (node (lf 88521223381137) (lf 1008922874427998292) (lf 88521223381137) (lf 88521223381137)) (node (lf 70922862583857) (lf 990900781685899334) (lf 70922862583857) (lf 70922862583857)) (node (lf 16712081637) (lf 8707863098672456384560) (lf 16712081637) (lf 16712081637)) (lf 3457381))) (node (node (node (lf 110511187435657) (lf 878294296917508126) (lf 110511187435657) (lf 110511187435657)) (node (lf 12483674274) (lf 9371900844932887904296) (lf 12483674274) (lf 12483674274)) (node (lf 909383) (lf 74775381278728) (lf 909383) (lf 909383)) (lf 991351)) (node (node (lf 1253401) (lf 1116999922454822970) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759972) (lf 9298194964217533874272) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117010369560772760) (lf 8117288053041151606810) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70927023611969)) (node (node (lf 121506840682637) (lf 1026906486611935260) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064438813) (lf 1112510064977739808) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101304993) (lf 7231916400593078714404) (lf 15101304993) (lf 15101304993)) (lf 3359035)) (node (node (lf 2617548835) (lf 9298023787849274884120) (lf 2617548835) (lf 2617548835)) (node (lf 869299194305118384) (lf 129754385449040) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906726115) (lf 103362683600956) (lf 15906726115) (lf 15906726115)) (lf 3506547)))) (node (node (node (node (lf 1597573) (lf 107212585435160) (lf 1597573) (lf 1597573)) (node (lf 125906229436549) (lf 7379535384781250838556) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 8117197971152999383048) (lf 1630279) (lf 1630279)) (node (lf 1135037413930598604) (lf 990899678751719492) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 95668115996806) (lf 131954482937896) (lf 95668115996806) (lf 95668115996806)) (node (lf 1450159) (lf 1008923970718318636) (lf 1450159) (lf 1450159)) (node (lf 14295916741) (lf 8191075021639542636556) (lf 14295916741) (lf 14295916741)) (lf 16980599019)) (node (node (lf 101715631349897) (lf 1135017070347386952) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023575) (lf 891787497708085256) (lf 2023575) (lf 2023575)) (node (lf 1567320846489067548) (lf 8191345245313766752282) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3293453)) (node (node (lf 10671579287) (lf 117657408553004) (lf 10671579287) (lf 10671579287)) (node (lf 139101174472885) (lf 1112496871911751728) (lf 139101174472885) (lf 139101174472885)) (node (lf 15906676933) (lf 999889283538616356) (lf 15906676933) (lf 15906676933)) (lf 3457353))) (node (node (node (lf 1122437) (lf 136352529252472) (lf 1122437) (lf 1122437)) (node (lf 15503515811) (lf 8265105201110486532124) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 7231862342004387381256) (lf 13490512069) (lf 13490512069)) (node (lf 2023651) (lf 999907977518104646) (lf 2023651) (lf 2023651))) (node (node (lf 1269907) (lf 139651063988268) (lf 1269907) (lf 1269907)) (node (lf 132504104607919) (lf 8265006138411358617658) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134471) (lf 846753703142064140) (lf 14430134471) (lf 14430134471)) (lf 114852565098911132447113276)) (node (node (lf 981886983818403986) (lf 1026943873429831776) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622837) (lf 1112492471449255948) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001951) (lf 792721500716531744) (lf 53332690001951) (lf 53332690001951)) (lf 3244321)) (node (node (lf 10625756967207516225564) (lf 1008908580776837178) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341855) (lf 1112497972765573188) (lf 8523341855) (lf 8523341855)) (node (lf 15504007335) (lf 891809488611885104) (lf 15504007335) (lf 15504007335)) (lf 3195229))) (node (node (node (lf 1630343) (lf 1144021517937393688) (lf 1630343) (lf 1630343)) (node (lf 11342766217) (lf 9298023791147809767454) (lf 11342766217) (lf 11342766217)) (node (lf 128657491853506) (lf 8117450172732132589576) (lf 128657491853506) (lf 128657491853506)) (node (lf 7852433461) (lf 999920072146010204) (lf 7852433461) (lf 7852433461))) (node (node (lf 954862087519273092) (lf 131954483036212) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1482805) (lf 1080987069293789256) (lf 1482805) (lf 1482805)) (node (lf 15101239497) (lf 8191345237617185357836) (lf 15101239497) (lf 15101239497)) (lf 70927023595583)) (node (node (lf 103914654638235) (lf 138554572824700) (lf 103914654638235) (lf 103914654638235)) (node (lf 16845873339) (lf 98416626106394) (lf 16845873339) (lf 16845873339)) (node (lf 53332690051105) (lf 990879885126402080) (lf 53332690051105) (lf 53332690051105)) (lf 3309873)) (node (node (lf 123708011454621) (lf 1144030863249358932) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862534689) (lf 1062958375723958342) (lf 70922862534689) (lf 70922862534689)) (node (lf 16711983273) (lf 7305793462074738245692) (lf 16711983273) (lf 16711983273)) (lf 3539303))) (node (node (node (lf 7379454317793297612932) (lf 1008913529518686238) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128655344124066) (lf 9371954888128416448552) (lf 128655344124066) (lf 128655344124066)) (node (lf 14430150867) (lf 1062924286232985608) (lf 14430150867) (lf 14430150867)) (lf 2040055)) (node (node (lf 1261038684137005078) (lf 954870336271843392) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 516119) (lf 9298276029010826690656) (lf 516119) (lf 516119)) (node (lf 14832853203) (lf 738675008666370074) (lf 14832853203) (lf 14832853203)) (lf 70926620958785)) (node (node (lf 14832607389) (lf 810734804009386014) (lf 14832607389) (lf 14832607389)) (node (lf 68723839311925) (lf 806241101328810020) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504007331) (lf 792723701753053220) (lf 15504007331) (lf 15504007331)) (lf 3178813)) (node (node (lf 1368227) (lf 756690502258327580) (lf 1368227) (lf 1368227)) (node (lf 869298094524989600) (lf 7986856016) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 2056427) (lf 999902479959965756) (lf 2056427) (lf 2056427)) (lf 3408249)))) (node (node (node (node (lf 1335443) (lf 13087408172) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 9150422815860589019164) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 7231817306008113594376) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177905) (lf 1062957272789778500) (lf 16175177905) (lf 16175177905))) (node (node (lf 11678236806) (lf 107214061027372) (lf 11678236806) (lf 11678236806)) (node (lf 1564847) (lf 1144037459110920236) (lf 1564847) (lf 1564847)) (node (lf 16443416773) (lf 7305649320498383061004) (lf 16443416773) (lf 16443416773)) (lf 17114816699)) (node (node (lf 1269787) (lf 1026937276360065108) (lf 1269787) (lf 1269787)) (node (lf 3825639465) (lf 135798813491208) (lf 3825639465) (lf 3825639465)) (node (lf 123709890928797) (lf 6493992592248802672672) (lf 123709890928797) (lf 123709890928797)) (lf 3424537)) (node (node (lf 14966841503) (lf 136349106503724) (lf 14966841503) (lf 14966841503)) (node (lf 1135012671898730676) (lf 135801497845808) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15369543845) (lf 8707854084876131860516) (lf 15369543845) (lf 15369543845)) (lf 3342673))) (node (node (node (lf 11074117765) (lf 878294296514854936) (lf 11074117765) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 9371954881531346681884) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512009) (lf 738665113061720072) (lf 13490512009) (lf 13490512009)) (node (lf 1859763) (lf 999920069864292432) (lf 1859763) (lf 1859763))) (node (node (lf 12147957907) (lf 954870335063883822) (lf 12147957907) (lf 12147957907)) (node (lf 132503030800529) (lf 9298122889031309770816) (lf 132503030800529) (lf 132503030800529)) (node (lf 122609976631495) (lf 882782501369053196) (lf 122609976631495) (lf 122609976631495)) (lf 139104664527069)) (node (node (lf 33537319477275) (lf 1135030264486920288) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416524441) (lf 98415686582284) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862871) (lf 8191201133424225517600) (lf 140202833862871) (lf 140202833862871)) (lf 3227941)) (node (node (lf 106113677910173) (lf 1008911879311720512) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114341567) (lf 999906881429028932) (lf 17114341567) (lf 17114341567)) (node (lf 16711999717) (lf 990888681219424304) (lf 16711999717) (lf 16711999717)) (lf 3342685))) (node (node (node (lf 40134926082057) (lf 878307490923020316) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168319113) (lf 1144006672784916520) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906611405) (lf 8117459179931387346952) (lf 15906611405) (lf 15906611405)) (node (lf 16712114357) (lf 122054381518942) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838725143) (lf 878307492936286266) (lf 5838725143) (lf 5838725143)) (node (lf 103916265447589) (lf 8412724220483030745172) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295834777) (lf 999876090472939532) (lf 14295834777) (lf 14295834777)) (lf 140204511772862)) (node (node (lf 14832345243) (lf 1144052856904466556) (lf 14832345243) (lf 14832345243)) (node (lf 9224227824150620029082) (lf 1112479278651703328) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010313297) (lf 87969520812064) (lf 70925010313297) (lf 70925010313297)) (lf 3473717)) (node (node (lf 123708011454609) (lf 131956428898400) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691421873) (lf 108863664685126) (lf 106115691421873) (lf 106115691421873)) (node (lf 16174882985) (lf 891816085681651772) (lf 16174882985) (lf 16174882985)) (lf 3260781))) (node (node (node (lf 147336437276676) (lf 1135014319085289502) (lf 147336437276676) (lf 147336437276676)) (node (lf 33538393350157) (lf 9372080988917983051816) (lf 33538393350157) (lf 33538393350157)) (node (lf 8043744303020015894674) (lf 7231817308207136849932) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2039929)) (node (node (lf 10805780631) (lf 1035935129564659776) (lf 10805780631) (lf 10805780631)) (node (lf 1564857) (lf 1144046262049292388) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 8117414153830718210074) (lf 16846151899) (lf 16846151899)) (lf 3416479)) (node (node (lf 18144022454295) (lf 1116979578671136798) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570745373) (lf 891811143516471332) (lf 68723570745373) (lf 68723570745373)) (node (lf 59930162520101) (lf 7305793448880598712356) (lf 59930162520101) (lf 59930162520101)) (lf 3326269)) (node (node (lf 55528357437477) (lf 8264898035527627112476) (lf 55528357437477) (lf 55528357437477)) (node (lf 1859779) (lf 1112511168515915868) (lf 1859779) (lf 1859779)) (node (lf 200118431940652) (lf 8191246189211708604484) (lf 200118431940652) (lf 200118431940652)) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 954848888547016732) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1459221260487139332) (lf 135804585099358) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 139104396091621) (lf 999906875724660804) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918820095555379332) (lf 878307491728326696) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 59926403915789) (lf 131954280759340) (lf 59926403915789) (lf 59926403915789)) (node (lf 1531287651155091538) (lf 8707556834106585333772) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 2040053)) (node (node (lf 10268893321) (lf 954873085252239432) (lf 10268893321) (lf 10268893321)) (node (lf 1466535) (lf 806232303356608520) (lf 1466535) (lf 1466535)) (node (lf 1810525) (lf 8117459189826991996954) (lf 1810525) (lf 1810525)) (lf 3227913)) (node (node (lf 10551960982613844549654) (lf 131952670801960) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 106115557187765) (lf 1062947929356861476) (lf 106115557187765) (lf 106115557187765)) (node (lf 13134604253569890156580) (lf 882795695508586532) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3178821))) (node (node (node (lf 872488965) (lf 109964250185800) (lf 872488965) (lf 872488965)) (node (lf 6912548903) (lf 1080969474154692636) (lf 6912548903) (lf 6912548903)) (node (lf 1035945575395639430) (lf 7231844327605877866504) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 111830139851395718072385586) (lf 108860241739846) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456905) (lf 116561319460908) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681343016) (lf 1144050653250650156) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16443482325) (lf 7231916387398939181068) (lf 16443482325) (lf 16443482325)) (lf 70926889607277)) (node (node (lf 1270046982769172498) (lf 1144030866671910996) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 8120705081) (lf 1112473779751305228) (lf 8120705081) (lf 8120705081)) (node (lf 8265136760400524181660) (lf 8117306070738196004896) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3326235)) (node (node (lf 35736342749209) (lf 900818891184865332) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592303) (lf 882808893070671932) (lf 4362592303) (lf 4362592303)) (node (lf 9003074083391570215076) (lf 7231970450385677025328) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539285))) (node (node (node (lf 1105927) (lf 900827138058944536) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218145828) (lf 1144046257217454108) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1646729) (lf 8191147077034557440008) (lf 1646729) (lf 1646729)) (node (lf 8121131093) (lf 122053173428304) (lf 8121131093) (lf 8121131093))) (node (node (lf 14295670937) (lf 1135014320159031342) (lf 14295670937) (lf 14295670937)) (node (lf 8855301943827497287824) (lf 1117024661869101120) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14430150809) (lf 891789699415851020) (lf 14430150809) (lf 14430150809)) (lf 1139548161054703804)) (node (node (lf 33537319477261) (lf 1135032463510175844) (lf 33537319477261) (lf 33537319477261)) (node (lf 67624059232283) (lf 1112518859728715788) (lf 67624059232283) (lf 67624059232283)) (node (lf 1008928926708973726) (lf 8707745996286051516448) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3457321)) (node (node (lf 106113677910161) (lf 1117002668415320136) (lf 106113677910161) (lf 106113677910161)) (node (lf 17114325167) (lf 107764153057348) (lf 17114325167) (lf 17114325167)) (node (lf 16175128745) (lf 8191345257408394657840) (lf 16175128745) (lf 16175128745)) (lf 3514795))) (node (node (node (lf 9740205152083657170948) (lf 1116999920441557020) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12416524425) (lf 9371846801737359360040) (lf 12416524425) (lf 12416524425)) (node (lf 778321) (lf 999873890375827464) (lf 778321) (lf 778321)) (lf 16443547829)) (node (node (lf 14429708439) (lf 1026927929907249210) (lf 14429708439) (lf 14429708439)) (node (lf 12685058213) (lf 9298167937122211463254) (lf 12685058213) (lf 12685058213)) (node (lf 16711753881) (lf 7231844337501482516506) (lf 16711753881) (lf 16711753881)) (lf 70927023841345)) (node (node (lf 12684894365) (lf 900805697045331996) (lf 12684894365) (lf 12684894365)) (node (lf 68723839311931) (lf 891811143248035872) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101321437) (lf 999887085589217312) (lf 15101321437) (lf 15101321437)) (lf 3424567)) (node (node (lf 8265006124671624741008) (lf 1135032460087623780) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557105825) (lf 135804450734160) (lf 106115557105825) (lf 106115557105825)) (node (lf 1117019166727536808) (lf 891816088902877244) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 125906229436579) (lf 1116978477548273692) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 6493884492663606050824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1135039063399416036) (lf 8191345268403510935620) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10671497351) (lf 1008913530189774888) (lf 10671497351) (lf 10671497351)) (node (lf 1360147564766552102) (lf 1144024264971190316) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 1745107) (lf 7305631306099873546252) (lf 1745107) (lf 1745107)) (lf 8389615675)) (node (node (lf 12416393353) (lf 1035937878545055816) (lf 12416393353) (lf 12416393353)) (node (lf 2023615) (lf 882780298319126536) (lf 2023615) (lf 2023615)) (node (lf 68725718556701) (lf 1062934181703188506) (lf 68725718556701) (lf 68725718556701)) (lf 3195149)) (node (node (lf 122606352326807) (lf 105562780467244) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021045) (lf 135800692932644) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307497681061) (lf 891802893555384356) (lf 130307497681061) (lf 130307497681061)) (lf 3293509))) (node (node (node (lf 4630618117) (lf 125357412974692) (lf 4630618117) (lf 4630618117)) (node (lf 11342766215) (lf 8412670146501176623132) (lf 11342766215) (lf 11342766215)) (node (lf 44535120453641) (lf 8191075019440519381000) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007251) (lf 990900778263347270) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 16107724844) (lf 1204243) (lf 1204243)) (node (lf 1369129474381414440) (lf 9298023803242437673012) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12618104419007622332438) (lf 7231970430594467725324) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 70926889361469)) (node (node (lf 837756402579759250) (lf 1117010368419266646) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526453) (lf 1112479277309526028) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976408625308) (lf 738678308409212960) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3490079)) (node (node (lf 53330676293657) (lf 1144013271063314484) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228341791) (lf 1112510066856788028) (lf 4228341791) (lf 4228341791)) (node (lf 13208400238163494748198) (lf 882802289357127728) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490135))) (node (node (node (lf 13355786375) (lf 131954482806808) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 1008893184392396830) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794243) (lf 7305757404690416893960) (lf 1794243) (lf 1794243)) (node (lf 8389566517) (lf 8590835792) (lf 8389566517) (lf 8389566517))) (node (node (lf 954862087519273106) (lf 954870335466537012) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1532083) (lf 9372062987713613070400) (lf 1532083) (lf 1532083)) (node (lf 16711868617) (lf 1062926485121794060) (lf 16711868617) (lf 16711868617)) (lf 2089087)) (node (node (lf 10478164998020239958042) (lf 1135033563021803622) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819341499) (lf 1112492472388780058) (lf 12819341499) (lf 12819341499)) (node (lf 1843297) (lf 8191246169420499304480) (lf 1843297) (lf 1843297)) (lf 3211569)) (node (node (lf 106113677893785) (lf 1026937272937513044) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221944865) (lf 1112510067527876678) (lf 35738221944865) (lf 35738221944865)) (node (lf 16175112393) (lf 999895881682239536) (lf 16175112393) (lf 16175112393)) (lf 3539301))) (node (node (node (lf 6198790635083801870468) (lf 878307491057238046) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15704899746) (lf 8412724196293774934056) (lf 15704899746) (lf 15704899746)) (node (lf 909407) (lf 990866693402886152) (lf 909407) (lf 909407)) (lf 1040503)) (node (node (lf 18143619768329) (lf 1135014320964337722) (lf 18143619768329) (lf 18143619768329)) (node (lf 516153) (lf 1117024664016584800) (lf 516153) (lf 516153)) (node (lf 1117015867253129368) (lf 8707583863400931000346) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70926889590881)) (node (node (lf 121508719763613) (lf 131951865495580) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860077) (lf 1062947929088426016) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709958095008) (lf 7305703376888051138596) (lf 123709958095008) (lf 123709958095008)) (lf 3391803)) (node (node (lf 11208532131) (lf 7895918118056491204636) (lf 11208532131) (lf 11208532131)) (node (lf 869299194305118368) (lf 135805524607056) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16846266603) (lf 990895279497248828) (lf 16846266603) (lf 16846266603)) (lf 3539315)))) (node (node (node (node (lf 1204359) (lf 107212853870620) (lf 1204359) (lf 1204359)) (node (lf 810740302977712260) (lf 7822257242551085383708) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 6912811079) (lf 8707493781512778776584) (lf 6912811079) (lf 6912811079)) (node (lf 1135039063399366860) (lf 8707863109667572662340) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10604380294) (lf 1116999921246863400) (lf 10604380294) (lf 10604380294)) (node (lf 11879702695) (lf 1144031961552699436) (lf 11879702695) (lf 11879702695)) (node (lf 14832804037) (lf 8707583855704349605900) (lf 14832804037) (lf 14832804037)) (lf 16980599003)) (node (node (lf 10805780617) (lf 1144024269602144328) (lf 10805780617) (lf 10805780617)) (node (lf 9076653869361316282518) (lf 891811141637423112) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1567320846287667228) (lf 8707854079378573721626) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 3326221)) (node (node (lf 12819095707) (lf 123154966773804) (lf 12819095707) (lf 12819095707)) (node (lf 139101174472861) (lf 891811144321777712) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906676901) (lf 1062939679261327396) (lf 15906676901) (lf 15906676901)) (lf 3211601))) (node (node (node (lf 11074084997) (lf 138551552508028) (lf 11074084997) (lf 11074084997)) (node (lf 11745419399) (lf 9371909845535072895004) (lf 11745419399) (lf 11745419399)) (node (lf 13490512069) (lf 7305649318299359805448) (lf 13490512069) (lf 13490512069)) (node (lf 2056419) (lf 1062958371093446726) (lf 2056419) (lf 2056419))) (node (node (lf 1728659) (lf 878300895061114926) (lf 1728659) (lf 1728659)) (node (lf 132503030849681) (lf 1080987068354265146) (lf 132503030849681) (lf 132503030849681)) (node (lf 14967038151) (lf 882782498147827724) (lf 14967038151) (lf 14967038151)) (lf 139105067180253)) (node (node (lf 981886983952621714) (lf 1035951072684589152) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526441) (lf 1112496869495832588) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701855) (lf 7231970441589584003104) (lf 69825498701855) (lf 69825498701855)) (lf 3277089)) (node (node (lf 10625756967207516225560) (lf 1026922979286351930) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575611) (lf 107764152664132) (lf 12953575611) (lf 12953575611)) (node (lf 15503777959) (lf 8117459201921619902512) (lf 15503777959) (lf 15503777959)) (lf 3244381))) (node (node (node (lf 13355901063) (lf 878288799225069596) (lf 13355901063) (lf 13355901063)) (node (lf 101716705222821) (lf 1135039058096914462) (lf 101716705222821) (lf 101716705222821)) (node (lf 14832738501) (lf 882780301137838088) (lf 14832738501) (lf 14832738501)) (node (lf 16980582645) (lf 1062970465721352284) (lf 16980582645) (lf 16980582645))) (node (node (lf 1237015) (lf 1116999922052169780) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 9298167929425630068808) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711950549) (lf 8707854071681992327180) (lf 16711950549) (lf 16711950549)) (lf 115457138711704186634616894)) (node (node (lf 121506840682651) (lf 139654084452478) (lf 121506840682651) (lf 121506840682651)) (node (lf 138001394393243) (lf 135800021450778) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010329681) (lf 999887084515360800) (lf 70925010329681) (lf 70925010329681)) (lf 3326257)) (node (node (lf 106113677861009) (lf 1008923973939626070) (lf 106113677861009) (lf 106113677861009)) (node (lf 70922862469153) (lf 1112518863621029958) (lf 70922862469153) (lf 70922862469153)) (node (lf 15369576617) (lf 8117450201319434911804) (lf 15369576617) (lf 15369576617)) (lf 3178861))) (node (node (node (lf 7379454317793767399558) (lf 1026927928028200990) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 33538393350181) (lf 1117024660258488360) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698602707) (lf 74775381524488) (lf 14698602707) (lf 14698602707)) (lf 2089207)) (node (node (lf 1261038683667218440) (lf 963877535526600768) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 319511) (lf 9372063005305799114848) (lf 319511) (lf 319511)) (node (lf 16846135515) (lf 792718202181648410) (lf 16846135515) (lf 16846135515)) (lf 14167680482238421270592)) (node (node (lf 121508719730829) (lf 963857191340261406) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311901) (lf 846775147242684452) (lf 68723839311901) (lf 68723839311901)) (node (lf 8634112179769926238370) (lf 7231970443788607258660) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195197)) (node (node (lf 1859747) (lf 6862945485923151052828) (lf 1859747) (lf 1859747)) (node (lf 1614019) (lf 16576790608) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 1062952873535307836) (lf 1941613) (lf 1941613)) (lf 3424633)))) (node (node (node (node (lf 1597587) (lf 107214061830190) (lf 1597587) (lf 1597587)) (node (lf 1026919682161262724) (lf 7379562406379015110684) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035945575462789314) (lf 7305604282303086018568) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16175169712) (lf 990900775847329862) (lf 16175169712) (lf 16175169712))) (node (node (lf 9731940489) (lf 107214463729708) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 136355548954668) (lf 1450033) (lf 1450033)) (node (lf 1745093) (lf 738667310071709708) (lf 1745093) (lf 1745093)) (lf 16846250171)) (node (node (lf 32437673631771) (lf 1035944475614822484) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639449) (lf 999897532694511624) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218701) (lf 6936714450018637217824) (lf 139103322218701) (lf 139103322218701)) (lf 3490073)) (node (node (lf 8191210140627843104918) (lf 138548129792044) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1135012671898730652) (lf 990890336124108848) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 134706081079493) (lf 990882085357715492) (lf 134706081079493) (lf 134706081079493)) (lf 3375445))) (node (node (node (lf 13221601413) (lf 107212584615960) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 1080989265364287516) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 7231916385199915925512) (lf 13490512009) (lf 13490512009)) (node (lf 9224480056518695862450) (lf 1062970465587003472) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147990675) (lf 1008913530592428078) (lf 12147990675) (lf 12147990675)) (node (lf 132504104607889) (lf 1080987068756918336) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798001593970114710) (lf 891789697402585100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104664527037)) (node (node (lf 51129505521691) (lf 1144037463741677664) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622825) (lf 135799081926668) (lf 16711622825) (lf 16711622825)) (node (lf 123710025162911) (lf 846764698258341920) (lf 123710025162911) (lf 123710025162911)) (lf 3260709)) (node (node (lf 123705863954589) (lf 131954281414720) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325103) (lf 1112511166905303108) (lf 12819325103) (lf 12819325103)) (node (lf 15504023753) (lf 999895880608383024) (lf 15504023753) (lf 15504023753)) (lf 3318163))) (node (node (node (lf 9740061028098481635332) (lf 954870333855924252) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12416524453) (lf 1080962877890134056) (lf 12416524453) (lf 12416524453)) (node (lf 14832738445) (lf 8191246156226359771144) (lf 14832738445) (lf 14832738445)) (lf 16980549861)) (node (node (lf 10671562903) (lf 900827140340645946) (lf 10671562903) (lf 10671562903)) (node (lf 12685090997) (lf 9150593983432754987092) (lf 12685090997) (lf 12685090997)) (node (lf 16711852185) (lf 1062926485256241164) (lf 16711852185) (lf 16711852185)) (lf 1148555360443547838)) (node (node (lf 103914386186381) (lf 810731505474502680) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548349) (lf 806241101060374560) (lf 1548349) (lf 1548349)) (node (lf 53332555735073) (lf 8191345248612301635616) (lf 53332555735073) (lf 53332555735073)) (lf 3506485)) (node (node (lf 7084274890716363292816) (lf 1117015862554853472) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115691421857) (lf 135802974634054) (lf 106115691421857) (lf 106115691421857)) (node (lf 16711753897) (lf 8117459208518689669180) (lf 16711753897) (lf 16711753897)) (lf 3309933))) (node (node (node (lf 147337511018500) (lf 1144021518340046878) (lf 147337511018500) (lf 147337511018500)) (node (lf 59927477755949) (lf 131953878057004) (lf 59927477755949) (lf 59927477755949)) (node (lf 1744981) (lf 7305604284502109274124) (lf 1744981) (lf 1744981)) (lf 1693423836756623476)) (node (node (lf 10268893321) (lf 131954483134528) (lf 10268893321) (lf 10268893321)) (node (lf 1515687) (lf 1135043461646352504) (lf 1515687) (lf 1515687)) (node (lf 14967070875) (lf 882790194729222170) (lf 14967070875) (lf 14967070875)) (lf 3514795)) (node (node (lf 52229017165851) (lf 1134993977180651550) (lf 52229017165851) (lf 52229017165851)) (node (lf 95507501207548606221221916) (lf 1112497970618089508) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 64328745918533) (lf 882795692287361060) (lf 64328745918533) (lf 64328745918533)) (lf 3350935)) (node (node (lf 55528894308389) (lf 1080956280014962716) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 1112518865097424988) (lf 1613893) (lf 1613893)) (node (lf 200119438647340) (lf 8707755023276515573828) (lf 200119438647340) (lf 200119438647340)) (lf 3539321))))) (node (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 88255274414894044026257412) (lf 1008892084880769052) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377247941) (lf 135804585246814) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104396091597) (lf 1062957271447371844) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112159850864772) (lf 900827139132686376) (lf 112159850864772) (lf 112159850864772)) (node (lf 59927477723149) (lf 1116998268757737516) (lf 59927477723149) (lf 59927477723149)) (node (lf 1531287651155091524) (lf 6051252709085342334988) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 2039993)) (node (node (lf 10805780617) (lf 963880284506996808) (lf 10805780617) (lf 10805780617)) (node (lf 1466519) (lf 1112479277041090568) (lf 1466519) (lf 1466519)) (node (lf 68725987057749) (lf 891797395997245466) (lf 68725987057749) (lf 68725987057749)) (lf 3260681)) (node (node (lf 10805829787) (lf 1134999474738790440) (lf 10805829787) (lf 10805829787)) (node (lf 106115557187741) (lf 98417297440804) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906676963) (lf 891802891542118436) (lf 15906676963) (lf 15906676963)) (lf 3195205))) (node (node (node (lf 2483101701) (lf 116561319952468) (lf 2483101701) (lf 2483101701)) (node (lf 6912598055) (lf 8412616103305648078876) (lf 6912598055) (lf 6912598055)) (node (lf 1646665) (lf 7305631303900850290696) (lf 1646665) (lf 1646665)) (node (lf 2023669) (lf 8191345269503022563398) (lf 2023669) (lf 2023669))) (node (node (lf 11879587985) (lf 117660831105068) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681343016) (lf 1144052852273938476) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1761367) (lf 7305703363693911605260) (lf 1761367) (lf 1761367)) (lf 70926889558125)) (node (node (lf 102815008792731) (lf 1008923977362178134) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825541145) (lf 806232303625043980) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344028) (lf 8191093047033168429088) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3490077)) (node (node (lf 53328528793625) (lf 954862086713409588) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592287) (lf 882808889044140092) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 7305757426680649449520) (lf 1892455) (lf 1892455)) (lf 3359063))) (node (node (node (lf 4764803079) (lf 954870333587488792) (lf 4764803079) (lf 4764803079)) (node (lf 10920724715757726105608) (lf 9298275991627431346204) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1679555) (lf 8707655911099364409352) (lf 1679555) (lf 1679555)) (node (lf 8121131061) (lf 122054381387856) (lf 8121131061) (lf 8121131061))) (node (node (lf 14295670941) (lf 1144021519413788718) (lf 14295670941) (lf 14295670941)) (node (lf 434227) (lf 1135039060378615872) (lf 434227) (lf 434227)) (node (lf 15101255881) (lf 891789700623810572) (lf 15101255881) (lf 15101255881)) (lf 1139548161054572732)) (node (node (lf 51129505521677) (lf 1144039662764933220) (lf 51129505521677) (lf 51129505521677)) (node (lf 11585104751533025091634) (lf 98415686828044) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1144037465621479582) (lf 882793496485330976) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3522857)) (node (node (lf 123705863954577) (lf 1135017066924834888) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114325151) (lf 108863664291910) (lf 17114325151) (lf 17114325151)) (node (lf 16711999689) (lf 8707854091473201627184) (lf 16711999689) (lf 16711999689)) (lf 3375461))) (node (node (node (lf 84122371432583) (lf 1135014318951071772) (lf 84122371432583) (lf 84122371432583)) (node (lf 6789194545579406164104) (lf 8265096200508301541416) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 909393) (lf 1062924286098538504) (lf 909393) (lf 909393)) (lf 16443416757)) (node (node (lf 14429642887) (lf 1035935129162006586) (lf 14429642887) (lf 14429642887)) (node (lf 16443220149) (lf 1135039061855010902) (lf 16443220149) (lf 16443220149)) (node (lf 1008923978503880856) (lf 7305631313796454940698) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70927023808609)) (node (node (lf 14832378013) (lf 954848892573876252) (lf 14832378013) (lf 14832378013)) (node (lf 33539064504365) (lf 98417028759584) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025212065) (lf 999887086797176864) (lf 123710025212065) (lf 123710025212065)) (lf 3506487)) (node (node (lf 8265006124671490523280) (lf 138554572406908) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115288670369) (lf 122057803939920) (lf 106115288670369) (lf 106115288670369)) (node (lf 1117024664419893416) (lf 999902477678149692) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 3211649) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 1134992876326191132) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 7305541231908302716936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1080994218402152652) (lf 8707854102468317904964) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11745239175) (lf 1026927928699289640) (lf 11745239175) (lf 11745239175)) (node (lf 11879702695) (lf 1008922871206674476) (lf 11879702695) (lf 11879702695)) (node (lf 121510330785989) (lf 720652911562194956) (lf 121510330785989) (lf 121510330785989)) (lf 8523833403)) (node (node (lf 1253513) (lf 131954818703432) (lf 1253513) (lf 1253513)) (node (lf 1368215) (lf 882803942382665736) (lf 1368215) (lf 1368215)) (node (lf 1567320846489067604) (lf 84669777969178) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 3244301)) (node (node (lf 12819112095) (lf 109960827043884) (lf 12819112095) (lf 12819112095)) (node (lf 139100906021021) (lf 846775148047990832) (lf 139100906021021) (lf 139100906021021)) (node (lf 125909316706469) (lf 891802894763343908) (lf 125909316706469) (lf 125909316706469)) (lf 3342661))) (node (node (node (lf 4630814725) (lf 126456924602470) (lf 4630814725) (lf 4630814725)) (node (lf 15503532199) (lf 1080980469271134236) (lf 15503532199) (lf 15503532199)) (node (lf 44535120437257) (lf 720650714552205320) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007219) (lf 8707863110767084290118) (lf 2007219) (lf 2007219))) (node (node (lf 5570256915) (lf 136352529055788) (lf 5570256915) (lf 5570256915)) (node (lf 106114751783081) (lf 9371846808334429126708) (lf 106114751783081) (lf 106114751783081)) (node (lf 12618104422856248573974) (lf 7305757406889440149516) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 68726792364093)) (node (node (lf 981871590655615122) (lf 1135024766928781398) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416622761) (lf 806241099718197260) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 7231916398394055458848) (lf 1826911) (lf 1826911)) (lf 3178785)) (node (node (lf 10625612834976808796184) (lf 900822189719748666) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523341883) (lf 1112518862949941308) (lf 8523341883) (lf 8523341883)) (node (lf 13208400242012120989734) (lf 8117450194722365145136) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3539287))) (node (node (node (lf 1237127) (lf 1116999920173121560) (lf 1237127) (lf 1237127)) (node (lf 11342766245) (lf 1144001175226777630) (lf 11342766245) (lf 11342766245)) (node (lf 1925315) (lf 7305793433487435923464) (lf 1925315) (lf 1925315)) (node (lf 7852564565) (lf 8707863122861712195676) (lf 7852564565) (lf 7852564565))) (node (node (lf 954862087250788484) (lf 1008913530995081268) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1466531) (lf 9372081002112122585152) (lf 1466531) (lf 1466531)) (node (lf 14430052505) (lf 76973196574732) (lf 14430052505) (lf 14430052505)) (lf 70927023726687)) (node (node (lf 10805813403) (lf 1144040762276560998) (lf 10805813403) (lf 10805813403)) (node (lf 138001528627387) (lf 882803943590625306) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332690051153) (lf 891800694532128800) (lf 53332690051153) (lf 53332690051153)) (lf 3244337)) (node (node (lf 106113677893777) (lf 1117009265485086804) (lf 106113677893777) (lf 106113677893777)) (node (lf 70922862567473) (lf 999907980940656710) (lf 70922862567473) (lf 70922862567473)) (node (lf 16175112361) (lf 1062946277673500720) (lf 16175112361) (lf 16175112361)) (lf 3359079))) (node (node (node (lf 7379382255801213173892) (lf 954870333990141982) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15704998062) (lf 1080987067146305576) (lf 15704998062) (lf 15704998062)) (node (lf 184724396580936) (lf 8707863076682223829000) (lf 184724396580936) (lf 184724396580936)) (lf 974951)) (node (node (lf 10330428900450345598984) (lf 1144021520219095098) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 466983) (lf 1135039062526099552) (lf 466983) (lf 466983)) (node (lf 1117015867118911640) (lf 720660610156855322) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70926889590849)) (node (node (lf 12684861581) (lf 1116978479159509020) (lf 12684861581) (lf 12684861581)) (node (lf 68723570860061) (lf 1112518861070893088) (lf 68723570860061) (lf 68723570860061)) (node (lf 6913040483) (lf 792723699739787300) (lf 6913040483) (lf 6913040483)) (lf 3440955)) (node (node (lf 1351843) (lf 8264852999531353325596) (lf 1351843) (lf 1351843)) (node (lf 869299194305052832) (lf 7382630451) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1941739) (lf 8707863105269526151228) (lf 1941739) (lf 1941739)) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 107212988088350) (lf 1335431) (lf 1335431)) (node (lf 1026919682362613922) (lf 8264979100320919928860) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 56630687899719) (lf 630578722004631560) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438291503) (lf 999906876798517316) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11678122118) (lf 1135014319756378152) (lf 11678122118) (lf 11678122118)) (node (lf 12819243183) (lf 131956428505132) (lf 12819243183) (lf 12819243183)) (node (lf 16443482325) (lf 720652913575460876) (lf 16443482325) (lf 16443482325)) (lf 16980598971)) (node (node (lf 12416458905) (lf 963886881576763476) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 1112497968739041288) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441811996) (lf 8707863086577828479002) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3375385)) (node (node (lf 14966579355) (lf 125353990062124) (lf 14966579355) (lf 14966579355)) (node (lf 139100905971869) (lf 1112497971423395888) (lf 139100905971869) (lf 139100905971869)) (node (lf 16443547845) (lf 90167336108068) (lf 16443547845) (lf 16443547845)) (lf 3244369))) (node (node (node (lf 13221568645) (lf 139651064135806) (lf 13221568645) (lf 13221568645)) (node (lf 15503581351) (lf 8412724189696705167388) (lf 15503581351) (lf 15503581351)) (node (lf 110514274869385) (lf 738665111048454152) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056403) (lf 1062958372301406278) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 878307492130979886) (lf 10403111059) (lf 10403111059)) (node (lf 106114751733905) (lf 1135039059975962682) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967038103) (lf 8117450174931155845132) (lf 14967038103) (lf 14967038103)) (lf 139105067180221)) (node (node (lf 1286173) (lf 131956429316192) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 891811141905858572) (lf 12953526425) (lf 12953526425)) (node (lf 69825364418591) (lf 7305757417884556427296) (lf 69825364418591) (lf 69825364418591)) (lf 3326241)) (node (node (lf 10625756967207516209176) (lf 1116994971833925690) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575599) (lf 135802840023108) (lf 12953575599) (lf 12953575599)) (node (lf 1108012517094375590) (lf 8707755012281399296048) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3277149))) (node (node (node (lf 13356032135) (lf 878294296783290396) (lf 13356032135) (lf 13356032135)) (node (lf 97318121808009) (lf 864783491727196200) (lf 97318121808009) (lf 97318121808009)) (node (lf 15906480325) (lf 882780302345797640) (lf 15906480325) (lf 15906480325)) (node (lf 16712114405) (lf 120954869891164) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080579607) (lf 1135014320561684532) (lf 2080579607) (lf 2080579607)) (node (lf 11363716799950966136882) (lf 9298185943824139583560) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15101239449) (lf 990868891218182156) (lf 15101239449) (lf 15101239449)) (lf 140204578693311)) (node (node (lf 10537361549) (lf 1135043458626453624) (lf 10537361549) (lf 10537361549)) (node (lf 12819325083) (lf 1112510064575086618) (lf 12819325083) (lf 12819325083)) (node (lf 53332689952801) (lf 1062937480238071840) (lf 53332689952801) (lf 53332689952801)) (lf 3375413)) (node (node (lf 123705863905425) (lf 1144031962760986710) (lf 123705863905425) (lf 123705863905425)) (node (lf 96716463925156082222497824) (lf 108863664537670) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16712081609) (lf 882808888440160316) (lf 16712081609) (lf 16712081609)) (lf 3195245))) (node (node (node (lf 7379454317793767399556) (lf 131954482855966) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941055082509) (lf 1135039058768003112) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 5903651734897633214476) (lf 14430134419) (lf 14430134419)) (lf 2023655)) (node (node (lf 10330428900450345598984) (lf 1008913531800387648) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 93696104730989123072213014) (lf 9372081019704308629600) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853147) (lf 7231970438291049119770) (lf 14832853147) (lf 14832853147)) (lf 14167680481138641207360)) (node (node (lf 8117414157133615939724) (lf 1008893187614048286) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570810925) (lf 882803944261713956) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 7305757420083579682852) (lf 1876069) (lf 1876069)) (lf 3277117)) (node (node (lf 1351717) (lf 7379454319987958022172) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 12013535312) (lf 1630403) (lf 1630403)) (node (lf 68726792429613) (lf 891820483728162884) (lf 68726792429613) (lf 68726792429613)) (lf 3449251)))) (node (node (node (node (lf 1597603) (lf 107214464483380) (lf 1597603) (lf 1597603)) (node (lf 1026919682362613892) (lf 7822284264148849655836) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 963880284776317062) (lf 693629114774667272) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1007733) (lf 999907975236288582) (lf 1007733) (lf 1007733))) (node (node (lf 10805715085) (lf 107214866432044) (lf 10805715085) (lf 10805715085)) (node (lf 26941189365801) (lf 138554572242988) (lf 26941189365801) (lf 26941189365801)) (node (lf 2007253) (lf 8117306059743079727116) (lf 2007253) (lf 2007253)) (lf 16846119099)) (node (node (lf 1270031589472165906) (lf 131955624009812) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 8120639541) (lf 1062947927477813256) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218653) (lf 7231862355198526914592) (lf 139103322218653) (lf 139103322218653)) (lf 3522841)) (node (node (lf 1318945) (lf 139647641436204) (lf 1318945) (lf 1318945)) (node (lf 1135011022429913244) (lf 999897535378866224) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 134706081079461) (lf 8707863092075386617892) (lf 134706081079461) (lf 134706081079461)) (lf 3391829))) (node (node (node (lf 1351813) (lf 878297595049787416) (lf 1351813) (lf 1351813)) (node (lf 26940786663433) (lf 9298185919634883772444) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646789) (lf 7305703361494888349704) (lf 1646789) (lf 1646789)) (node (lf 2007157) (lf 120953661784144) (lf 2007157) (lf 2007157))) (node (node (lf 12147990681) (lf 1035935128356700206) (lf 12147990681) (lf 12147990681)) (node (lf 864788446912512144) (lf 9150593972437638709312) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 15101255893) (lf 8117459182130410602508) (lf 15101255893) (lf 15101255893)) (lf 139104664395965)) (node (node (lf 33537051025421) (lf 1035953271707844708) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622809) (lf 1112510063635562508) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862815) (lf 882793493264105504) (lf 140202833862815) (lf 140202833862815)) (lf 3309861)) (node (node (lf 88521357598865) (lf 1008916277358231624) (lf 88521357598865) (lf 88521357598865)) (node (lf 12819325087) (lf 1062957276212330564) (lf 12819325087) (lf 12819325087)) (node (lf 15504023721) (lf 1062946276331094064) (lf 15504023721) (lf 15504023721)) (lf 3375457))) (node (node (node (lf 9740205143286557491204) (lf 963877533110681628) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11342749833) (lf 1080966176425066536) (lf 11342749833) (lf 11342749833)) (node (lf 15906480269) (lf 891787500392595464) (lf 15906480269) (lf 15906480269)) (lf 16980549845)) (node (node (lf 10671546515) (lf 954870335869190202) (lf 10671546515) (lf 10671546515)) (node (lf 134702859493557) (lf 9298167936022699835476) (lf 134702859493557) (lf 134702859493557)) (node (lf 16711950537) (lf 76974404780044) (lf 16711950537) (lf 16711950537)) (lf 140204243140798)) (node (node (lf 121506572230797) (lf 131951597060120) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026805) (lf 1112492472791433248) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010313249) (lf 8707854082677108604960) (lf 70925010313249) (lf 70925010313249)) (lf 3522869)) (node (node (lf 8264866511433774596240) (lf 1135030261064368224) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115691323553) (lf 120952453726259) (lf 106115691323553) (lf 106115691323553)) (node (lf 1117024664420122824) (lf 8191246184813662093372) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3342701))) (node (node (node (lf 147337511141389) (lf 107213658357800) (lf 147337511141389) (lf 147337511141389)) (node (lf 59926672416781) (lf 900825483422728236) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327672045637) (lf 693631313797922828) (lf 64327672045637) (lf 64327672045637)) (lf 13872528070710259515448)) (node (node (lf 1253527) (lf 1116999922857476160) (lf 1253527) (lf 1253527)) (node (lf 1515671) (lf 1144050660901109880) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 8117450182627737239578) (lf 14698569883) (lf 14698569883)) (lf 3547567)) (node (node (lf 52229017165847) (lf 1144001176435408926) (lf 52229017165847) (lf 52229017165847)) (node (lf 95509714830349899919687724) (lf 98417297195044) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 59930162274341) (lf 8117450188125295378468) (lf 59930162274341) (lf 59930162274341)) (lf 3408193)) (node (node (lf 55528894341157) (lf 9297915703657241051164) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 135804450881628) (lf 55531042054213) (lf 55531042054213)) (node (lf 1639378441399468076) (lf 891820485741428804) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p30644 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c74885128def119c4f586f71c712aee278854693d7378c13e8e348def30747ba85fd0fb61f843db87d710021d3414e86f7157231341e782ab0512026404f83ef13d52ae6024809d012927ae3a683cf05560a2404c809d184e15844f58c5b14a7052428949eb984e15842328c5d0aca2a0237bcc1d1eea17f43eb88010e9a119437b809f012a026400682891ede0aac1f983cf1bbe37742b4855b13bd1bde60e8f750bfa1f5c40087950e9a1bdc69b856107aa11bc1568427085e09046e98d7707ea116401e8f428def0a741f78f750bfa1f5c4008795183a203c3a68465079e0ab415582430512026c00680191bf60fcc5298f0f08de1bdc560805b13d6135c2658ab915763dde06d87a69e1f15842ad8d4a9bf71e54232846708ba3ddc2378427085e2a042b28f0f1bf53dde2b08d4e9e87166c2064c1d9eea17f43ee87bd0e261f5c400874d1efe3ddc7bc8c0f189a01fc7a1813f026e316c60e86c981661b227bcc049014602527bbcf7900923ddc04d4f7f9eea119c7bd8cc49efb12640654f7b804a3d1a7bcc29d015602647bbc28905560f3c1ea8d369eeb119c71a4f73828a01fa7b8c0b309fa04ba7b6ce2f1eda377a7b7c45d013e05ac0424f6d84fa17f27b5c02500f93da6217824108de0ab43a987989ecf19e433a854a9ecb19e433a85429ec7112c14c81f304d93d860cd83c501353d7e21d8ea49ebb07bc0104f5980f61c2c38687ff10021c84381811f1e6f001c0304e199c323cdc7ac8053088e3d6a70ccf3708aa386479cc46508ce394279bcf5908ca119c70b8053088e3d2a70ccf5908ca119c282855b0aba3cdc79c8e189e6f014c79b84471ace3d6e2198ea49e6f153472d84491e6d3d6623184671eb2156c71c4407887e1a1c27784070bbd3d6623184671bfe118c23384551c553d5e01280609eab032c1c880ce9ea712640b985269ea307bc1394f4f806e01ca7a6c04d086e10827a5c4391d493d260f782189e231f543ee87ff0f7a1c843898f109e8f3cec03e4f45893a032a7a1c6af050e052c7a0c5fd1ce601fa79fc4471e7b0b4416780209e7739cc2fe4f3988c61534224855b0aba380479b8d469c3338642ad8e0c8ea71ef43a94f37896a06442a24f0b805a3c2a79ac45f01153cce132810d00e53cc602084551e1d3a2622d8e889e5f062c0c783149e5b15742374f2b8f7a1f72794c45901153c9e021840e9d8f19d41e08ec68dbb19d436e4f25806e11042074f238f0e1e52790c3bb07d53c7e3f787049e3b20043eb477f8efe0b5a78dc5d909d90d26164811d06913c661648348901720344054f1786160fc278ac1d307dd3c4e0e783ee9e0f3c1c03e4f1180f6000c08f478790021e1a787c49508153c3673a870a9e1701ec784c4011e0f1c543be878e9cbb19bc72e4f05821e01ba3b5c80d0ed51c6638c82d68eb3152c2b646fb8df61d6416b4f038b0e18f2780c0db08e212b277fcedb05ad3bf633a853b0dba0c2c25e47e78fce0b5a77dc11500dd1cae16483ad023a19ac19580d70e553be625a85449def122431e4ef587720fc276ec66b063e3b72778c10b01913b8632e8ee09d3b0cd41dd82b907d51e9e33586451cda1a043afcef10f4d1cae0c182f71d3a1caa37fc6ff0ebd0b5e16382d69de719d434886d88f3f201c3cf4ee99dd203d23b0c2f70d021d84778c80d0fe13b96194866b1dc91d163f287449ddf1e043fac7f70fe93bb61b88ede9dd719743634ee98dfa1fea773c6910d893b9612486811dc71d143f287f89dc318143624edf865219ac163864703f23b7634082d51db73b243f94ed98932034276bc1b11dab1c34769c8010e613b4631a86c29d9f19843634ecd87760fc238dc7f70e351f9e38c80f28e031c043f386249d973acc38b47199d921c623bfc77f1d93201c3ac4ec78d361b72762c7010ec20bda3a1c7f70e851f3e40687ce9cf30bdc73c87169d8718e418a4ec18cea0f1436f4ebf888a04540394ebd88522c5238ec2150b491bf637e871c986730dc2148c329d770b3433a869b0c790bae16582ea9d73043c03943ab87563ade346834785920d1a627c417189d3ad60fd82449d6720343d34eb18d221b6a757c5ef0d953ab62b5810b02ce079a365c1ef04d91b2627b812e87e71b2c31486c887df0fcc17d83ee95fb2b1457e86e515fd3aae059812e9d53058c753c03901093a9625a841e9d47117c01d80869d431f643c4c7ef0f113a7e18483ea895f19c4257474988ba00e40b8808485170a2c17b87491d3b1fdc3b2442187ee10823a5c7e50e953a6e015827700fa3a661548e978e1a20043a6433b812a025c038806f01ca0f0c19d8e689d2b01f437cc70f0df21e242014e938e223a463f087b69d1f15fc2014e8d8afe00bc2014e8b8cba18f2744c5ef08a53a1e0fa863c9d0b1e3439fc7bd0e7d3a0e27e84529ce300ac738807c9d0300bc120842b008e018273fc293012d39f619b83f09cf7201c3f447918ffe1e4273cc80d0ec139de1e386911cd5040608083149ceb1ffc3904e738fba1ef43894e71840a1c3c39dc7ef0e751f0e3e287c29cdf0e8c1648361068d39b623884aa9cd719d429f86dc9cd319dc117831484230f0434d835a8417082c10880209ccf19d4732c2370b6d398e18c82c703fe0dc416a4e6184c2094418a4e5f86320d7c1ec4e5d8ade16aa33ec66b0cf9) (ReplayFast.packedGroup 6 0x5147ce4769991e04fc674473585ee1e0c3b4472390021c8a0dac1b7000206d439a4fbf8036033a769c33507d134e6246849f0c7933e62f88cf89a270c540288299013533ee0db87b39da61eca671c5e90bce15c42db4cb18caa1b12644c4fd032e344a63ccce3191231e409e8cb099c7338c09c814719f5338e69c814119c53ef6381870d90021c327ddc3f908a537666ea86a91bb13ee627884a30a453ede1398211859a08423f0c8f712061b9c47f47b78f6e1f843c54d13825e334e00a80949907344c66981431905344e09f814b1a253ed60c386c89f671abc2fe4f59804a3d627d8ce97055533ae14d831499030124019806c86b70b341df835a98ef31dc0a2813b0292320263bcceb0296050c63b4ceb992204fc675489b90fe2284150889a9f5f1d341564fad8d5a3eae2af85129f530b341ad4fa58abe2b027ccc2d3019d1dde1e682aa80c7018c23584630eee37a27c3c1631f0d1f5e0f782708eef3e64031846b08d2118c3eb806308c63e647d2809f1aee11ac3bb8095001a00546078e3f0286343a3bbcf9900c611ac23484630eee1f5e0c88e448eef3e647d2806308d6118c04f809501320a2402780511aee39245f88bf51c7e09f435785fd0fae1f6c40087e10e9a1edc289854d05360c543bb811703c93e967cc8fa500c51d563be87549f4f0b8410a4fa588c611ac724827d199e11a472281911ef231a47bd86ab1c9911ce239863c9f33018c23584631f3237a26fdc5651bf51fa63f486249f4700e40ab80b301a10a9e11e82a69f43005c10c4f9f879e356a396c7c50e593e7609d8c7e9f333e640314f9b8072022a7ccc46b08c63e6472447739cea1dca7ccc29d07de09f47cb83cd053a18745424f9788d6118c6ac4f8b87ea110c7984f719f1618f23f7c5770bf506d63f0870680cb065c7b84063836a376c2338de28003019400080628e0b0ab438287ef0e9d3c2678480809f2b0d0c1be4f938e223e467a181b68f571fdc3d54f8b87f617c42294f818be617c431e41b5836a3e2c7c04f8f8092027404b4f8d809200c404e80708e6f1df439b4f8b836a119c7c586ab1c693e2e2338e389f130f340d94f878216077a7c2c3f5006e1104206496387de258a7c1c2e106293e067108f7f8d5638927bec2ab03660a240bc809a8fff3d043ff4f7388da387a7a0c46708ca38c2788c171195d377607580ca9a9b13f40984cf983ea09ca657c03b011532362298c7d87f618f260ec1ef04d5303e0a88c0f01091dd640087748fbb1544289472185a608221bfc33507d506d6646837f0e4206d43ee809f183a061c68181430e92387260ec137013e35dc04a8e1d002a00340a180851a06303e224812e8fbb06d41bf87dd03221ffe70f846d1c451f760da872106fe35dc6ee809f1c4231f470e85fd07921f6c3f087b70a2615340b181e28e4306d46ed837f036a30743ee8cbd0e4204fc7bc81871a051dde1e482aa8e43388465e8f7b18b10dfe0da8ddb181e06d46ee87211a920f340a481371c423c4470e85fd007202cc27b87db02661f841a1877706fe0b4c76c4721836a303c3ff8caf19f205e43904ce7801e04ca390c3cd1bba387c71085fd0fae1c844008d030e6206cc2a685531c3a11740af84f71bf531f66ee8ce6981f06d46ed81b5183a1f7409b8d49079a31f40a28149198632fc2fe80b309ee1f5c3ed813310021f841a1874d0eee0dfc15682d31db200cc01f8c0f0482326a3ffc1b51bb61ffc0da8d4d032e3c466a4813b1a0535363ff8137036a32bc09d81491a061b2470e47ff8ffe32360da8dda8fff32340da8cf902f2065c6578d03036a37746a68721879a1f543eb87db0ffe20043f087210e621d343bb87b7023e06bc15582ad070602b40758289047a0b4c78882411e82025c00680490e92033c62d8f6d88fa14527a0c09d18b13c466c38e2f8076389e0f7821499f306d46ee8caf079a33e26eec27d1c4133e60da8ce79a9a1f5c3ed88010fc21d343bb82ab07020a241a1809b002e09aa657c1b51a9132367138137191a34dc6578139028e33e46ee81970d913236717819718fa339c09f8c8c9c5f04dc7178c8d1ee231f2717c137028a052c09f8d4b0d92339a713c7dd1bc232bc6efc27f1e811f760da8cbd183a06d403f87130f7a1f746a6c5fd1c4133063f08776983b09f413d8cc28e2b1df438a4a53885e00a420046f7827e01fa0dac6f708ca119c0da81911c6127ae00b8096836b1bdc0bc846713d611945298ddf1bc234dc0cb85fd19f21f5c4008731036a31346608caf0062027460e8137027a021422e8ddc998304e478841b58bfa1f5c40087950e9a1cc46f2856107aa06d260ecde50ac20f540d94a5388ce27ac2328c1d1a9a3db41e687d70fba20043de874d0e260aac1448a5318ba012404b809d1ee63302529cc1d08ca35347b687db0fc21edc5298e27079a119c4f587d710021d3415687770e6238bc37b81791ef609046608d8908ba00ec7be813701153df60d7838301d60b4c0b8849901a5307637b817908ce27ac0cb8c1c836b06d4156805b08dd3d0e3f0873498fb051409d8c7c9e1f20043d94dfb8932149260ec4671c6a353c60e8d070bfa0f3409d8f110faa1f5c66287ff10021c84398811f035e02b4075817100723df26bbc09f1ede003404a4a538aba294a60ec4671c6a38ac2fe855d0292)) (q (ReplayFast.packedGroup 6 0x3ea286ac45f010d434e7ce806c9d0b3a1410240bd804202f410e50d183320252867c0a10526021c04b844b219b005c13650b389f642ca865c03908b24002864c02f0afe1012863c4b9083d3776014840100be11f46ee50c58ed60d1a6fdc4f102e237ea800c43f200142be24e90aea1872ae41e18f8ea183066c55c50bf88760cea85ed0bd08010cee02684210676107a7afc04d07ee3d7a85ec7b7212542ee18f867ea173027402480311f8142de29485250cbe1a4c31e50b580a63d2e1fb8f4a87831a6c1e086da8b3b0efc09940a98152021a2c5c58b0b3a18f2859c5f308a542c624a90af8866102a856c59b043542ae01e8459092a10fc20550a98afe17ea853c5650a45429622d860ea147111403980cf214308f484fc2d30401029602480a49f3b094c7ce5073823241ca646c6b51cda323284ec4f11d113f7e04a8fdf012d426e1ff88f8a13318742f44eb9806a012412f8eb8a12f12447364ceb853233aa84ac19903360c527efc3c31fbd424e2a98510814b029473f509182b602cc09944bb897611ea390c0eb00b61c82847c3150d0e17a2846c20d0041422e0d880ad1bb942262bf82850bf5421e0be811ea10b013c841c05106293f160ca8fc48ecf12143d187668f431f2c3d044ab88e212ac242879f0f51420622b9010a0ff115c800507d802e086a83dcec50e82092283cc11101fe0c5283bc59308113cce0878f32a0eb00cc75c507381fa0c52838c057062941b60598033093241b2837c03320db043c065506b8c36183a834c4b108f5419e248847a894b116c35d84a50a55419637c807aa0c715442875061813e3aa282fc45f1f35417622f8caea0b709dc03e505983ea15d282bc4a708fa13aa82ac0c90cce032a829c69706b54146762871701ed07760ee904f876e0faa7bcc1911ef140be24c80cc9cdb17b42f5863c9bd31a8c2874de789ee3a226edce6d205e376c1fb80531bce37a2826c47d07fe1c8639080cc81a7034c100504b8bda17ac08950499f8618f42f68452a08f0fd422b8452a08b195436350438a020d640994f4580823d12813c457204d39b621c8e6c81a70b4c066c0d3001e0332820c4f509ee3ea27abc27704823dac7de8f56a07f07bc7ea503d8bde09b281dc18701351f4627f863c8b071f443de8582a073116c30590378d763eee35a8fc31f7618f281ac1871fed3bde22d85910b0e3f0c29485250d6a3bda818d03100f540ce13b8e811f7a3daa818c70f1e3e017a80dc1ef04be406a817c46b1bd1171e1448e9a89cf13a42e384e68b43010c2d08410a05b090474d502b812e06e404d4f038b223c0a6f3cea508da379a814c2890551409e2c9849d0811409604a804f0629408e30d8610893702b4091448b85263aba089c48b093618f2080c113020140863c7901f8e2a01ea80ec4271df5406e01a90198b2a086280bc61b0b2a183a806c5ef201940561448eaea0270ef47d45011806e12747ff500f8cbe1b1a806c4570c36164c307500b80720342804c09f0e91401e34f835a81c7037c0718020a00b1aa42ff500385a63e8a2c4c40d0816122c33185890c79400624e840a9fff11042054ffd809a00827fdc6a90bf93fe601d80829fef053c7554ff58ad215127f9c0530512026a7eccfeb1fb13fc60f680209fdf053c79945a3802209b22c7c58f0b4618f27f6c43f08113f9600582049fb700fc7f24fb5804a01ea7d6c45500823f6a084c27f1ed503ee07d810906293d06029809a9e6702cc0654f0184be01ca76ec43908413a5602980949cdb37a42358dda9cbf13c477c480d80a60a4c04d433b80920cea403c02d1d29201613f8f7a8e57068439548018c8e3b723ffc1491f591fde0198f328fdb19c478045ad8cde16b22d7c66f0b5d16a633785a88b5719bc2d5434b85920d2a255c67109551fae3388e6c8d0719ac341467f8cd619fa340c66b0d0112b633884ac8dab19b436a42d5858e0b5216cc2c705b11f961d18e5e8f8b053c7da47838ffe1df62318f408e8f1e0c3a3471f8f061c7a3b2c7f70ec91dee3be877a8e4b1df4392473990021ce23d6c7c50f591e8e3e287a28e4f1f1439347cb8fca1f2a3c9c7e50f251fa640387e88f93201c40247bd900e1f223b6c8070ed91ca640687288ef31ef43bc46258fda18923b3c7eb0c490bde3b382f68ecb1d9417b47638ec60bda792c3f51e493ac633a8eb09e4f0fd4793442587ee109220ec3f708391b6633a86d88db719d436d447b87f211ea205c3f508151b7e33a86de9ccb19dc73245b78cee16da731c6511cc5108e1fb8422883f0fdc20f457587f615d2204c3f5081110461fa8410881f0fd4207440d87ea103225ec67909793fae0538293030e02627f4c0a71fcf014c73f4fe5862a042417080c89fc71e1c3814fe18b6218f27e1c4f51f853cc61fb84331e613f7e14a83148fc71ef43f14fdd8b12165c31e4fdb87ea12542084fd9852607bc13586cb0be60d6c04c4fd787ea10fc7984fd5807e08627e9c02d050a15fc74a4fd18d2e09c2750c4031d4217ea384c77d0e1101de1fa8f3080eb01d400680769f9f19743624fcd87ea115424a804308153f2e35785129f93011c7ab4e7b85ee189473d8762843f097418a4217843e004410b4fc7866e03227e2c19306293f0e279863c8fff1ffc234846b1c893f06222806e9f3b099418a47698ed2) (ReplayFast.packedGroup 6 0x1b260ad86c8a487010c8035163808e458a854c2792151429e27890a6a48313dc0b0852aa47f0d34148826aa47b17bc1a6826ea47741cc0394efb8092028c77d5239831e3e72861c031218537ee22e8dfaa46f007c13652359f7a0002881c259207d429605d80209f0717bc852405780ae3e0a6f5c45318fb0fe463e4de59bca37aa6f9c45d2205379623284631be642d46f2523382ae0192918c05d00120812917c5f306b548b62338dda9eb7014c7ad522b88c6376a914c593093a3fb622b8feca163115c21990768b43115c2d0500788aa42c2095c12b200d3a167428402a44f02cc09a52258aee3eb2911c277010148860e091869fe302cc096405787ee015c7f8521f896e151290ec6df1d8e0eec1ce46b18d1a1ac290dc65105ad31e663b8c78a4330ddc0ff82d4a42f03640794eb78ed63ada90ac05b0491484e1118244a423193416b520f8c8e0b52906c32d2417198417552098d1a3c62903c68b0da948163e487f2a2934524786807e8d1f1a3c36a520387720fb2900c3330cb60baa8ffccc10e2147f63608610a3f720ac0104f2186723c82607c18719a6303a8a0c3c3228147e622891309d2f0ab474b807e8deb0f3c35686f4a3ef051c03f51f582de032a16dc03505b6096c10a51d982ea32ba82dc27b029601fa036c06f0bb601b270ac02b20b5381e70391d91c0e014c2328f4b1c2947ce35f863ca3e300fc01051ef85ca085a8f6c31519d60d3413551eb848209dc156513182b244c28c2d1850b0147a63f98680a3cf014c01051e585b6097410a51b984ea46e27cdc17508ba3e6a24dc343093547561e791d4861f0c3c1335199896a46628f1c0a1223947862258270a3bf0d0c3eb51dd889e0082752c3f71d493e860068fa0a3b709ac00d8132a3b3118c6fe51d79e5e024a8eac6ad0701474e0b48082a3a305247c451cf85ca08528e6c15900c9093612681ed0429472e2cf858d0c7906f60e881bd1d29472604d81c7012d386670c846ea38f119c2328e16a20f112488351c5806e103a8e1c31f05b147063578f3aa37f0b241d68734a37b08942d6c56f0b5946ee1a8826ea19f0fe427f84528b47028414985a3010e003404b45a38526112c2d190cea3730f3415651b7827a047a7ffc03108b23ffa7e5c1490aa63f2a8dac1450101430e7c790c3228146ce0168400a36307bc1a88270a35f116c22886010a5546b613f807ca35709fc7a351a98b2a18328d3c147203f144c80f87baa34b02e423d452d8a5a02028d1c09f03223a527adc3f71eb54686786807a8c430f8416044878a5a01fa241c4870c42120a178c31d01e503e6283864b090d03c607c82f101e141c602a9070a33f1164205519d832e04d28cdc7fd0d014666278854286ff0adc1bf4a21827e28828cbc0470856017a8cac01b0022033a8c9c03f1f7f3efc10e5191848a3b8c340518f83de08728c6c2bd07dd12162388484a317442416c4d6388ca358a73dc56f1cf5462609c9132a1db43b40004c6f80a6107a255c0db0955288e2328c6e943f0adc2f44a1d943a287c1ff8a22a30f0cdc1f651858d021ef43f95183886610228c0c00d20f945fe01f80cf22fb006c10d517b88c6392a8bcc009040145de1408080a2eb1154204496592ca259c1ff896aa2e726fc4e583ff13b145c60b980cc8cff191433f516f8a32197c361516d8a7e45ae1e386dea2d311740ba808a8ecb19ac19580d70ec9459e2c7804308213b6616582d11db145960b384a3008203428b1c42f0052017a8b0c02d00f9402e16582d12015431634683ad218a1fc28afc5871f85457633c867309d14196016906481c30384010515b859e07d47e1515990161efa85dc6472175455e3b58802a2ab00b47838400a2a71144224808b22a30044138514f807e032220dc4bd083613ba8a6c46f0bf6109c2bb840ea29709fc2fe4ea580a63a928a4c141023d14b674985108a4f149c224852ca28f04e413f807ea28b112c1395143805a43f28a0c06f00e208ac83940a9806202a289fc17501113cee79d8080867700dc21b833aa27b17bc138513b8ef61eea392c7250f753a9e22f8ea6a273112c224913786a204cc89ac01b04e144ce016807aa26302cc1a881328153117c054512f844a091a896c5cb04311856321867c8c1b18342258614a257016c772423180423cf41188314834f035c0d380f68d271a4c34a8452a253010483fc43320fd449e1fa845508a544962178806a2471a4436151218c8e1a0288fc1d307220fb288ec053012d446e325832306e60b5a88cc3c51d61445e33086971f520bec1de8eaf05d50f6632286e907b1445606b80f2a227049c1ad51118c0e14741f9510f8d221b72886c02b050a01f2885c47b1cd944263a2875a8b3b167475541e5814e06440f2510788a2183a882c15509ee1492777c4510a490f6633f8eef07b1440e01c8171011544060ab8eaaa1ff009487ec14700f543ee0a08510a1f319cc2f050f78b363eb287ac5931f5943ce0c88094a1e317b42f584a1091e18f2877cf2b0bf543b6384879aa1d70094739c5fb1ce601f2874c1910a8d3a3e0178e8f0f1a3cac85450e78b6a0c52872c01500e5404622c9010a1c73aac2258ff901221b2a870c1110195437e390805ca1bb100c3c6878f0e7e1c2410290db8012018286cc5030d2a184c2dc86109f83043c7e050d78d2e))) (q (q (ReplayFast.packedGroup 6 0x3e962368dbc8e43014c1fb8e751e961c847c6d0a908da364a390cd5918d239146cb8029048215fc13c82050012002c0f4805d007200840598d0f02fa421c8db81371c7e12643904f05884e014c20f8f4b1da312e49514eb98aa6143a622d0a9186d30e6619863b25764b12619d0430c76057c3c68f2b199a32a475c90a9193918ee619863b144710bc945463b986618ec217815f0f1a3cac2138053083e4abc61c8f4b144530e60298c391e9611946224c3980a63d2c25c92a32152119461c4c33a08630cc214815f0f1a3cac6618ca71d7242a464d4c338c764ab25a0c4272491057e0af863b16762d0458c842b178e0fdc02980391e792d062138049163b02740188f048c77109c21784290c762c540298f4b08ca2c7231dc63b0c5e0ff402487df166e2f4c04e80311f1a3cf412f8b7b0b4a15fc41647df80920fdc79e80311ebe11945a0415f82be454c86192c5259a4b1c3c187df085635246fd8e1d00c64b1c2158c331b0e09042bf82791c4a0f545369004986700ec619847d250605bc1728caf019a034422480150036473c10f8f610336152c2658546986700a4202857724c91f7e9668783258e0ff462c8c290fbe30cc2bf82792466307c6fd8c63027a3b446ed83cd0d5e4b446318c2918d60fcc1f78fa4a5a315342898c6b0f724b3e79590049da3318c1fe8c3304f215fc0b78a09259e283c32e8ed10b494b3e3548c6a8fbf018c941816f195e07bc7b191cf04ba47b23bdc3830bfa1dec3ef52cd9c4210ac63352cb88d23192918c7b922033cac2ff4f118e7e3c7c918445d88ba3c42046c157016600ec1728caf010603242248111220202340f652c9827a1442963cc41085636ca0f6c0b30076111c2248021220207b47e252c5982210ac65e50c3a086109c0af915321864b0e2358ccea5830f542ac81b2a57f00cc08780b302b2032a861d0c31979454e0af842f22a64a2a95cc56508ba13c40ba8524843f093c10f40b7816e04d295ac3d518c1454e214815f084e430c86fc46719893ae62138eb8a08702747f2c0491f81339e7ce907482bf014c95a92b925763d2c0af8e490fab11b4721415f82be1d566de846d1b81057e21380530842107c0af8c651aaa00a425c92a31b2609042bf827921521f643ef8f1f0e761d5410282ad00120f3402e8ddb03521f520afc42700a610842da85b1083e12e425992a308da057a536d2bf055905761a8815d2272454c673808a82bf365c0af90c88fab05bc4f985bf1411057e23e8d9704f215fc6348241005235640af8d0f02fa29b471f90a90faa1f6473a873b1fca46da536c2790afe090401490a90fb23c7c39d8205001205c486f415f88fa365c13c857f18d209040af8e3f0aa600e405981571f46410c065863d09960cc4332826714d9057e22e815f09ee393429583d50d460ab42fe92bf9e3a1d323b6c76d0ec54af6059815701954aee0298ccf1e964ada95cd2b500a63d2c21390c3199e4ade2368ccaa44f13f491352b5a55a4ad2624c46718914a8e01d81ef254633ac12e8fa6a56b10bc9594c7388ce31ca959c0531e96119c95852a380a60fdc01d81ef25460082958c46518e14abe2338c16a55b109c95452ab88ce3372954c0531e96119c86192a788ca336a952c7f719d549260299248a5473d0413592a1877e04a40ce50c380920274861529f8292154c7e587b31f114a760a281b2a12313dc848529b87a206ca94cc049006a3cf2846c21321194a5e0a2814b1aa54a569138176a5273a4c04050d1809e4342948c1410a254a3e22484510c213f7e0288fdea51b19dc33c8053084946be22d860d235e184a945c46718bf118c62f4c81820e3202944c6c10c194a1e2f7860e9a9f119c2318d4e984f10bc2148c26a50b14fc2a084e8a507013c0cc84b7016203fc0744d678a9e156c6b352818cee1092824c45b209149fe0a39092a4fb186c8d4527b88ce118c715527982fa048293bc5ef052609ba93ac2cb059a0e7a939c2d1059a04ca670cd25028233822abc5570ac2394a938c47d090d47fe04091ff06f949be0f79012a4db13dc898501384e2404c1364f239e4611ba89ac153030e17bc89a412d803604b2925c45b249549ae2f78612a4d31124933c4510c25499601f82e5231d498e01f821c9d0f056489c8e86a4c312cc31e525f8322026292ec013003e085292dc66505d540967979024a4b3122429543a18736049c1d050f98cee43e292bc32d24053a1e05981590bde3a1a92ac57724a71a8c3064e85805e3a128e0c28723810f6619283d88b1310fc2c4521d9de648728a4c1412291445618e9114a433192490c52518c861a028dac02523691bde14386f69fb3029c7ec511f865a447a400c2c7100148861dc9220a41f0c7c907424d806a0932607c09f181d1a3e1d7868ea387191c8e1513f88ba44fa800c0412001445e1c69116a2430c7c890506989f241a2857c041215d476622e91d8a41b0e4c906519f8bde1f5a82cc03d233d17c62f89058a3fb116c8fe506d82b641b2867d0cf0c7949160269244a49f0f54155524d8d824902925c5ef0d82184a835c57720d544d61a891350259492612f90749f8300cc7e04f3380663cca923c4f10ace1492743d13106a21844307904309fe09c432e8e86a48b10ec83a51cf807e473a2d0c49d0b41471601b91c5098a01ca794c03d1e51) (ReplayFast.packedGroup 6 0x38ec0468d0b027a436a0f6c13d00be06c40038c9b0e6106d60148e4303da365412080391be638f42a985ab1bb60f340a490bd08fa1c8468680b302ae032c07581b48e43154c0be87210e621ccc3918f1f1e6e46da2d5cdf31c7a16ac0ae8d0c8b5705bc2a98039005205f409e90bd08fa16ac38187070e463d0c84591b68b5709045f68beb000203ac88941ed97da2fac014803b08ba38f42a98dfb1bb60f340a490bd08fa16ac68680b302ae3e8c06582e101d606dc39887330f0e3c7c6ee804503da022a2d5c0290e421cc439987230f0e3c7c8438403000e16aa6fdcbed17d600a40468f8f175e34343c2800702fa4b1a3c6c78d1c9e37bc6fd8e851a4537ee3c68def216a35240238063175f00a47c78fe300c2017c11e80eb1f491e366f78e4f1d0a3b443c6923319e11e367688e4f1bde37ec9198d09216a00ec0148d03008e2ebc3c6878f0ef21c2402f806101d608f47d28ddb04fa0f34357814907060b4c7134baf9a0600ec0148f8f0806376c2bb827d079a1abc0a48baf0e061dd41c182d3231d2ebe0238029175d3b466f78e4f1da23a1485a90699b0e11ac6cb4ed19bde3b4483487850f1e1c2485a8e75027a00a403190db82de439c657823d089601843eb80070686048a834d0b500523e3c0314ed19bf63b427d2c16f1e3b0b948e7801b229d3b4685a8e1d08d638fa5d7cbaf00c13a160148e8d0afe09e4120878f1d0a1c2486d4e4f9c9242d42358e209c530b940b7803b019a0344075801b000208f48e74def98d211b42358c65216a31626f0c0bd199e11b42358ccb216a32f23a8cf430ea1367e1dd86de8ef70b4c1728ddb04fa0f3435781490ef51e5e2468796962f126458b4d31a4ca018a695d0e71bb5345e89d838280af00fc02b40bd8232057c5c480bd14a7119c2328dcd08c627de85a8db88fbf118c69840bd94a627dc3ef80bd1757119c6954b7d9e963592529c0bd1a9e014c01d83f71e7a4a347a584391da2107a4fbc0bd08ce35a23cbc0b520d116ae0308577175d02f605e928d0f2e1f7c2d5846316f916ae7d280bd251a1e5c22e85ab08c63cb45e645aba51a00a43ca8f1d0f0e294c201847d0aee27dc7d985ab08c62eaa4fbc46317991e5e2318bd4817b3e9405e8df30f2e4aa47d280bd1be61e5c23387df08c636323cbc46708ca39643cb90b51e5a118c71447978f2a1e643cb87531e3e37846cf8241000203ac3c3824114a646e485a847d08ca393c6f7815d007205bc21c808b1a2e03347b1813d05ba099c4fb5113807205bc04580cd01963d8c16e801b21a302c48f64d9fa16a11946cf4de18f2a1e1c529847d0f2e3c7c3cc87532226434474080eb007209048dc92cd1bc202c48fa52cd80722f4c12091b91bc205bc04580cd0196112c16e801b257733ac13652a98fbe42d4233916388ca3682889c4631b1543468b180010482362a05ecfa52182117405e846308ce11947968e2b216a394205ec46701792e5e6578ceb08961b2a05ec0290f2a1e1c2018577007643441fb80531e7a07bc5cb821d004202f419780b1011633ac225826ca1a300a43ca8787080615dc529847d0b56118c78e8e2b1f66378a0f8c1f10ae9430623384651cb2118c85a8e34963b2c748e84c2f88ce30ba61dc46718753e96232846718e242d49454f8f880615dc200847d0b552ebe11e8b9780763d222d5c03b02de0b94068801b0439160e2b785830b552e262338ab91673014c2328f4b19b52ae623190de81bf109406f80b3096a067221ec23d043104660af8119087a2cf45f68b9b15721f7c5c0443d82324a340af843d1672118c5cb4ab9806202743188ab896732ce43188baf08ce1f7c5c44baf8062027455ccff9010e112c55c87d702de444a59cc031013a4aa45b7830d06022ebc1f483cd0c3a26f221ec119251a118c59c4119887a04646548dc11f4a00c45cc804921823e3c14c90d123c9046608c843d22a6327495d815f0fbd4b1e73a91b69e0300d42228f00a57710f48218ccca17344043c64119a1723e3c024809d00620464082829b05324aec18a50d1813a43048688f9ca58b0b4416580cea5773cfc043443da08610f2957c13d03614ab623384631c694aa60b7808299371c8c8db443d887a326c2318cc281fb00cc07e80b101954a8e7ce8ff2a543043416e9170993710f464d8463194d326e2318c9aa4930564099523b80923fca64dc43d02be454c3ef8c9a8eef09f43bb51e5888a48ea8a9c0492185439e0f791cea187097c7f9c44520e93e9e01080b119d503a607e80b101d130e606f92a08e4305f439047df805e15fc13c8ea0887b10f43ef92a8986710f43fb90e70841096e01a825b1f4d2c7615581791fe52c5e17291708e4304ec7c4405782b61b2405980d10326065402b424f887649220afc15f049e4a3431dc63b163610ac5e4463b885e10a458b424f82be109c024824f163a2cf2127c6790cee109c024842308522ce404e8fc082bf057c3c68f2b0c7630cc61c824f17d62e6458c842b178e0fdc0298f3d215200ec5bf424f987230cc31d815f0f1a3cac39092c7259a093c622cc45085642a46c3424f80761e0c0f7806323ca4a0c8e7824f23d93ece13e8fb299a7065c66981349e0b1aac2fe4721987230cc31d815f0f1e1c243c2878d0e7e3cac0298f050e4239247a587d48e43014c3908dc11e96)) (q (ReplayFast.packedGroup 6 0x2ac06f91ad0e261d4c13f911d051235649278e4c81bf447474a83c300a60fdc0168c671aae362413d82771bb6365493290e7041616fc06f4d89a23a0a2403e87130ea60aa4155823d04820f346958d949a6315ac24c8526988b001c0168d89235a1c4c79580af00c634c46228fd320d134c60578007005a36248d687131e56018c13f8de11a6217ec8a5857724ca3dfc6ed4d3184fe10ac40385771a61378601691ad0e263cac13f85fb229615dc9328ddb0d5631aa686c10b0ad6059c29381e1241a0332276c10b093213b221dc42b1f9102be05e80631bc23d7c0578de100c6001c21d810f1a1938a67e28f409a1b3d7c01691ad0e263cac0248f011b1642a43bd443b9bc2043c0318beb0876012420f84b9251a34349528f409a1b001c03180491e02365470a87111d221c2c73a87130e7e09dc7af8e43087610842da802d247608f41328d0c9c4f04e48d080749bf70f540db4def86561a026f0c00700c63624087802d235a1c4c79580491e0242a48344ddd88d6361a6c5d0a91b2536260318e2108d63922686cbed17d63f146868075015a002c019810f04020b4c067847d093249fc71e4b85a13e033a03ac139210d018e031842f085201d45c292b3187d2e1603a8b85184f11947af8bd588ce37325c2c0750b552d062bf82851ce5288e87787128af319742d24075800e018c214842f084e2d0403a92b3000e018c21384291682288c03ac02d009215e4051811500ea08f45ea928d083e3a5488e84b9031e0a2474d8b8504fe3a648d64b85970a3e725eac23d014601240168bd504fe46b4389875305520a2404b4bd5847a028c0248d8b17a62f5474d825304ca0a248eb4b4180c610bc5a092b3184d303e2328c0e984f2d04003802d218246b43898f2b00c610a42178c27211230d2613cb4100c6001c8608079015610bc214802d235a309c38987531e5609fc2fd8577256a0aac1568289047a3e8404b4b41800e43046c48b411ebe00b48d687131e56119423390a91b412d066c48b4100c536268a98ddd000e00b486091ad0e263cac031842908ca42246c44ddd800e00b486091ad0e263cac854852f00c610a48a98467049d372e1ea8d73855a294e11e8ff280c7018c529424f9b1a42d46d04063800e430401691ad0e1a1e54237827f22aa46ac28386a30a9a1194231846708fa093c03190b51ca233ee0b3852680c7018c7158be382da149a127c007218200b48d6870d0f2a11bc13f91552356141c351854d08c6119c127807901562f8c21c898e981f42d46384be380c61df45f18e2a8f1b061c3c64731865a0c52127c0bd000e303c67d8f5f0e623f4c12784671ae533ee6078f5f000e00b467d91ad0e1a1e542338da988de11946b285611cb533ee6078f5f1935093e1278c0e9937119c2328e58981f01240038c0f19363f4c23190c31ad9326e2318db6981f001c01692ad04fe46b48aa870d0f2a11bc8d580630a9a1a8c283877d24f62f8e2788f5297bf15842374baf88da31922bcc0351df5001e2bc8039000d2e5e6c9877b88da365a003c0070ef615e23c2c191013515e62bc8ccf0f0a2e2685a92b68f6b087c34390988f1b46c41a8878b82a6114409847858af24b0c65e47098d0e1c22383c49f05d2033a2bcc007171215e401c842f084e3bec383477b813e058c0414579800e15e45c445ab88ce118c6dc4579807211947b785790ef6027c8e985ab08ce37346d485690d5e18746e883f30ab62bba2d5cf6f0b5637122bcc0390ef611942bc474b813e1e2a2bcc09f23a61e14233874b0af21e2e0b18ff88f0b119c7b785ab1ca11dee232877b08ce39623bdd1a325591d9e2338e548e97027c8d191d300c51cce2bb85e08e6311946e541018202434a384c2e106811c1e23384652516468c63845ab813e474c60781910ad243cc00b80870892112c2a382710d36404a2bec6790cea15222bccda11be23a342bf82790d5e42e2276c16701951176085816505ca03321a2cf1f1d01057e06c87ea823319cc27640bd81463f92003c15f023202f40038de083db1d2c3ad4007800e1d5400390b5036b37042358db2800f1e3400380ae81ff02c401040af9aaa11b46ac408d82f21b22003cdef0f1a00a40da8e85000e364c0468ddb04fa0f346f98d911f960524357929f0f7242f40be877908fa33c48018382811b3a146c98b8116fe00a47cd8d910aa6023438187070f0e3d0c200847d02ba444c67880eb02fa4aba046c5531d0a2e045bf802902ba33c40be813d03da42f4075847d2225001e01c8def0f1a06d401480071bb616ac3818f0f0e461e1c200840308fa15f42bc845d011a3f2c5f28be317be2f840578d090166055c7d180cb05c203fc5cb40af8276421c93c8345015e1d9a046c27d011916ae6f7878d036a001c6ed83cd04fa00e4014845d0b561c2439880eb0e663f2c0a486af217a1ee43da847d0ef21e241c1840305a615dc7df47339a12055c657844921c51cc61e6805f008a011c3908d091c3a02cc1fb8f5c8e43154c7e5814919f51c266ed817d253e11b471f45ab84fa00a4046ce3b007207bc3bd8ea10aee0872003c039005205bc7c78baf195e1e143c5878f008a001c023844b1cea3a443848f3f0b561c84398808d251a2f22398ce2908fa47646848eb90d523442390c17d23be04922d5c16f195e00e479f91d917d2) (ReplayFast.packedGroup 6 0x3d1c142835b007e3cf407f4057804a12642a68057087231bc25980531dba16c42a68499251a11b45f38d0b0faa31146ed81731f1e149a622c2871889015e282928d0236056c8488527059a1a8c02b8f3b050a0d6a8afc6650c7944ee72385531c813aae1498eaa817312cc05c42e385c6166410b51259f8a0c5414b809aa2271c4c79591038bf644062bb90e2a1df16448af50e38082127421f840ea0cf00fc12c82e501a2006c8e74b17805210ac023805f01d62c5a646c4f10aca3d94646480784b2201a646c4f108b612643cb90a70d76323205cc0b920cd436e2a384bf0a95434e0cb809a9fb73f6c387420b88b6082a864c35113d609aa861c7131e5648942fd507788ae10fc83b50bd832e489a85cc0b3249142a609e8618a11f0a0c6564eab89ee05847554efb806e110477d508b8b463312844c3f5006e3cf25efc29317bd420e09f9069805645da812c89d03fa22aa592c287050a35d2591cb2516460c52801c29320793f8e01a88069fb71e242024c938aba153c6494fd388ce4a9a7dfc14719c113a627484f309793eae5b68b6f06293d26360845b1f551e1e016870d0f0e01ec2018401026e3d22684c139028e34227d5d24109a6082a7d2d25b241618327cdc697222e3ea41c780c884171b041054f8f8d7247ca742c6730cee189c3198e848aaf15742ab4f8d8abe38ea7bfc1fd10013b0e3188ec29a7734ec6ed4491892202d40654f5982ca1b046984f498aee11f48d74f2389c617a2755c35123b53a867e890129a7737942b085551a753a36016814b252636226eec55b0d5a144a6c4c6ad0fb935e6228852a9a9b1ab428b414f8166053c0644ced9abe05046764291852248f2695cf23080533ce929851298eb1b0422d8612989b174c306496d82ca25b261dc5ef019a445c138801b0022032a61bc6c1235d04a60528128985f05647554c298cee19cc2f34b9784c64912403c2cb059e085212ac1970129092e1c283ec81ff07bc91f90e704960fdc0f7803f21ce095418a907101fd1e3e730908e8e630b2c398435b850e376c6c8926d19e1093e1c380c882530d6c09482930f1e3d0462c824f25951e3e149835b02523cdc6148b970f1e30dc12c824f16322c6c01f86cb03de09ac7a490e7042a113c2f983bf1f5230e484682e10326420a3c7c02d1d1a1e3c38a8081028a04e40a38ddb183e49b4631424f972e04a41ad8fd3186e0964149824f0136201c2bb8fa0849f0d6c0948f3718522e5c7e98c3704b200b40cb8c1f027202043878789049e100a5cbc12906b60a141438d2b186d0d6e1ad8b9704b2093c4034b979fa604a46cb8fd3025211b46178d9286b70d6c7e98129005a0a1c6ed8b97047a09641288261052630ec7a08d8708761c0c3868bdf00f604e46784c3b97022dfc0bc8fc519e204e47ac4b9782520a1c6ed90e71fa6365c5cb8c2f9fa642d46ee4b979fa62e5a5efd13108a246ea1adc1291e6e0d6c6a4846b1ab10d6e0948f371ab23cdc6c44129825230bc1ad8c3b005a01f4386879517be119c63a435b82520d6a61dc2851876096414390e708c63132617c12925650d6e79b8c2e849f15dc81f41298252093c7509124849f119423384631fa6093a094c28719e60964094846708c6439c6f1412999e60a4c7a0805307ee393c36581ef0be609ac1ad812923e133ce1438fd308ce35e47bf84671fa633cc386879517be3532679cfb521fe04e46ce926d19e53dfe7e98f3717553dbe7b78e25085631aa7b7c429085e31827aec14b027e34227a9c4631b1d3cfe5e3842b16310796053925f052e15a40c8857d21e601440f24eb984b23ae21f3c3292321079607d902507ce079279bcfe90f063c060538ed18526497a75cc0a71fb20f9415fc293057d3a862bb91029d3344043894e858b4a1792392c7250a29122635c86bf1f8618f424484b308f6005420f4e73871a09c22f8c5b10be139560b38d308bf31aa42fc4e4f84b2439a695c2591a55378600d801101a1368e2b58be29b170b2c16683989a9b3f4c6d14c458d5604fc79d47e38312054c1a88d4c83cf079c06e81e28f6b052c8e0477b8222127c2774755828e1862384c13902fa4b0230cc6a91f55082e27b81610a5106d69468bcc81a7002406940df848248d470a40af8aa6144a031c1730a4d001e0318007015e42d43aa40af80c606d4003cc4500a6018c003802d041609fc8d687131e561d4c3f180af22963b7485a85a701be0a2430c82aa81bf31140298439083e12e476e85b5216a001c016820b235a1c4c79580af22961a8c13f85fb0aee42a406f928d07ee018c7a0902b02f2063c0c387090ef6362a384cd31007e1ed479e846d1fb638ec0569148815f001c016820b235a1c4c3a9827f01be31149468053015e018c6348edd087216d420f810b0972378414482a90e1209046cb470985120aac1e482a9047a2fc43848cea9bc3042c5f8802d235a1c3c3c487130e7e09fc0298f412056061c7278d0f1bc2365a727ce85219209048264de18316063c0bc810b251a3cbc7ed82e1015a03348a484991c7d186630c86e50fab11b472347b596a61ed418a420b80c6311472490b50fa9037e62280af00c6001c01680790156447414480df04fe46b43898f2b0ea6082c154823d1b121ddc6ed90b521ce3e326c4d0b508da3552105c007005a018c0578c4500f2)))) (q (q (q (ReplayFast.packedGroup 6 0xfdc029911d1e7a0a24011807d0e261d4c55682a892bb0f6402f829d01562c9c13f89ad000e25741fb8053223a3cf4144802300fa1c4c3a982a908ce2ab655680431781257621383d900be0a740558b2f164e09fc166898308c62d945bd8465179e25747e6859b16a22f2c79381390aba49c2597cb2f07b2017c14e8b3701564474233846317ad260e02f829d135a001c4c14b3780be0a744d680070fca119c5e04b2f80be2c9c70a87130ea609fc14e89ad000e0a2459787e516c2493c5e24b2f80be2c9c1448e9b03ee119c5564b2787b2119c5a34b219cce179a582c4570b26182a540cfb100fd0f664d68a8107b2432c5828982950326b45404b09879a2282540c2f9060a017c14e8a8104ce432c16782d1000e2efc5bb8b0f04f2090443f84631762014c01c8020960b017c559c29d000d2a0601d90cb059e0b2c168821d042a173c2ea8a8100420fdc4d2890e950300ec1668a81010e112c3eb4a81859e0b345404aad964209045c34a81811e09aa4d6c2cf059a44f2403c03b100d26a622c90ae87b300c41ec497382e62a021f4c2cf059642b2183c59b21c5095e12b8fe280bf0c1c02f83e90b462c9a1f4c0a5160a25cc5b0842f059e04a41f449738b46029458282cb05a22c9c0128973001a01140298b65085a12744d492c492e70fd43eac2cf05a21d521f4d00316d9017e183846512e60fa41fa82cf05a2017c02987558082008202fc05f084e1f54216875500ee2f2a3aacb3721fe1c44748902717a61d545ed405f8faa26b402f4a519e1e14424d6c3f500823cf402289ab08d62d1a4d5c04105960b44012849d019e26a606880eb026e40c202fc3f500823cf402282cd166e2f3c01290bd16a204e47da870f1e3e017c07589a7893a4b124d2c9a1161e10b45d849a1885e3af21f4c97308ca0c1c4d089a507d202944d489a3134d26a61ad8ebd0251269e2318bd2934b26944d382cf216a400c60149a7814a015c1ad8b20934b268c5a18057168d268e167900293432eec85a898388c62ec24b9c5a3060d1f560528b2108d62c521f4c463166d0f6616782d107ee3ff2183c30708ca2e7a183c3e900a60fdc79e8b5d0faa2c241ec8b9d060e0c1417c8039007e010459780ab16e6099c5c88147085e41940fe84391305257627e8cd28fcb0124844477f86320d7c3bf87e48fab3d7c1f4c46317290f662b283e8860f0c1c5d1830305f20fc41f48b5d059a0b2c4d489a1134626941d183d109c2134c26f8b8f12ba269c4d587d5034a0f642b68973250a26b24d4c9a906060be41f883e916ba02ac5288565175e2e745d186390c5e0b2c5c786c707a21ab45564a51815615b401c81711db10c1e4d48b0907d2109c2168b9514a202ac63790b5097e0c1a528c9a9161210b45ca8ba306060be41f883e916ba0b2c4d183d1171e1f5485a856c8fab15943ea89d982c22aca4d4c9d9135201240198f3c93b30fa426989ba860f2c241659059172210bc7d18306937700cc08792c493530b2c1fb83f511962e542148b90860f2e7c5ae8303060e0b2c5a5819d02fa29423eacb9f16ba0c0c18382cb169606740be897287d30c0c17c83f107d10bb6176834687d32d741f489bb0faa2d045ce855d188a277c4d486390c5e0b3c16686c30c0609c24d4cb5d16822e742ae83e9132a0b2c4d482cf13b207fc9318b72988b0b2c4d48319059a26cc31c8303188a1f9437286db13c13116326877e968326ec5c781731b1526ee5ae83e916821f563ea89ba96832d741e88ba287d30fa45a08baf82de00e4805849d17222e2679a800696830b3c16880ab0092118c5ca83f700660082559c4f724e52aae0ba8a818d8249d21f4cb5d07d21f562b08ba287d32e3c18182f907d22d7416682cb17460f445558ab306ce2a023bdc2590b2a49f41cb82168d3b164482445fd827234122fcc2fd06120fb2244d08f1931015e233805688c315b4277435b885e04a202bc46108d6015c0528c59197a00941ad8ddb239a340c09c807b0e223a443898f2b1c4a122430c8e1c891305cc24c85650a4e419c3518d87050a17f21adc35b1979118623580571ee50d6e0528c59004a051403d87131e5603fc712405780ae42d40528bae869f02cc1aa924880af2e2485a802500ae3cc41a78d0900f61c4c3888f2b1e8610cc0298421093a0104207857707ee3cf479885b50b3616ec1ad85f90bf60a146c8435b9a1215b463784b9251a13bc0758111062a0a5c7a08179227606c21a7c43318de12cc0298421093a01042078571215e112c1fb8f3d251a165c31e829306b209ba02bc0250bea015c230834f1a1201ec388846d1d2238ec30c87d4869f00941a7807b028a2f7c6ed434f80ae1c44748835b0e263cac2b680531dba16d4946843918de12e48928687096616c405983f70ef618f428084530d3a49246ed80ff069d0d6e2368be6869f39047e58e4680af009424c8057026e051409c8ddb1d5633f48338b4119e1015e02b802500f61c4c795849900a64a3476e84390b6a16c463784b909660d6c26587d501fe376c0b9917105960b741738f8f062a18f47e1852b052e0d3c2258f41078e1a821adc0531dba16c421c87131e564a341ad8ddb01fe1f521adc49902e628e44b4852709120af46c540ff850e3c1202bc4990a0a0094029928d07ee153402b8137028a04e42938ddb0d46) (ReplayFast.packedGroup 6 0x3fc40998fc5089a08e2315c33106d6138409b80c50a4e482c7d0922101351226270836a87cf088c1f3436b86621224519836b056628aa244c48906d618ac32d8665142a030c15e80bf01060ae41598a330bca48847f8810b18f2461c184826b0b6e005c7a5856d1a7625a2244c36b0c4e19843328a1501860af405f8083018a103c17482b314660cc4165848913ea27be7ef87308913280c4f789610412122250fc5f712e12856062866106d60acc51980bf04de28262258d7893df28241ff8a048913381c592848886d728cc06282cb18ee189c31f86610cb6199405f89ef0a0a149c0ec836b148228a45178a3d14860ffc241879f0fe619f4370918707762912502ca05142a0db4518436b8a4e37641dc83bb0aca132c50f8a5506d60dec1b78a7c86d72a7c1b58ab694ab18342c18df11bca2be452a853715cd2be63708a9d0bee2be250fc60d16022bec55085f706f6160a3b4c7691bb527be63b86650cb6287c4f74dd99cc217a24f7cc770cca0314061840f017e196c330862714660b2c2f48e610c1a020c4fa896513dd31de0858c7693ab27844ea853712ed30761db8c1c93df0fcc4f78a43197732ec6ec858299771ab43558e0e93df0fcc6f28e131c3627bc65d4e538abe3e4a63bd187076e28cc1988a2b983a0baa509c2b11839280e5158a1306da280a530c611251e442a3acc54913da37c203bc40b00ee11243ac447b88f61a8431e4a4b8cea0eec3984a1b8dda394a11bc3b70cee08dc39849f587720f7c7f88c7893e7286c4fa89ff06da27ca50dc5491906292c1bd836b14c128362a489ed141a286c1b68df0943331dc504ca3f14320db45044239846608e2753c2af04e528ee227801f04e508e611c8ea6946b014404b49cb8a1a142c4e54a33876a27c6085918693df0a1c3578a0e93db27b44f78a330a6e28ea4f7c5350a6628d24f6c9ef13da14c44f849679fde25a428389669fdf25c44e8850913bd3f8e5038a0f0a0e28127edd08d24b53a9e06190a4845308b411440e9813a03a25e7cbcf0f751f7635487dc9b4f376c9158da708ca3a9a7e6c5c109dd167e2f7919f03de183c308859f0b1a3a8434b90ce8df300a437c8f6a9f2743fc0a38f92806300c404e80869f731a5c88b86c4845308a40104fb58d321b6261bc173186d37a62bf8de89ddf112c7774fb18a3e0e541f942098bde09ba101c02700b90016104800504053e9e34f90129f4718a431a85a49daf037429f819c9bd705bc82f4dd186120bec13346018d6a180435d8dea9b87370c2338dd09a1b00e404e8d0c9d6b05f409c8ed7231137a61428c02892f125c8534cd38bde49ba57ec01b02692a6e111829f1d692a56197920a95270b2c1978314949f191c77f90ba949b1ba453a4a4b94962a4c52685371535292e54a8a4b0a62293a54ac5330a6a2a52563cac715fa334c5644d6788be37a2563c6cd158d31163748c449a1b260c85f4707807e1c1a5b2c4991a1916762ae8d66867702cc2ce42e38ca62d9212ec25d05c502e627f80b881d31f9419d404b809603a276ec0531db932060518c8096cf01145b34beb8faa2faa7bdc02f209937d622890b68b0737d46ed447f88fe160a7b9ced522653cee265854a9e0b127475ec59b1e493ab6365922f04d53aae020810b093a3fba6fac4671be93a9e85a8df09d3314cc6f84c33809a30ca243c4870e261c3423e8f2b0f2a453234ec027048201822c3c5870d391ede20187b70a2537ee05080069be348b46f84de98bde021c2298011025609c26cdc3d51bc92f4e24c8bd29b17052c8344d31870e09c2684c3c50db5341613b827f1b352b1e57e8ac719a71ba46694ac78dc22b1a669c6ef1601311637086e7158130261578335209d300e0168fdb01012f8e016902108092f4e27b815b0a492f3e38a90fc869f14041a74bcb9d5a059c58f920d1a612f1623e8de8978315dc3064bbfa1e2449a5ddc04904a92ebe0cb8546974709fc8fb87131e563fea5cfc47d24fd2e760128080972b012404d4b8f9d3201fa5c3c1ef1f4d2dce06b91bf23352db616a9109048d2d9618e82d896bb2d7413d82771ae92d766d282811ad52d360a08b4c96a3291452086e714712d3e01f82e504390f0e04b83c301292d2e01a907d00e52d1e0a0807a968704fc13d80809683157c6fd4b37808a2ed2597c7d50bea01141ccc6390c5e0b3416583e5073205b4361839a87d3010c12c83e8964f014c2104b1f82ce042c8174b158072058c16582d11de1017e27e82cd05a2017a556c6c117c51f564d687d493570b3c165803f0435269e22f906082d305a47534983859e0b441fb91e692bb15dc0a090648fdf029400347d588ce30221ccc2cd05960f941cc43d98082011408589a68313027c22c8ea880bf062409a404580be0a744d6800707b22efc1fa87d5135a0f6402f829d000e2efc3f28b1f164e01140298bd3085a26aa1eccb2700be0a744d68007059e0b2c13f8b2f07b21f945bb803512ba1c4c795825f0fde086a4aec3d9165e017c14e89ad000e1f945bb9299089a2d84593827f00fe451c09b9273169d0f6602f8b2704fe0a744d6800705960b441ec87950e1a01fc7b5807d026e2c3c011849d01a10f661ec805f053a02ac593827f135a001c4ae846708de118c70c854d08ca2ab44c18b65162a2f3c7968f7b17961a8c7dc4aad84fe)) (q (ReplayFast.packedGroup 6 0x1e7c2c2862309010bb607c806b08f604c41618391070a0e4c1ae917312ca16cc4b783b912f217dc4f189cd136a1bb4320868d141e202440187f50ed60bb433f497988f604c4161838517fa1cc406189f892df0e441c2835d12f217dc7f8807907220e1468a813912de0b946af86ed13f60f946e7497993c626d44bc86ed0c821a341a49157141d0dae707827f1b5d03e61618393072201ac27189ed12ce1344339847b02620e1406182e5081e0dac4c78993132e26744c58991132a19c4238864905921a341ff80f91afe383c3ce857b0e010dae16182e50176030c03c847b02620e144fd823514961cc41dc83db0a920dac6e249ed8ce60b0c1c280c3017627b41ed8a0c93db043c0ea8079015501ae27282c307220e4c2708a1112ce01ac0618a11099e138450a82c301760e4404183db08f604c41c2839306ba08d4525873113da2ff41428b3e942b0b0c17280bb07b611ec1c28b831419284603580c3058602ec1c283db056e0af487c8a0d846a1cc24ffcb5b171a2c1c7298b2c80d70b0c1c88385066201ac0ea80c307e20edc4ea8a0c93f302ec11a406b85860d741c9838509c2133c1c88967142e292c4f6806b08f604c4061808305ca27ea4f6c993133a262c4ca8a150d62267c40185310d1d19f64ce899b0d62192440487f50cf901ae08580c305860e4c270847b02620e441c28331142201ac4ff8059017627b421f8daf13f2119c6e449ed9372275c0fd822d12e901ae270842701d635c46b789ed00d5284617282c280d735c40358c3093ff001c270843f187a36bc035c06b12cd27e64fc89d71b7527e62bf8dbe93db01644dc896713ae02ac6fd8f29011635ac70c81fb21d9275e4eb8a10846b27b40f9823504d508b6133822d13d926e67f189f913722a624fcc50d0a162a3a4bac9ff12ea142c28389f893ff29a4538850913fd285637686e3154927ee6828cd504f2327a3e8d0b9069e1f424f6c1f323ba09c24bac97513f526e62848a908d6326744c5899b0c821ac24bec44d004125ee4bd85e88b6727444f283ff138d11ee161896903b21384271838507260e4426b8a0908f616cc4be85e48b670cc413185b2936f09bc1db823092fb08dc13745b387e20edc137447b858625a40ec813106620b2c27082e509c625f484c82cb06620b0c4b481d907260e4426b84e101760b947d684e3099615941c2897d05ce282409883db0bca3a1436f8731047216cc226847a92fb25dc1ed82b912f739a42ef49779ba20fc24b4c2c307220e4c06285268263043c098431180ce026a098c97b14960b0c1c9926907220e1418881d903aa07041ee8131142a1cc4339867906d62d64603896912dd0c4616183930c1a0e440628c3712fa25dc4b382bd062125de4bd8a4b05860e4c3068385066226dc4bb8a12936f49a44dc497d92fa0b0c0628c3712f6292c1c99269136e26e61dc897e936f0cc416183930c1a186c509497d85860e141c992692172031461b8deb12f6292c1c8897d0e6219e45b58b57167e3d9409c862713da2fea4d9c97d07e125fe79d856c92fb0edc91e497b85860e4c50b860d070a25de1598208862337ac055405180a20c424b3c97f12cd25a64bb897b023a25a4376897092f726e437689b292ef25dc376897c92df25bc4db811d12f50c4618483111431286e223844f0c2528661188096942f0cc4184810b07e128563ac92670a8d284e0ec83f0942328fc5168507146d0d261d68348876714d41d99206941f0dbc3584a0d80d6075405540938092024a347c80b0d1d281e7718a058652088c12349f386522a6a1f3c29f07cd27c66ed8c4b085a374a4f7c1d907dd275e4eb85090a162b824ebcadb0a1a2ba24eac62b0115272e4ea89cb1a8204ec67f49d59baa33dc09e8d34939705240a18ce485870b0c08583ee92ff04dc4e58fee92eb299c2868a708eb311242a3436b93aa0dac4bf853112e917866418df086d714cc29a89d685870cc41b589f1088e02ec27282c31fb61d6415982af046e17823acca330c5627c22b9c573087216da161c9f1089628cc3eb82c28c4f0704244c3b903390b0e4f9836b09ca122405f89ef05860a7451980c50662496c175920d0c4e18fc4fa8a0501421d62502c33105d6189c4fa9221013127d61db82350e6127ce00b89f1089628cc75349f194260ae4159833113e20bac31f920d2402496c05f89f513de0b0c1b5829d1466031427087598a4e4884267810b230e0eec3ac8a19140a27cc5078a0d142e0db45034a0f948e283c50881fb07cd28362a489ed141a141c50d428f851e07cc8ee8272942727c490080bf05860dac91084e1099e042c8c383bb076e2d444f685491e8238cc2318e469407290c3708a4493e328cc60e89f093eb030c04549ef946602fc9108ff08c57112c13742c3826e0b0c15e89ef146648847f8862b056603142448eef04dd27be06180828c570cc451982c3057a488431582b318f20f7c39881f304d518ae09b862705d63fe47f8862b13de2d345d649ef829604fc5ab42c385860c3479b91868c570c441868b3f1646050c59942c393ea0cc4315925b058628cc50942c386620b2c16183b713dd27d609b836b1466031419882cb056e096454a82eb09c2030c3138527010627d4730462b86d618ac27285e08c5743e451982370586075431580a1017604dc19882cb18f2) (ReplayFast.packedGroup 6 0x14619882c300a215c406180bb05ca019c11a81d500d70c341f840678ae20754062823900d60b0c1c88393057a08a407c840516e230040a3806681f308a42b882b1057a0b0c08781d505ca02ec06280c3047201ac07c805107220e141c983c901d608d433a8b51046201de9468076846301e44dc89ff028e0a141048b6e845315c415e82c303aa0b94062823900d603e4028866507220e4c20286330cea08c41148b3f1692157c03385e70c2a143456e45e795de1b845784571847201ac07c82c307220e4c08580c512ce101433a8b6b18022f942b089dd13be1b844f044058586030c05d82e500a208d63328385059608d439883b7247a33e413785a5089617cc2c4423980d625a2109c02d1e0e1012106c213041a1994165908d23ba25f4041c6a118f901ae087805100d60cc410781d912ee0944198806b0586014410781d912ee0f6c15780c3070a138404184d70cca1cc4319867e81070b0c1c9839103b2135c198805100d6173c315928f070a020c1f882af041101de5ff846b179901ae19882c303b201ac23d8077070a082203bc0c305860cc40ec84d700d611ec17280510cca0e142708cf90cfd01ae27082c305ca030c0ec84d700a219941988c2900d60fc41dc83bb0bce15c411c85a5099601da11cc33103b20b0c61489b300d70b0c05d82cb0726014433284d705ca0f6c265873100d608e42f346b38c361692358c5950c3919fe13785a50896102a2f3c0f90bcd18ae50491fc8bfb1fc417645b3876e0ac41f8447b876e0acc1f842ed86521a02118c6650c662ca417282299bd63ca42d241319a9617f465f40f981f20b0c02880c501760b9426880c309ca0e1431583930cca172c3398385059629842058cf90b4903e616582c30726014433286730b96031405d82e509a201ac0618331076e27d4118406b87ea0fec2238a610b49019e5178a390a0e290a028c0c505860e4419880c300a2019c03581d5070a0fc41db89d480d70b0c1c880c300ce022c223805100d6103c1728131056e3a143cf408387720eec4bf406780a2019c03582c305ca0e441c9833105da020c11489d681070cc4061805105860b94176806700d6103c07c83910726020c64c85b304530754271810f0bd20af40554083826203e416182e500d6030c207805103aa11ec19882ed00ce020c114822d057a3c8a114c57f07220e4c4dc85f71946157c56a83ff15bd020e09882c305ca03e403580c3081e08a404145b3937207ec4ba40838662014416182e505da075407c806b026208b41ed82bd0e62178c2da8cdd08d6330a028c06700d6030c20782c305ca02ec07c813107220e141c983310596020c35886b304520144401867f0b6625942fb813d1909200e63d8cb9027a287c33f46b385860e44033839312d6273428689e48d631ac406182c30722020c033806b081e0b9407c81310726322c23d8c8f021e302c2178a2715a2143456b46b185860e44033839303b2259a23dcc95191615fc6434229968a2cb42bf8b3480cf01ac061840f058603e423d83910d62019c0418229196d01467f890b91f8a113402842299992043c609842f1381019e087806703aa1ac416182e501f211ec0988dfb193e3244609802f19b233242b0842f1a55019e358806b0186103c16182e5017603e423d813107220e141988cb71c1e2ee404584470896019c3cf8c531afe36bc13c824114b208a413346b180d6030c20782c305ca03e423d813107221ac435987c99c06118c6fc80531e961194706479f80d60b0c1ed82b7057a1cc411c85e280cf2ee403346b39bf6020a033c067136d1ac666a8cb70afe327a30acaf30a122b8a176c1d500d20adc4bb422d8fde02aa07cc2ed01f201ac09882c3070a0cc406180bb05ca185403482b70459185684c82cb07b60af44bd42ed80d611ec09882c307220e141c983c9066203ac176854d03b2185433f810f0996030c05d82e5081e1acc0a386b11fe20ee4637879f04fe0a1468d8d1f184619f4690479f846a3eaa359c97112d6259435985f700563602359c97112d6259403d85f70e223e446a246b1828e3efc1428cec8cff26744b0850d132119f621581288c2b0bb40ec80f900f201ac1618391070a0e4c1ae83310cfa18544b5867f050a11ec09882c301860b9450a836a8cff11ec09882c307220e146af897902720ee47f88d148c2b0cc4161835d07260e1403580f905da19f423d81310c2a27144e789e907fe17dc33f461586620b0c1ae8393070a01ac07c82ed0cfa11ec09886b30c861ac430a46b38c860cc4161835d07260e1403580f905da19f403c847b02621acc13f82850bee16cc4e889e70f3e188c15c86810652261a3cfc36b1e4e36ba359c06b05da0cc4161835d07260e1407c867d0d6611ec098867f0b660ffc4bc86e10776274a359c2c30726271c2fb86e112f20eec4e446b18fe61f243cf86b1138e1acc4d7479f93622744359c68d0bee1aca358c3ff0cfe0a14311467d83b2266c4c78997133a264432183ff0cfa1b844cf899909963b344c982b908e2260424083290f3e47a2176c0f905860e441c2839306ba0bb44dc899b132e26744ca86ed10061ac2176c2c307220e4c4b382ec9007481430a436b93f635c2176c06b08f604c4161838505da19fc14280c3081e28541b5467f9c1e103c204801123c1188e3fc87f30f96))) (q (q (ReplayFast.packedGroup 6 0x20a4413854f02bd1b562ed883085e720941fb8819048609047a980d590260fe400e83f70e0e298441986830fe21fcc3fd880b1d921bf48e1921701e6207c41480d505e6035c1658679098212f440b8c7d0a5e4a1434486d5106d175652c829d033e0fd400f8013003200741fb8e0b1c4a31ac7b79033104a366408588130baa206453087c3048620cc8fd8683098e1fec41486fd242d175611e85d505862d3c39247c390260fe41fb88190486298441986830ff61bf43e1921701e6158c41480d50a5e12f2530c5d71061296652a8445104929560098019203927265fc829d07f21c944e4899c949f3a4c28a4a4b90b6236c1b7890093af0bfc78b44a188aa12548c1448f89e20fd4250848f13ad291e00f8270948b13ec8e547259bca09ec6e141218e4a0482521c691196128fe290900e947b0cd415c8ecc946f0e4c19682b3209d0b6e0f782da9467231437788c2932b0fe442d89012396265217ac4fd175d039e18e865103fa0b64202875d05ea1bf40734a31864e4942157c3b7055e0fc2515c64d03f20b548848a2a945f0eb450bc11d142d1f9e18e864d06f21f9a178c0d905e10fa609383bf07d128b60ff8aae94570a7c9094a2988823d3a50bca172411289e20b8c5a93cb27944fd4a1fa0e2109250cc67105ee1eb42574a178ee22856393814c94230cac9284183823a060a507d0850135283602d89f88097012c95149ff8e3603ca4fdc31d242127b608e89ec93f319440fe8b6c80cf19bc113806693eb075473e49ed81ae060a4f4c0d7237d279e00e80130191279675b875693c7191c4f0ceff22412776015828100f9275e8598f7093ab0e94111832120f5273e00c90749373157c6a6462781ba189a3dfc3cd028a3a5a347c68f0f7d26de4dc89b6823319e408c462b939e307a252c6c1094913d627a86930a5512968fe84a50c55274e0c881e093a3186c30649cf88ce30824e6c2e51bc22d3a4e4c5f32395271e5768aef0dde2af24e2c18b247127062f791fc936b19e433b841c8aeb17bc74489b518e9108622a84f309ea3f7420484a108a23f0c2d88575002e1082304caf515ee1bbc56146038c06182422949b993722a243708a8693731ba43728aa2936f2a9c54586ef154926d627985869367113c00f89b1876a0edc13949af8d6e18424d2c2d30009267e1c58270933b1adc50d4997863e293a4cac62f04391af6227844720451ade35b86bd18f9264e3549062932300a486e498f83e60a6481e498b9ba23b4a4c3c45f0bde184c82e8eaf233e0a6c0ab83e892ff027c0b447b78c22183c35185770f6d25f611386171cb9060e1d68f1903061cb6396877092f7088c150824492f31aa491887dc92ef028486a497184f2369a4b7cea10c2125ae0ab905e8d6b17bc22f84528b371a341a445838b3610fc7934023804609fc13d858304ee34a4932827704fe008c694829d0b36001c6a245f38be60d4c3eb402384ee008c2ca84939756348a011c27704f61ad42f7896b12de3494011861308ae348c68f802d09261e54386807b026e44e47df449388ca349c696855b08de118c2138ea51a41008e4b7827704f61ad44b58d2d0d7a1adc3518d2516b626b42f787d112ca338424982710686008c80f855b1a45008e0018023005a048c68f8e7508ae10443d88f6c89272d6c00881f50c7a25c480f802d1a3e115c249841092e315443cb8d268fa30d4413881f50fa125be13b827b0d6a49944b5cd1d03de25ac3068ddb007e086423185c51dba34da4b5c1ef24c6467c34b8ece894b114425290968d6b116c2f789ad0c2631d435a86bb1a3a2d7c63e81ef1bce3a824b4c3c3033900c622f803092cf0a14861910c92cb33a42338cee9013450404a48078d5e407a401c03b01091c6601f8b86834b0c9432281a50e324452188c31101551fa632284710fd10dce326837305a91ed67ea92008cff13ec2a1462f872e3b3a07bc0d901ed03be1c8925681cf016c07740e181ce038230ac39307d515c60ff864f05c616143e5875a8a83036423884ad1d9603d2202c65103fa462c12343e9871e435a1eccfb51de618421ccc0cb019e0b940bb42cf872a1b1a12bc2cf080a095a167c2cf0b46095a167c39904ae0b3c2b88bf0873319fc12b42cf9e6e095a135c2cd05a213f48ce42579732119c5d042318392025210bc23113462fac10b83d904d6095c1cc804516fe0a1459d426b8a822fac10b83d90c7218bc16782cd05962dfc1418ddb04d60acc15a839b227e1b0a12bc257050a0a1c5ba425796560a0c5984217859e0b2c12b861b100e0fa412c8beb042a085c00685cd0b72185458c867f9e6e011230ac615165e3f64022461596762ed4094842b08422f1a1ecc23107b21016167900317d50f6630a83d90c2a08c4202867f08d615c45e3803d130519fe118867f16fe18542fa87b50732376a3dac0a51632009c16582d10b462cec3da916517c11e7e16582d122c91cc62b381911575185633f8231014a101430a846b178e2ec45bd89a51d1d185611884050c2a3f9a33fc231080a201c79b85708c6716e42e68b268c2b0284053857180ae2d9a2a0cb15008910165f880450462118c7f48bd687631b8448142c3804a01f47de843a8473467c0034235879e0aaa118c9ad0c3908a641b80f98dd220ca061c541078e039436e86370979019e1d880d71d89) (ReplayFast.packedGroup 6 0x2b9e339844f088e0fec34b903720892b8e0048abb0dde1b948b6895895c3002448088ff0dc21bb4481916d11ed2b7e56d8da515bb0f5469a4adb879e0f4469749b386c227c242bc85713662ade22784470c22173c50d49b390ae0cd4161844f003e26cc1f58389871209c2441c44f088e17642e9860e90af0b0c1fa801f0026215c4418893042e181443f888f0432483444081ff16f21adc55b4ad78faa2ed2441c8570586002418082f905f60ce419686b7112a0fbc22383f500263ac443f925d11322a3c373808703b6223242bc2c30012225c56b88950dc21bb444c888d07761b6c36f916d0d121a6c297853b10d6220c44580db10ae0cb44408369218a448242bc3bb1d9a0fac0cf81d306ba060c42b4ad791262b4622784470b96184a561c893066a23f255dc6ef0de224e255bc44f003e2a8e8278aa307d52abe00c8aa7812e071404d4aa5889e48da551c3b504e52a6e17e8e9e9533225c3728898952319d43488c7c86e70c641b9439f9d3a28f40e7839e951f2d746568ca504ea3262545c91112261b8448a4a87946622da53eca67112d29a62e9821494ab29544a64a67910a1bbc44a4a5592961bbc47d4a4791e2244437789128587002430d82c3148e26b40af4a47889e111c30886730cea227c4e4c95512a21ba447e489f87121752161c61b001211341fa82c306020c343398675178625544a886cf0dce1ba45de893711fa3d9c0e483ec8e4b254c4a886ef11f910b61fa842d18a51b5636a89368587186c227844705861842216c3f507ee380c2168df88dab254c376895085870a7412b82c2887b2554374895085e7233c37588d88587175430d844707f21a5c781928681ab2554372895280fb016c428400987ea0bcc161800922f610f2004c89f087a295406a800900fa186c6e180ab1036118c4e4407d913e00b452a844f088e0fdc307857700fa1c3c3c48f6f080501f644f86d51b86113c223860f0b2a18440168e1500fa2e2c5c686b70e491b5600f9002858710f41fa86d5113e0b0c52a83f71ede04a235eccdf08ce3342161c0d50586370c52a80d5001209fc533443d87ee035466383f51c0200b42278447087a370c35e91610e1e1e245238129080641ac71b4a4787ee0fd47008a551edd1af621e8dc307ee035466386bd1c6e0a1c1428de51c9e363a35ec43d1b860fdc5ee80d5198e2f6c22784470d7a405c35b8d8f0502379221ec3f717ba00246a880d5198e2f6c14e8a4714d209dc13f8d8f087a38da534c00901aa0a7452a8a678156206a52ac3f714aa298671c84671c49291e3928a4694ab118c1fa8e0b01aa00240528d5b19a2370c4e4881b045a2fe45fb8a470d6e286c2bb844f088e184400c8a551a2204e4832842714b3173c83a4a479b8600245238de494ab004c00e810f02b20d3c82a8c7c93932fdc13b827f1b3227247254a4787de2c224d7c335055d265600f8013003200748fd489f81aa0b0a36ac4631c1508be11785b6899b198410d40d5899a03546fd868281ab1b5430d80d51bd62fdc5fc844f088e0fec00f860f0c2219747dd8fd10d8d1b566e180d50012356c6f58de507de0f3445082751b32406c06a8bf9088e37ac6f28dc30012356c1e683ef114209d46cc8bf70b3e13341fb8f6f0daa23c2405c38f04e11f0e4cf82148e3f426c47944cd81aa0fd470540d581aa13346e1436d86da0d841b288b086db22841b689008e0f1c1c450836711911c1e1b0835f113917562278a468a9f153c44f837711d9153e1b383691161133622380130142021a06ac0090baa035414e800907ea0fdc2a78e01099a37ac6f283ef079a2284383827511e23614216901b18ad1c1e1fa88a104ea361436ac5cd130d1336266829d07ea153c70d80091bca0fbc1e6827d1141153e14e854f000d1a0e2238013010d153e0098f350a9e0354004829d1bd60fbc6f283cd0d06113c00f81571d411a0e21488f1089e111c2e686128a9f002414e80d51bd60fbc6f283cd008a113422383f717ba153c300844f088e0fdc450861304ea16546c7454f87ee2f74004829d07de37941e680d5008a113c2238e2d0292228413a8d8f0fae153c34b86b10c25153e2278447003e004c1fc91cb132a1a8c30940d58a9e1a0c6f580d48d0700242eac3f708c635422a7c29d00120fd42a780071a8d153e06a84cd82de111c009808a81ab0a740048de507de0f3447e400981aa027c00482c387ee33442318cc681bf007c00990188013133401680d5002600741fb82c30a9e370c2ea8d8f1c2a09dc05187130e1e3dbc630873f1e3e455412080df0d3a11f407580091709175616185d508c636622eac4cd01aa028c2a78dc32066118c635454f814e035221ec59513390b0e26680d5003e004c1fb854f1c4a2fdc05180a718d6001c6e189c90b2a10f4161454f87ee119c2318e38899b0fd4179c3f71c16118c700415f889e111c4d740d581aa370c00c8e7e81ab111c0af80d51d52334206ac4471d52057c06a80191f82306206ac2f3104a057c06a84cd1946090436a8818899b111c75440d583ee0bcc412819f02161b5440c824301a90bce1fa83f714aa0bca0afc3f507ee29642ea815f05e73dbc700842d18ad057e52c85d5104a067c00f801300320074276810b10261b5440c82f3064e03c463687170e3e3acc3fe86831066137c26684d923f6)) (q (ReplayFast.packedGroup 6 0x4c32e84cc900307fc4004a8f82ae05640ad83ed24060ed494a49b1889e007c54789b107e12a3e1f7832d066e113c00f8013003a093c1384a4f82020d4c30e48e7888e004c47349eda41a03224cec013003a3bc2448c53f1d8d0ec6009801d0192135c0684353889e007c161c2b304d908c62d9826c822b0ac436541018202293c4ce83b1042e0454161800907f60fe42ea83b51436164475d857104620fc418083531e0515c62b88891127a1b8449d48918dce1bb44ad457192ae25643718938846300640ed823087970e1413842ef90e6218447189ed1091040608a82c3089e007c080832d15450406161811505de08f42b883ef155e0ec41fb82c3022a2a6c17783ef042e0f2c1fa83b7209e0bfc1808891048204049458c508203004c00c80a3020122461fa83f71121293e1d8811505de08f41fa860501be483430589f19afa119c6c1499d8762085c227801f0ce6267435b8ae704e1267656883b1889e111c308811505de08f4161844707ea004c06f83b106020be435b88ad07de2a3c473c08b039e021a1d8c115241a0f2c17782c307ea22b4469829f03f223045bb8b790d6e413a08ac8e7022a0bbc00488a111fa085c11e844f07ea007c06f8271076223e44ce81fb16f1239e22383f50586045445082ef047a037c54788fd0012113c00f82710762184c4b58ea087630fec1fc85cb0c0a164447f89011d760ec2470c3fb07ee3992448cd7b08c635f23dac11d19ed0f2e1fa82c30795182e81281f903f623422e8c8f10c16174439247638c161c942e8890e8c1717342e58a46822b0fd4161811507970fdc6d5846b1b6101f603e8912822b04541e482ef047a0b0c00483fb07ea004c1fc8019079e0f5415183cb1a6a224430587630b2a164468f8ebb048230943da872512a61744378807309c624da3dac01300321734039839b017e0e723b1c3f516c22672305c3d507ea2d841e78d3501aa238457a85cb13390f2e17782a3022a17d4004860b01aa238457a85d70b82172c1e5872b8b02256c375893a8b031bc4372893c879716040e383ca8b0320d4372883687970f2c1ea8321047a0fd400980190b0220d44ad8913129a21ec0eb866d044a2144039805b01ae2c34828458187960c8411e83f5002600643728837122a253c4a3887d03ae19bc11286490ade214c039858100b6035c3de8b0d0ec5182e1778115079208f4004844f089a111c1fd83f500260fe400c801d0e56182c3928953106216442e886f11d76243c49b88e903a2071c0eb8863025e21dc4268073023a016c60d472b85de0454568800907aa0f3c15083c907f60fdc5438e671a123b0452a86890d3614bc11285dd0e562aec3778ae30a7620cc4758879125a074406d818310c91cae4ab883511da24ec0e881c703ae219c43d872b10a1177637886f312ad058e55d89570de624ea08ac2ef058600241fa811502c60b2c33085dd0f6a31f4348869711ce0a8c6d2836111d61ba447748e7915e238637488b28f6b2e4c1e78ba88bbb113c00f8e7282c70bbc11e82c300120fd42b881630bba1ed444886b717220f545b0489197260f545b147b5847a10f22eec3f511221adc5c98b1104822de20b1c2ef047a15c4161800907ea2ba40b185dd1b4a0f5469a843d8026006475f416385de08f42b886a305860024227844707f60fd456d83cf172635ac81b8daf07ea004c00e810b0192033c09b816308fa32945279068822b19cc3da8013003a10f408a84e5019d045621e8013003a180408a489197222c3c1208b768bbb369462582411ae915c600f80130b2a086a08ac6550ce60bbc11e82c30bea00241fa801300322b5c35b8c7d15ce1a4417985dd11c615c41af80731b4a045456e45dd87ea1bac477835f1b4a0a8c459443d8caa19cc177823d0bea00241fa801300320fdc26a84dd09b201cc56b86b718fa2b9c34882f30ae21bac477843d122915c61fa83f71212238c21ec35f13e10bbe16185f500120fd4552889105de10f4339865510ae177426a84c309b22b5c35b8c7d15ce1a44179867f11c215c444648e187ea17642e488e11bae37c436789548bbb177442bc6730f6b007c16586b72402165444187b48bbb19cc473865507ea215c2ec85dd0b9226cc5748c7d0d22255448789490dd6105c49b84c912552ba65c883cf174926ce4d686b691cf0fd41fb8bb10d6e2ba2470c35d06be2ba446e88e7082e238242bc013003a15c4446860189c6033a2b8c6eb2232226221ec891154a446421e82ef11222a9416185f50012113422383fb07ea0fdc42b82171cca2bdc44a8943115e252c4ac85db0ade1bac488893915f2180435b8ae9082e24b426584bf109e24842b888d51d9e2a5434b825f136623aa57cc3f507ee19e45d9841712592bde19286e9128e253c321856f2309215e22784470c1d10f617788910012181421e8591089e0fec00f83f90f8f3aec13842ef91222a9442b8009110a220c88c88ff0bea240c47e86e70c0a176c2e288f711f223c447d86430ade16043e387bd0f9e1fcc321868105de0cac2d68843082e132c47a4ab7882e23d2448cab711212bd64ac86e512ad2ba61fa83f71b560f3c6e94891954a215c2fa800907f60fdc442889714fa2a643788e671126223444885d70b9645b47608887111e21ac297853b0c9215bc4458581082e036c3e38eb3095d) (q (ReplayFast.packedGroup 6 0x247c23884810f4a1bfc88d84e3109910c61eb8649042a0024378836d0a0a069408083f51c0e1a942ec8881111a0b1c28d84c91112222c338847109021e743d287010dfe15ec1b943d7842a0db40d2811502020024009801d08620f5c2bc8ad1128a1bc4499851b0c0115e63928a7d0b9e2514377894288630fec1fa851f086215e4291c9330de6250a218c3fb07f219cc56889330dd62504551894687af08541b68505034a00241eb894511a21bbc378864d128624cc28d84c9123624a423884810f4a182c37f837287af0854190810100120fd47d18ad11c0e0f5c4ab8af511aa1aac6848a33085b28ac45743d78012085437788d71dda22c210ac36d022a0404004844d088e0fec1fa821507ae1694568865d0cca198c2e888ff12021c9446485230dc2173c2dc91211206221447d87f10ff208942d387cf0f2616bc233843087af08541b68505034a045400483fb07f223e42ee821707ae240428f852111ee23cc327842d110a176447f86e7120619d47c786a71192448431181ff114110b608a88f907ae240408083f50bba381c10b821506da06941fd83f9085a16647c7860b16f110b608a81a506da0f5c480852111e6193c28f88f7042a141435388c903fa1d6c21688fe8eb70fd410a811507ae24040d2836d0a3e23dc35388c903fa35d408086550d8a1a5c38388da8d4f045408080090cc2480436288ff0d22120e373890287af04041fa8e07022a217a10ac5dd034a08541eb835d022a23e408083f51c0e166446486510906202c47f4599872e217c48043d7822a085447c810107ea0f5c480885f1c0d120e47c81f7003e004c464821b241e17143ad88fb0f96293a1ebc21506da14140d281150a3e148447b88f307ae23f2216c62322410f5e08a88f90c9e07dc080800907ae23fc37389030c461a4489086c50cc223221ebc8f90c9e07dc2e088fb0ade16143d08482842b0db40d281150202002410a83d70a3e197436288f70d22240c37388fd0b9623fa1ebc11511fa0454480810100120fec1fa83f907ee381c35586a71ba62e9c2cc85d10b9e172c2dc888511fe23ec37086ed0652089420b890311ee23d475d80c3099626c446d4215834a045422783d7042a10561c587d6842b2404004844f003e004c10a85d311fe1b844818adb0d950f5e227838f0fad0db60d2836d089e045420a83d7120110561fa8009020210b43e18115082a2b4447c8a67110a07ec4504a678bb223f220ac009020210b43a186a3022a1c9453385c50bb623ec20a88f094cf045400488ff0dda23dc370890302020fd435187251c0e217c47c85d10b72169c47d485f8bee22822d3c427022a04041fa83f907ee169c20b85e511ea3e8c77e442d801204043a183f50d4604541fd801f00260fe41fb885f11fe1c9433586e10c821bb4703890311ee1aa4216821914ce17442cc85b906523aec47d88db044a105c47a80c3099626c64368b73108510b62ed825f085a23c242fc5dd1017007c00985cb0bb208622eec11511f90db60d285dd06d91f0e6c086a91afd1d0e1fa83f71bfa1aa46fc45dd80121bc408087430bba1f0c2ec8ad1115a25042fb885e8f87040456883f50f86224c45689410bee07ec6c047c382022b4400483f51c0e1aa46bf87c315ae17dc305888e8f870fd400c887f1152138c7f985d7107a314c02d88a28e870fd400481011976113c00f80130e861f0a3c0c05b189d1d0e1fa8009020232ec227801f002617742e9899f0439177600486ef0d46113c00f8af715e90db6227836d034a0f5e08083f3003e202a1b6c9b115f505ee45881f70012255c374895b0cea0c9433581150e4a085c2ee893b07f6007c00983f9112e086410a82a30cca31f475d85b90d1223b452a82c907460db411282450e821d0c3b58ec50f023c641eb817b22da21ea57dc00912ae1ba44ad8af9889e007c57bcadb04d92ba61fd83f503f207ec46b89450cca169256dc44f003e342434d827095a30fec1fa8ada936326c400f801315a22b7410c8ae78bb2254a56ec5cb12a52b460d2810107f60fd456b8ad115b7195c2d24ad7889e007c4cf920095a326c44a288b1089e007c46b86511cc607fc3ad87cb04da23844a68a4f8ade16124d8c101089e007c32a8fd10d85217e1fa8e0690b30fec1fa85a50ba649720d2c1150202002442d89b1034a219442c86f10dd6219c434885d8caa448a42cc1a510ca218442ac4e3003a004c41cc4d5019506964d8811510b6040400483250dde1bcc374886710c221a41f991231cee0d7432f866110aa217442c81a51072293c2b6852f0a763ddc42f4a4f90c2075c40a49b1822a216c00480191362293c43286f30dd2218443491191cee026a527c11510b626c4080800907f60fe43398a4f10c21bac43188691547085c7c78a42949f045442d89b10026007428c84e3019526c6004844d088e14a4433852b0dde135443242eb92a225543708952822b04545518a4f020200241fa83f31976254a08ac9b102ce293c4188aa31362293c0808009089e11341fa8013003a07140ea8ff70196032482a832d05d6045443188e910ee04746808cf70d56254c24c83f295771b9c4a84115876a04541f54aa3889e007c6988aa3133a26c2551c44f003e0f2a54dc0090026007406480d103b2137436a49b1889e007c1368a4f13620ac441844cd803e) (ReplayFast.packedGroup 6 0x35c2cd89ff0edd068e09b80090de203cc0b1835f025e0dd437781c310f2068c26683a7018a131446a83c7125a0c6490888eb01b61d5c76387290a5e0612266c1a306ea04dc009801d01a22484108850d11d60e8c50b40f381e6137427184e507362422079c13700120fec00983f9003a415406584d509b2130c395848310923c6c4938ebb0b820c8c0d4888d0ce203644718935044a03cc16483a31cf10f1e1ba81370026007446a80c9063248443ab876b0b3621e40e1c3c703863b5a218c3c71cd50e6e0808009090624642e582f387fe24ca0d2c94107fe247a0bdc72b1206240437188f6822b15e447e41018a360404227801f022a0bcc1384115873600240bd8115034a03542ec8a990b82175c1fa801300320fdc4ad8913129a1bac49d84e3099201cc03e8c4f125d0e6e004817b022a0e6c2c0411582f60454004890312021b8c1cd88f682f706940bd8137022a0404004844d088e0fec1fa83f9003a0fdc26684311202146c32d8ebb0266236c1cd88f70a52142c3a18cff11fa04742eb85c110da23c447d80c3156d146e0d2817b026e1426009801d01a2137406444cd834a05ec09b8101002619543488a911db21b0a218c1a502f604dc0808009089a111c1fa8013003200741fb839b0a52120c2ec85c10bae133403980cb098610c4428892f1226225c3c0894c899b05ec09b844d088e14a40d2810100120fd41fb84dd09a210c44978923122624ec4a684170a1237e2241c9530de224da218c6f10e86249c484841712690e6e0d2817b026e215210ac4310fc1069608a8009089e007c0d2821511fe240437089030736120634d8d0904d90e6e0bd8137022a085400481a5120223fc37688f70dc2240c097810107ea381c35486a50d560e6c1ebcae110d90e6e46d8137089a111c1fa811d069233fc3b8852b0e4e05340d0836389ae210a10ac17b026e00240d28163076205ec09b8009034a058c1af812f022a08441ce817b026e00240d2816306be04bc8b683f506c61bbc475821510f10d8e1fa88ed042a21ea108c3fb07f208441738eba825f113400e8133112204ba1afcaf50dde1ba44ad41a5834a0d7c1b1437383ae208a1b1c17b026e004c00e80d109320d8a1b6c6750d22085c63e436382f604dc009801d01a2197c08a810100121b0c1d886910862120c47b421586c61ed20d2c17b026e04540048013003a23fc10a81a50a3203441afc1010baa0bce3308697071a1b120d2c00902f6045447f82150202113c00f81a51fa245ba0d2c44f003e3f44080817b026e004c00e81a50d85085609b8013003a10c449c86750d22166410b8c7d0cbe069633080d082f70454004844f088e0fec1fa801f07f206941b6821505e60d7c0bd83730a3e148421886750d220f5c49c8599042e44647c78c7d099a09641cd43d7801204540d2836d042a0bcc1af817b06e6147c21886910cea14840fb850507f60fe419286f3126e246410b86451f1e3b8429186230d010dce0fb81630a36497439285cf0b8a29541eb87cd0f7a1bfc3f9848111aa0dcc4ab44818dde448446b43d787ae1bbc49189450ade19142c243d79286255c3248a4e87372b7c8828fb682f70e6c179801f002605ec3328218873704041fa800906be06941b6821507ae381c179820f15f61bbc1cd894282f704041fa800906be04540d2836d042a0f5c3928e0705e607dc1fd83f914fa0c8424085b902f6295437786a5044a2bd44578ebb054623ac12287410ed639ba240c01f002608621afc2f3003e004c240912d06be08541b681a5020200242bd851f148615e22bdc2f3082a002410a80d505e6113c1fd83f90cb63aec3eb4481842a002422783fb003e0fe42ec857b01aa120432d87c689031054179435f85e60d7c20ac01f002629a410e435f834a0bcc227841485e70db40d282f306be05cc900435f85e608541b681a502020024227801f06be1bbc37483d715ee256a1ebc0090a3e0e5c240435f85e608541b681a5020200241eb835f0a3e12063308ee708610f5e227801f133d0d7e00483f5022a1c9410a8163034a113c00f883303a22b7c15a826c85e704041fa83d705e61204703835f12ae0e6e2fb88ae86bf0bcc1eb8577090206941b68009042a058c28d8669022a0fec1fc86ef0dd2235c4ad8ebb11da0d7c1cd83f51aea07fc458448185e608541b681a50012147c24085a7926e166637989508903002410a82f3034a0db428f84310cea14841eb83fb07f2085c7c784810de623542cc81ff115d1666218844707ea35d41e8835f1a3e23ac88282108903002421888cf1272085c33a869118fa18fc18c86810fe63b2473188a8886310c449e86e9127110c637986eb12b10bce10a836d034a040400484310a3e0bcc2408a430af6176444686eb113115ee0808481148606941b6851f042a00242bcc9550dd624da240c67306da06941fd83f507f205b459b8f8e85e710c40d2836d0a3e0f5c2bb8215020200241fa82f30c162dda179c6550ce60fec1fa83f91f1e31f4521869705e607f46ba835f11c61bac477443187ae0854004843111ae0c643288ae7112e07f44a985c1129a08942b785850f9a1bfc3a382d5079e0912218c431001204041fa8e070d560f5c2fb836d034a22741fa81fd02e635d2218c3d70c92085400486f106da14140d2843111a624dc264851b1256)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x354009801d1202084410684e100fa074c065407d801205ec36682eb0ae20354480807d05aa0e441508f1485ab00240bd86cd05d60354480807d065a11ec2b8820d0422113422380190a5615b4263854b07720fc415e8096841b084449180d5120201f4196800902f61b3417582170ae204041fd83f50032007454583ff128a1994041911f058e07640288a1307da0c4c359838504190b1e009801d019508460bd80d51202002436682eb04220a8615e883484231b34004817b05d6085c06a890100fa199c0418571065a08441f84083889e113418683b50105086e1dc90da8423076c41a407d82f6255c06a890100121b3417588d7063e191c03e85c5129a173c4a292510fe21fcc3e78ec912fa2314604835d05ad01f644b807d124605ec46b80090d9a15c410884d3112e25144ab831f0bca494447087f9118a1d144f988b0842301f4491817b12ae235c323831f058e002436682eb0ae216e42e6894d1516089433684d7097e1a04428892f0fe2036420b87cf1d8a1b442d7407d82f6255c46b8647063e035448080090d9a0bac2b881010436253434087f10f9e0a8444b822505aa17345458211085601f441a85af066e07642d9861711890b5644b8957063e191c34087f31d9225142f281fd09c20b8c42842a1801205ec36682eb0202173c2ed894507fe2a2a10dc17b00121b3417581010b72086a124c1db07e1086e4a283ff0b86244a108c17b12ae191c17687f90e8a0c7c89781f9116105ee366800902f6084410d824909aa0b2c15042498012084410d84d5123e040446984c909be138c495890f109a069418e85d30b76224c4a4805b082e150210dc9530dc624da108c5d70b9608444a286cd02021134009801907ee244c1ff8923043617042ec84dd098624ec4a6889700e601f449785430a62105c62e42118b96085c0bd86cd00121b8c108893309aa0a8427184d5048b004c00e80ce8423175c00486e30d9a19b4226801300320fdc10882450436246426e84c31092176449385430b82223403980d9126a016c1938417044a46f45898c5d0fa61b4c39a421b842e05ec36684d50542138c26a88cd043607f4124421b89aa132448b85cb043609262ec88888437211c00f801300320fdc11e805b043601cc61a84170b822472122c90909aa2412108c0090dc6085c0bd83390d9a040423e83ff121217042ec890d110e0a8446582110992241a108c1fd0636089400486e302020ffc48486490d1611c412486ff0e8e084416a8245108a0d7414e89ee854319cc227844d00260074271865b18fa1a841da911f019509262b7866d0fa618944be82c7059222e446588dd05660e148274211863a04041ff86ff2432228a0bdc6cd01aa0404004817b09aa23f447985cb09be23e4079c3ff11e103560808009079203cc36686e502f60d7c06a84df09aa172c0d1c91302c7248c1ff894481e703cc4ad80090346058c1e48957064a08444a28249148e131c49786430cd645b41e0887b11da0e9c16480db0ec2002439283190bb629f2124c95702020ffc49192510fe21ff4759916d10f60f044768249097e24ba124c66b01b646fc110c00907f60fdc11085b714aa089c20b8a87095e14bc7604211849200241e481a301e6256c39285b914aa058c4ab832504220bdc53e8319148e0f1468486df22da1a6c297853b10f623b449783a70592105c06d8a18849300241e481a301e6256c392895704220bdc53e8319148e040454388b105420c941fb8321049225ec217842b03ee2ba430d8db286430c943a087470ed61ff434083fb07f2187c31f8e6f1d7623b218cc225044629544708a8685ef00242e787248423068c00483c90b9a1c920d1c0f315ba03cc0808009128a068c1088482834703cc4a28101034624ec108c4df12260ffc26a8922834703cc4ad85c1129a251408083fb07f217642eb889712260ffc49184dd0cb2214475d81ad11da089433783a305921374428832300b6130c49780d91cf203da079c00907f60fdc37880f30346084417b88610e56120c7338d090b9624d434d89330bb2238c4468365064208942eb890907361374424805b13f2031c46742f78422068c08084d505ee0c6426f88e1078e13241e28d0922da1b7c344869b0a5e138c2ec837503520e9c2668889123a211c48b84ad11bd13361ff888f127e212c49488e5095b0c8411280d9082e0b2450c4375910e24144858845120e23744868321044a192c06c867108e20b241d18e7a86330bdc08081a506310bde00483c907f60fe42e986570b76138c2e580d5123e224c426894909923aec190866f044a24ac474847101b20b241d182f70f5a12b420b87628423068c004810104220dd426a916d01aa137c2e583c6868f22ec444891d108e245c46f82a10cde016c06c8346878f24544a383ff12490dd600486f107ee1cac24188bd0186249c2ec8009090622341908223054217042e585d7126a24cc484839b082e13742d688490fa61d1c90a43478592275218cc4df121d084600c809a8387172c26a88ab07fe22920d4c87507fe21ba0d1c0090dde00641af8ae3034623ac34d8d090135068e1a185d4830b088400483fb07ee16dc52a8227150e3b0429781850e5a0d1a079c0090de21bbc009801d026e0dd4079816306be04bc0d180c9109e084419181a911d6070c57188788387) (ReplayFast.packedGroup 6 0x8360d2810083930bcc48c418d89ca030c19c84d901ce01f40c2895507760fb4009801d031a234c1c880ca831b0b4c122418581860ce406180e708f62a920bdca2b1079053615e881881e7088c11288be818701f406a810107f60fe448180c3119203cc47e85cb0b82083447c88fb10860c740a683ff11e6196475d85d911b622141b482251419053606a80f311fa08340618013003a23c426c80ce81e7035403e890307f20fdc079814d11ea12f418586de829b0354570817b01aa23fc00480e700fa240c06188c90c9a1c9418f86ed11ee03cc76388db06d20534523810110da135c47983ff11f216e452a84170fda1d7c340417b80120354073807d1206030c464864d11fe0c7c37688f701e63b1c46d8369029a415c47984990ad90536263856d11ea141426988f305ae12143d1875c81e7035400488ff0dda23dc06188c90c9a01f4481852f0a7614fc47a886d01b6053446d836901e6210c0bd8a47031a1fac0c2418d81aa23fc18f86fb0f51061626988f282f7035447f831f029a236c0bd87ad0ff644820bdc0d511fe036c335807d120608845b9414d81aa01f41e0890281e7035403e8903001223fc37688f70a7623d429f886d01b614bc06188c9063e135c3d388f2818701f406a89030cea00241fd83f9059603cc47f86410dda23dc0bd885b030a31f475d868911b6292c06188f5031a14bc29f886d029a0d2406d81a10ede210c3d584d70fd623ca0c6c0d501e60f5c1fc83fb00fa035448181851d76039c07988ff0c82002437688f702f6216c226844702f205340d0884309ae14ac2b640c387f20fec03e80d51206061475d80f311fe190400486ed11ee05ec42d83f70186132c436814d0342210a0c2c0d501ce03cc47f864100121bb447b817b10b601f44818101089a111c31486670cca10c4479852b11f221b428683ff148e131c2b688f50a5e12aa0bdc0d5001201f448180c711e605ec52384c711ea0614314843110da036c06a88ff00121c9403e89030bb629f419487a70a5e1b620c2c8ff148e131c47a866b0e4a0b2c33a83fb07f231f475d868911b60b242e885db0b8623e453e8a550ade0ca43f491e882f7035406388f301aa01f4481810107f60fe41ff88f90cca3aec46d817b017e210a0bdc0090e4a173c53e831901aa23fc194866b16e60f5a079c0d502f623f408085cb0bae031c07988f882f7035447e85d711e2109c06a885b01ce04042268447002600642e5820d0bb223e4421888500e60ffc02d88f309aa23dc294850b035630aa073c07d01aa113422383f702f60634481818511ee23f42e088fb041a210c073885b03c214a428580c311ea17642eb843d110a23c402d8a2681cf03540c6817b11fa172c47c810101ce031c0e440f381e623ca073c0d502f6063447e820d033e039a106c5cb11f2040426e88f307fe139447840e7919223f42e588f90202210c07381c991e60ffc2eb88f081cf172c47c84d90bb223c4442805b01cd061606a818d030a063406a817b09aa0dcc163418d82f606340e9801d09aa004c0ec80ca831b05ec03e844d07f20fdc0c6830b06060eec1dc83b501060f7449e88ef10fa151c32d84bd11b224c41b48e98831b06340bd833907d607240bd818d11ce172c50d807d089e1134223801f04e207041c3820d082a14a4434893d116623644a3850b03fe0daa0e4c18d02f60ce41f5844f003e09c41c3844f003e0f2c54d418d839201f41a9895507be05ec19c80130032007436d86df031a0a3c761418d889a063490f41c980fa0d4c1e0895482f7002415082c305aa05ec376807d0392265216ac2bd03b61b52161c0d515c203540bd80090dda23dc161807d01aa0bac48142a1801205ec376807d01aa0a8448188f705aa0bae2b48ec685ab00240bd86ed01aa0a8447b82d5038e208a16ac0d5054200240bd86ed11ee0b0e0cf814d030b0744411414d81aa21b446d868d00121bb447b885b14960d2408e876f0ee21c9c0a6850d11e60d8c1d682c900fa035448180d7030a1d92150c00902f61bb40cf807d003e004c00c801d039a04dc0e4857123f60eec0e289f511520dec10688e30d1a0a8417741c980121bb40e6819f0392076c0ec8817106e204c161820d10410b0e06b868d06de060c150c52f1b3d07360e681d303b620520e6c01f0026006400e8861039e47ea0e0c3b5065a0e141f5417b80fa0354227801f11fe25641dd817b065a07041e583ea8383035447f800904960b0c36a417b91aa035447f817b06f207320bdc0d511fe2354161817b038227ec42741cd90ca073c41941c19272035447f807d12b2067c0e081cd10f22194285820d145e23aa106c44f003e12020bdc0d511fe01f44ac844f003e1d5c3b5817b109e07040e6887910ca166c24088ea82f701f44ac83f702f6035c06c8879018624b20bdc0d511fe23540cf8833039e1f9c432407d81aa0024366817b0ae20bac03e86e111fe083415082c383b620ca150c0090dc2092c2ea83b5002600741f783f1070e3f1a106c17b01aa002403e86e111fe1b341758571089e007c196820d08f60844139424b857a20ca108c32d076a092a106c32d00121b84227801f033e07240ec81d310f2213c43280d7041a23ac1da838505860faa106c68b06de0d2408e81830ee214dc393892d029a143425f892080fb00240bd86cd0ae2)) (q (ReplayFast.packedGroup 6 0xe8c47741bb87f60fd430285a4810b02141508823037620aa189c5a711f90a860418655054220aa171c661103d0ae604288228543021441180830dd620c40ecc36d106d06ee3798832829b23d42988902818b0c7444c408583b20b8c18d832d07d60764041831b065a0a8441b82e3029a209c06282b9037620542238013010a11341fc83f706160ee419d90db03be205c25e8519062620a218dc2b903762672171c89f01050ae604181d9089e007c106c38907dd076614e808304ae076432f8a91106e083441882b90106076400480130376007c00e86e71066137489689ec841b0834415428f957624da125c655152108360a688270376020c22784470a320ec41c9920d202e0fca0ddc083037608347d8861b10610836106882a837706ec041839507dd091e1ca844f089a111c1fd830d076a0ee481b9294841b083434181bb01060e540ec852102ee0e54226800907de2a3c373833904962542106c083072a053441b8691147e209a0ecc14d104d074e32f8a90839b10ac63241bb8376074c0418395026e05342268827039a205c51f80c70d2e1a4440f8821106e151c40d853506ce37c20a6c083029a20dc418847d06a620ac080832101060fec1fa835f10660ca4147865d0c0a16942e685b903ee2094417820d044a1fc43fc87cf0e8a091c215805b0b5e204c30b833703b211ec40e428f88fa0d4c4158101105a0614147881d05c625f42e1882e85c70a3c40e847d06be20cc190882d0fa61d1c4f9881a851f11f41af88330642191411e808305660edc51b828f103e0c6c40982e31db637ba1afc1010b96137c0c243538202002437388331062172c2eb8184864311f440c88310b9e04042ed8184863b0c7429a886a863b14bc298830f11150c6e40c881f03fa20b218cc3fb07f20b2c8af43138a6e1782117c3fb07ee08ba187c3f907ee039425e42f786560c8c47f42f39012025a177c3bd0d410bb617f830e85d70fd41fb8d6f1ada10a46b540d581aa0144480407d80a201f44ad42d78a6624c216ac65710b10b0e2f79136855f00a48cb42a187761852147c3371425093e14c8a34848b0cac90b423b871a3ee2119c02d0805089e37183b281df06ec077421186723b32106c64505d90686119857282f7159472f415f80724af20a6c3bb1d6101463518050825f004486a40e789e6496206dc44b1be9030e6148ce280af067c02b4083906a0146004815f00a22be42b8405180a2138404180c301ce01f4009801d15f2036c1f785d50422093a06dc2bd106d020e02880c301ce01f44aa83bb0106234c108911f11d2218c09784e1109a036c8b6887681b7068408e89648107014404184e11099020e0a6807d12aa030c07383bb01b60fb41ae808281b705340618337065a213446991210fe63b244fd83771159014602880db029b057c4a840db818601f40af805112aa0eec07380d507f60fdc320890f01b60a740a683ed06ba05ec44983290d021fc43b5820d16422302106c8ad14560eac469821111d105ee06180e700fa255406a8641121e036c14e814d089e007c157826c829b0fec1fb8337158621348958223044a2304733894881b7030c03e89550776039c1f783f106ba0cdc196884d11a6020e122912080a3057c06180e700fa040410b8051066a0ae451e85c5055e0fc44ac894f118e0ee41da80830cd61904113887d11de173c1e3866711b20c7c5b9828e80a3057c06180e7041a014406d8895029a190476683ef062e0cdc196835d10760a8444040db81b624441948825057a3b341f78adb11460cb41ae88b91456232a06dc5b9077619d410b8101003e006406d8337099611ec766823b053a0af418a80dd1066190426b80f302f63acc2fe417b9dca10ac41488170fda209a06dc5b901b6213c193824b1d9a0fbc56d832d06ba230c21688d481b7004c00c80730c820ca406d828904460b0c76683ef065a05ec34087f31d920b540559169013614fc2b642d586ba27ec40f417b86ba0cb40bd884085870a7415e912b1025036e32080db053a0acc41f88bf044a44aa06dc3290c823b341f7832d06ba2b6c45a82a1107d0146106815f0186039c03e800912b22a2c44c86410652014446c80db118e0acc23d83ef066e0d7442982a18d0209163f98ec913f5036e03e820d0012057c545889900a223644ac83290c82030c0738223048a0cdc06d83ed06ba28ac45940db865219ac1dc83b510fa23bc265893105da036c8df87fc848b2264111885322560a7c459405180fa057c4ac8641042e030c073844f089a0cb4108866508f61a8404188c718fa0fc41118313053a01448958852841b085c0af80c301ce01f40808009041a25641e3894715162264320822108f6231c111824511b2199c26b808310a60fc414e912a848b07f4122828f89ae214a122ca1100b6281a110c94712b2226419b832d10a62364508805b03fa1fe42f2874511c22814463420d8442004c00c80c301ce057c106833700e6040412280ab143637ea122c3ef06ba08341968833103220b47bf881e84430d4c061420d88f63b3415e8833103220b440d881d0c8207ec1f3418d8c16223c44081ff10fd0616416882507fe209a0afc18500fa25540af83f907f6196475d85d482bf06140c6890f01ce030c19c807d12aa3b3433983bb07da0a7412b815f003e083456885d3239d) (ReplayFast.packedGroup 6 0x19c06b807d0cba06ec0048083042a0af4358406b860201aa033c0d700ce04cc04281d30cbe020c227844d003e022c0e881c707623fdc11d82708117035c03380091392085c04281d30cbe0fe428c80f90116135c25f82d708fa0fec2b680c10bca19dc470863d0d2e28ea060c44d0a9605e44e4821707ee1a8c04185c505760bdc055842f0856066c0cc8007246638746a48d031792087c35b813d02422a543838dda80cf022c0e9806703b2060a033c08b010a035c041806701820754078c0830026002410d82bd171202aa033c0f905ae02140e9865f01ae0fec00f801307f20464004821b042e18f434b8067109e03c42f2889511c2016c19388c30446101446a8219241903c604182bd042e0cd4125861d0d6e2abc1f740678012086c03386e7109228443f887cf01e20cd42e2824b126a25f445e40f194221fe43a285e5111a238445e89f31151019e041800904360af442988ef0656284416487f10ff61bf403388990442016c07881a7033e3bd2033c85301060af410b83350b8a253c12588c70c3a019c35b887d07720dfa125c0830026007423d8a37039e032210dc28f12a9022e16b80d701f2020c04586790cee0c0418685df0bca01a4131821b04923c6a10dc0830cee1794034867900b20bdc004408b81ae086c0458133842a0022045c21b03a6021432f83fb07f2092c31e869701ae020c22684470026007418c84c5018201a40ea83370a8604cc2f48627057a11ec04583108633074c009801900e6097c90682630106007406483951e25086e02c82d7010a074c07c80d70106113400c8519097e135c3fb907504c6060c2e2800905ee076c124821b0ad90bde18e831912b2213c496894b05ee036420b856f01ea1c5c3e78eb30b521b3c25743198c860c94374868112620c64429431d91fe23d442180d906563ba450842d7810a074c06b894305ae002218cc7fb01b21bf407a42d7928e020c22680190dd21b9c47c89331282076428c81db0ada0af43fb8ef521b508be117893d05ae21f2117c22f10e614c4438422f8a6a14dc49341a7927a214c0d3887c841b365c2148d8c83a7035c03e408581ae01f407c831301ae0f1c0428083089e007c0e9871f057a002437381c903b608320e9c6e90011060e2f4822f0bbd035e18e818301ae074c2f4808301aa0c641dd82b704910c7e4d08f3e863b035c0e981fe834f0cac0d3431981aa0cd42f44313834a03e2178c3fb07f20c720e9c18301ae03e412581d30349092e16685d48307035c33a81830d22092c18c82f90606095c14e82f111a60c7c18988fd07d60d744f143138306035c1e4824b04ae0c0c34880090dba0c4c1ea856916cd0bc606b895083ff1b54004418380a2060a0e0c2fd065e030a0c1c95301af19d4041821705e20eec15e89f5001201440ff824b10a2255c1a988d7065a070418c8ecd07d623b4344819f03b607140e7835d127621ec43380d7023a0d240c187710aa228521a9c2170496113c00f848105a6020c02888b10a9e0e7c76f889683ff0bc40288083057a0eec4fa831b116221444ab894514221fcc764835311ae07fc8e1435381060af4227801f038209c218dc44f003e446413642f1842e03e406a8a9103a6092c33080850e3e0c6c17888cd1236200445242f181f20c6c192863f07fe2784178431b8cc20c6c1ff88cd06e2229218dc2f106e222aa125c65d152108a610b824a81f3243c10b822901f20d4c18d824b8496035218dc0f9045223c4484831b12210d4e4788909122a1bac004422981f2020c11482b906a60eec4fa890f042e2a4432f865509dd0d4e11480f912120fec1fc8915121e085c00486e7122219cc32a833b8c7a1a5c2ea4323811608b215cc2b901050b8e158826c85730ac455240f981f2243a114c0511225061612b829d07e103e60c28887045224441948051122603e448586430d021fe43a28911110e242c45189f3117223842f24229910e020c10b83fb00260fe400c867309c61324028884500e6241c489832701b219c432a8a910c7a2454344869711ba0b241d781d911e208a415a88b91146088c3b68e6e845301444898673042e0fec1fc86550c7a1a5c46e861d0d6e228c15183611b4d0766041844700260af40ed83ef01560e540454185830a1764488418581060aec10b8051122603e4485818511e2076c19a83ef07e2187418686b6830b190c02889130012085c19286e90d0224543f98a911d9219844658e63114503e60418217088e197430281bb00122a4448a86e911e20af40ed8fb1195e08b2042c1851241020e418808503b203e44138831042e020c32f8a91057208a400441d989aa0d7a0c2c91107fe250a07cc47d02020b8c04281d909c603e40c241d985c6021419184c903b203e423e82b90202002441683c707fe1ba448841d9810a020c1fc83f70d223bf207cc2b9001203e441880830cba0762191c2e308fa20c4042835f09d50b8e15c808509be131c27082e306460c9442742e381060b8c19d865d10590cee15c883100120cec37485cd12850cee418821701062a442e6894685e3197433088d085c720c410b808305e220cc19d82e315210cee00482b90dd220da178c8330c9e0ae400486810fe61fec76486fd1cc6486c1e888a705e220f2190c41718b10c7616586610c790c6e3798008810b021400442a18752))) (q (q (ReplayFast.packedGroup 6 0x82078d1131c2903be0a0896481bf08f48f240d9869a0a6c13740d78b3a358206acbc120c9031e004804903de3abc12d87188163006c05892ba818b3e9c138403b801200ec757919f03de261c04786b500421a7c23c91ca818317bc4b740bfa12a283a049c62d0a05022e2ca8986810b06848014083801202cc3aa407d8bde09ca033c0a30125014601191608097198c239401f886e31ba00ec35102a604b4139401984fa35d2009c28312e10026080800901aa014400980090032255c26c80090095006600480191276004c33d8067003a176c26d889710a217344a28a310fe61fec76486fd003e031c43384c103560914497401f8012225c4a286430652235c0fe82d8803b19ec03e801980261354269806680270f24004808300320eec00e80130572007c0ed824907de0144458832d15860d744ab8edf11ad01f600481fe803f004c004801d03fd004e00c8083089e007c17183bb01063c844fa8012803b002404182bd00a200742e585d703450076004844f088e019c2e686130c390066004807c8027004c00e8f548013006418d8085017e022c00440bf817e0e5404181cf05720fba05fc0bf010a0c6c00c8013003a002410d84d909ca032a05fc0190bae030405f80850636020c22380130012085415e83228183030400c80bf010a0c6c0048215088a03c2060c0190bae02fc060813302410306042831b0436002205fc085063600640418009017e07542728214817f0024042831b0032004c00e80bf0436136406540bf8032021418d80bf03c2004c00e8aaf146e032205fc00901060714045c1150bae0852042c01d010a0064270801309a6032a042c31b0012006428f808303a2137c04580c7089a131c2b6854b01de02144e4852f072e0fcc27085db0b86186c06f920b01220c5c05f8da7018203cc06283d111fe210c47a86451dca03b43d340c587ee1f7c69940c19132031444a40bf913602fc0608899018b1ba444240c185460a7c45b40bf91fe0a8c44a408b80321384009801d09a6033a042c92512421ba44794073857a3c4a00cc08b00ce01cc271801d0032004c41c806680e7007403386550ce601cc63e869707ee03e406080191ede02140418013017e0664062811503aa071411784c30195031607c83f703323dbc00c808500ce020c2ec85cb0b8203140e2822f098606a41e385350391031606281e109a208ba062c19f010606fc18780c51092249c4718935111a24f402d83270ce2036407b82c9075e089473c40c587ee1554062814d0dd6214c498894f00b60c8205fc06701f2020c226867f0a8e130c0e281150b9602fa039c08501f2020c1fb80728117019c0258655010a03e404183f7152201ce051831e8033019c0258655010a03e4041801300320fdc0e781cb03a2002404585d30b9601cc08a831f1521022e0048085010607440dc81cb039e019c025865501f21134009801907ee022c039831f1522151c0cc822f098602fe0e480d70e3d022e00480670caa03e422685d9022a2a44181910f0a8a130c0d2404b81aa11340428083039e07140ed81d500ce19cc07c801907ee014403e893b10f60eec4f382cb058e130c025892f0a8a14cc0cc408580ce020c028808500fa035410882bd12a502160338083089e007c04283390461021608c80670caa113c223808b010a1a44114860f0376148436140858116019c0428009002600640b185d900e6019c004808b02c617642e080be82c7061403340bf8116007c08c8013043203e40338655010a19cc04183fb07f2178c10b863d0d2e02fc38f81830542070c264851f0ada14bc266891b11120d1c0fd82a3056a0baa05fc0670116007c08c801304320fdc07c844d09aa031c2618543031a0664236820c81170464042800900ce172c05f8163022a135404541638caa2a444d68a42817f19cc1cb89b305a9022e00481150a3e004c00e83f310ae033a042c0bf00ce113c22380850caa195c309408582c602fc033833f023203e4227844709c61344042808b089a0fdc1ca8a9107da480c1f78543048e08bc0548199833210a42178c5c8333073470f4163817e019c26e80090232035432a84e3135a2a440c185cb022902fe03384dd0232069c05f81bb033102fe03384dd00a219cc07c83fb07f2022c05f863d05aa19540b141bb80ce19cc07c80d504520bc416a81a4834f019c26e8051023203e431c862903322a440b180bf05a9066603384e309ba046405f82d5030701f400480f901060f1c0e486eb034a1c7c1ca918c823304640c14185822a135418941838a12019a099c5f500121134009825701161f545b3927316a60f5442d81391e6a2cea090c6730caa0fec1fc833a8233019c041844f003e0ccc08c823101a90466033867305960fec1fc865b0675035e37583c681831fbc0338883139d021630985cb0c21019e06b80830032002404289c90436076c03382b7135e0cd412483b90135019e06b8009010a272410d808303b6022c03380090436020c4e481db00fa0fdc61480c10bf2030a060c65d07f60fd400f801307261adc38e408b85f20c0c0c2408580ce035c03e865d003e18140dd85cf010a473c1f9408580ce035c03e865d0c0a113c0dd80850b9e022c77086970fad022e03e851f0a32085c07c808307f6004c1fc801907ee3e3c8ec863b00e6075c833822c810b) (ReplayFast.packedGroup 6 0x376a0d2d28d17b105d62b6816b9bd6028a0a1c45b0d8205d407381330c19028e1f781a51579022605089da80cf028c04481431c0a07f43e2816b1a1636f45f48be708b600b44e08df1079e09ec09f80810e261d4c0e98d9323d6019c632414381121f1405183610146050c6f881d7079e09ec23191c722c21c4c3a982ab0512119c68c8e31027e014c553902b1449050e4e08089811244d481a821508921144175408981460b8c7028d0b0286022466541439c7607746f881430d5a00b40fe85ef1b7a0f3c13d80810e261c443a987791d220a3c1c1851506860b4c23e919f1b26042c8ca91eb04e6319414482a71901077671d897f199605040fe8dbd03ba364c13b8165141507764bf8ccb028225b45f48be703b90b8e051834705c60d8623389a719b50b8e6f880790bc2075c13d807f0e1a1e548e3846705c5075e23381d6868f028c4bf834708ce336a1a3c0a304ca119c01684631ca23464718855b0282014c2f780d9203e1b7c351816506c20d1c51c42e39ca2156c237842f017a31c2132c4671c2d075e0fe8dcc820f3c3c40740a388da028a06dc3d91541028e05184651c12041c0eb8d9701b6022466742138ee60df206dcddb04ea0f3c5fa8bf1053a0d8c1328c69048240cc7b582131c461c4c2a680530ea60a9414484391dba40ac63785b11dee12cc06d903884cb2fd45f88066842701e413a829d00b209048198f6b1c461c4c0298753054a0a24171902b23922a9c5108d0e83af028c23281071bb638240eb8ccf04f60d8c22d87c503a5041e23289c106d2119405181071b2e382471f8213017a31a2109c97f199e09dc01682411ed61c4c387873f1e3e0594085821308fa3dec066806105a645e2109c2771ed61c44748821324aa143a083c46513820da42328e09020e38fa0eec03f1d5e07bc2f99265011e008405a91ca820f25fc66785952352441c351802d203e050481a8d0e814711940fe8dc080cf028c6408167020e09944e281dd00cd022604f808886ef1b7c760923c86eb117c2f781a70c22082434b8eea86e72bc46cf8abc865b1ab4196437193ba3a4c0ed436386c638fa1b7ca63149a29e2179c2f306de1bcc3758afe86df0bcc56486e715890bde21c82f706310db634b838d0d8d0dae2338c5486d338fc2a88e4486cf0bdc930842486c73a347224361940629021a3c4c909be107a194c4b106510cce9468e28851f09ec1474013853a004a0ecc45b03b1031e09680c6807726b401d41c1866607020b4c973068d038600780e0811305a4044420f821e083a025c6790095031622880c486bf13e425d41bf88b606fa0f8c58d03e1018e24c806286a7116c81b434d807e0e621a4c455091d0d1e0b984a4867f09ec3df433b86d22792004c9ad00110ce621a8420865b052c80f432b8fd627a43d7432983223fd2192cd4f1a91038623b80e0863f15b406b89be81c3038425e431d861a18c47d4919e81af035c18e831f1f1a3552191c5e715d90c8627c8a4481af035c89d8d5a863f15642a88d52863b15842ce85551ab90c6e5788aef0dca2af218cd071218e0c5218bc02d203d0c4e0168f088623127c066430f8c12311457986e5157d0bde33c928085e3014c1788b268547376c7ae82a319910bce5788aed0dd22af206bc55701ad0bc6260842485d7183c775928e85c7014c88e903b01550b662c58fec85af25a404a42498aba0922118c03304610b561e6929c859315dc67942c78056300c103847d1f310b0e13d8e8c82a30a0413b8da6825f0504296408988be04bc0a88088825f117c09742bb86b23c0a15cc55925350ade27b80f2856b042c10f42a3828631fa0b5cccb02d6116c79a801103b10a862ca821f843e006c5a7429fa3ee458469f428f82964752141c0491fe64a0c7ce42639f3a479212dc3d50abe06ca128cb4721fa2592068d1310fa20d3c27e849f01a1092e1ea855f157909260a391f70e261c44123c7531e8609161ea8f7c84770b948c9423585a60e0a068c62d05ce140c059815901a108c605980208127045404986c6845f376c0d28f9f1a6508b60bb80d08453059c085804308aa128c248856b22ba060c8b3422184f608d210fc2e502ca453a107c441093a3d1410f8f25041e06aa10fc49d021e033210ec45b2499086e27991ca8433059406642158a0240d2108c00f22f9073e2f681ce83e317ac0f8420d8b1610220ffd0bd04d22e5205fc25104c202fa0fec0a720060a4c4f541fb814e2f2a081c1170206344a0edc14b1b11044e22b8593160a2f142044019822641da009c013003107662f791fd0181075e04f8ea283ab15746a741d383de0302097c5ef025e25ba0e8c1ef018a03ca0e7c4fb01e5073601f81ef233e3abc10e83bd04320cbc10f804f0299072e30d81c988b64a1c0e3d0ef01ed070e27b81c2838b13dc07b41c382c20b0a0d2c1a51b860f446d341bf8d76125a048c351237609c40488afc837705e45ca41b980920bca0d5c00f21c906a60a489b8834f117c94341a5879a366a0d1c1491a2e02ba0ccc56d137d063608a8502801300242ba41858012180a0c1c00909e9038e00480e281c30024070416380121ad20a9c0091acd05360048718826700242c3412d80124a62090c009213904660048f3c822b00243494101801242ca07cc0091d0503de0048e8881e7002422940218012)) (q (ReplayFast.packedGroup 6 0xd2621a89b5086a11541a48101081645d4007835f1fb90c5e142922521d5091e33c82468087010c8b3858f09821032089c1130b560c5c089833b88ce36c218bc1131eb60bae2328bd4841b115c2f6904b0419044e089928b05d6044c2338f5b25610c4660a80571815044e233811284db07d4136411385d60d3c08985a31eb63f4a089c33b02260c440128147062e3d6c191c4651cb50c467ad84651ac9044e08985a30645044e18890ff0e223a442ae928d04ae3d6c23281131cb10d3e231908b05d60cec6a7846303aa095c1a78e3508c600940a383171c710d3e23181a521fe1c4474881138c3610fc00c8112868f0a4c864433b9fd2118c05384651da238c2191d00d19b90c5e2ad86a9203d0c468948d68861b014c25c84b505ad0b0630d82c0860315a477c42eb88ce118c6ff82e3a16a471a16dd1f9236108465dd84fd012107fe024819703fe08c205dc0bb04210b2613d8a80858f1aa401582851e8d0a9e9678712851f0fcc1a786c284e70f8c1ee831484cb097c5a5424d85ce0c42125c02b244505ae0b58dc283930a140e49148848f19dc211403585ca012401a81ef05b6008412690d0842b4a345d9420b88ce37fa0b5c1d902d6001c70541f9a1c649142df8f4c82d705ac0ecc465028505ae0b58e4a82eb0f34390416ba1960c1c0ba8cd118d604243898f2b02d6440a069c0eb01a5074e01291a682eb40440ba41c9801639c20bacefb1e0a3e2c06b816b0ada2a5a070c01b01c105ae13c827f1939050e72384671cb5036e2198c6e803317ac2f68018815319dc33985de814748a4025408d86722efc858406b953e1b8454e40678cc20db2025c06701b6012c022806b1aaa36f41ea808d02860fbc0e48df108be074c54282751b2502366aa80d702e901ae0228df30416011402580670ada15840b540458096036c03380451aaa332c6de806b138237c419f823d1aaa36f41ea83ef137a48ec055406b81b6011466580671aaa012c6de83d51c8a381406b856d1c76028c1b98abd028e450c3688a390e220e541c883871e862bbc5588ab5067606da022c467011a036c02581f9008a15840338e171b9a336c1ea806b1be20fbc0a2827b137a44cc05587130e220124123406b8096019c035408d81b6012c0fc846708c6158470b8dcd19b63464718813923121c4c388870d0ea63d0c3ca846f00a60914217827718e2406c6d0404580ce012c2b681f901b60114233856119b639440a3827301450116033804b03f2036c233856d0ac201146e68c051ca2092c23189db13ae38c402980ab0912026c14d8c32809702a46f980a908b6036c033804b1aaa332c10a8df107a20764046854d17a502360468e0483b3036c0258ccb1c0a019c6aa82151be2051489987111e861c4c39f83d11c8a02a422d8265035e03ac7c181d303b215dc6c9801b03d2004414082c684cb05e4235880d1c3d012e06d81f901520a3c0258df104ca15841e884671be2336c046c02d028a01ec046871080970a7412b91fd2512087415385ed0bd6012c33b8f49083a118c5e841f981b6019c0fc42a7853a095c153428f81b6019c0fc8561042a37c41e8826508ce336c68c918908c61c447188f43253a05e44064215938202a20fcc4671ac902a606d806701ae15b40fc80a9042a37ac01c8df121aa0f4455e82b106e90856033856d01ae036c6aa8d43185a353c217843915a507e603380d701b607e410582151c0a38ec665802d028e0a3c6f886ad203d0a3e5f4829d04ae3a1a10ac20b03f20a7412b80db08ce0852139c1591471085670b8cdb1ca200b487e87111d2208543ff8df0842b3014743420b80ce036c0d941f980ce15b406b80db03f217840bb8a3883f3019c06d81b30ada035c1058e051c76332c0a3802d042a367c54b8a39072a0e4430683231562174c537877b03f2364a10ac215028e2af4372901e8417119c70b8cdb1ca200b4231814721fa38c438787110f123a441648233085e2e5c63841b39aca119c6aa40db836637cc06d41c989ee058a0a1c6c11556050c3398301061a19d41f88ac680d7082c10e84d513b21b0422d83d9054e01ac56340db88ca019c06d81b3039209cc236828f199d02367a1808c851f37041478d0f17ea2fc4171408d811a4a72171c3d5054e376c1f7827b15090a9e22d86c1043a05848fe860d01ce198c736428f8e123b548c4427388ca11b470441c9836637cc0d9846501b607244e08ddb08da0f442ac8ccf028a44cc3888f43253a05e40be86c91a1d072623281b3176e0a7412b81c88367036c2ac80670ada06cc05185a304e6036c23281b31bb611b42ac8e3f199e0524356831684e7036c23281b31bb6019c2b682730b46380c0a48cb51b121eec38a9069091635f20d9c46501b6019c2b681b304e60a3c367855906ee2bc2147c5591c7e37046f58ccf028e075c8a186a30e223d0c384825b1a1e05e49478c2e84e715646d68e0907aa1b3c1b941b380ce15b406d855908ca08543678e3f1c1206cc6f58cce83671b3c2ac802d028e28e40528c6921fe407c38886e51e8605640d9817d1a1d08561b98af107923bcc76089c7189a0b020eec43918dd075e01691a681b7019c23281d71be6356436781d71382323c6ed845b16d22d9c06d82810b3e348a0ebc56d01ae3564367837315e21b7c7638ef31d822ad45778365247a) (ReplayFast.packedGroup 6 0x9c424d8020807b00f4022c03b003e01147af91c6808b007c231820a807b1fbc01d401f80763e2c00f927b007642042318467003e00ec05280bd03aa353c6dc8e35007a0114662403d84fe00f2022c09d08b2012401b84431f0a01c4037905909ae173c4ed401f80764204022804d003e326a026c0bd007500f62ae803c803f007c01d80a5008a0baa00fc045053a17d401d804d01d2007c0b5846708ca3f4c79c8d6504fe092200fc03b086e2c9c00f804d0b8a16e48e240459ebe00ea01ec03b006e47dc0a38486807700ec01e836b007a119c232928b1eb631c201ec045007a02347e94045a1960114046d0b5007a118c86f803b08c6432c105403d811a00ec01e827f069e00ec231820b00760b8a046c09308c602347ba40d3813e43ca049d2290076118c105808da16a326c85a9129008902161e791ea808b471c01dc03b156606d40228467010a317a022c03b1566011201dc08d00764a2a046c467181e00ee0498df3011a011404980d31bd6353c23184671c562f640ea811300763632089c4631bc60f3413a8f6881a7269c049c08d02a62ae2046d28d011a17d43ea81c7012502fe8cf8eaf01ee0ef48204093a51a116c2f780928003090434e80d30001024e30985f106a502360a9808d08ce024c6f58cd6812702346f58153011a17bc06c898f017e054c022829d085e024a05fc5f50faa4a3483c81651fa615a4941827313a5024e05580be811b4a340468153008a119c0498cd71bda09d401d8d9c8127119c946808d008a044c01d845f005210bc4d3803912d63cd409b81311a7a15742f780930c661eda098c275216a458a089c053251a054c02285f50faa32cc13a8ca10b2a044a049c45f0bde42d40b180930c2502fe21c90b5031d023605f808d008a0a742178deb015642d40cc40bf80a602fc7a58f38817f0114046846700a6118c217846516fa3cb42ae87990f361d4c39b8131017e37c2098c3cd163902360a981310119054e0a987830242054c0228463085e119c715817b04f609dc6f18d8d05b649944ae8d0682f701140a9846708c610bc71585f50faa1be47b591550aee1c3423e879508ca38c40bd81a503aa11ba0d2d283034a064408582b50ad205946c681e1019a09041ee83e304e60e4c4ba81d98456283a0bdc15308ce118c7158f6b0e223a446f1814b1bba38e20a9c153008a17d43ea928d08ce076413d827702f611946f88da1249603dc2f9821a83b3119c0a98045085e3dac386879502f636a40bd842f22aa11f437c857700a6116c2b58aad220a11946f88d19027e07641e782c9051210e48158aa71439054e03c8045053a42d40a980ab085e06620a9c467216a054c02281e304ee458c0b2810b05ca3c7415a80cd0b7e0bc20f1c42f00521be47b591550aee1c4c23e873f08ca059408589cd019a3684169824122f23d5a0ccc439063d054e85a804508ce11946f88e5120b6052c3888e911bba396a042c08508ce011495840858332054c022803d010a109c7524085810a078c0948c72810b12d40298ea5010a10920dac5a302a5066679b8153808a3122098c09f12fe054c74a4045808a04c417540d181a20d448a84131808a118c23389f6822700fc757918f05c20532022c5a3008a095c08981210f064a340e54113807a011408981311936015c1ad92a6826304c46a78eb903f504c60988fe91ac504c61ad84671fd2325a089c03d216a118c7ba835b1571038e14990e703de3ab440640458b46011206ac0531d2a0c3416b841f084a068407140bfa16a378a022c113007a095c0f380bf218210bc231861b08ce06940fe80451a9e051c78590650f0611f42bb8198808b119c30d83fd01aa011419140d5885e119c0fe8463034a035205fc76703fa098430d846307fa02fc0228e2c817f186c23181b5085e0a4c801898f002e07d404d85b7032e066c84a8131017e1a1c399906484c307f4188861b08c606d44069277131e0efc21c83190d0e31bc17f82610bd212cc15d819c8623118c0da842f01ab186c149880d24ee263c0cb819b212a02fc3108c7920a603520f3c113007a4aac23383fd0c36079c15fc04519bd079e23190b51989066614992772006263c00d80170022183404d83e921c242520c7cc930331044e01e835b157200f41ad808d88ce2ce201ec1e7031e044c6218c3d011a00f415f408d831e079c2318c3f187a044c6219243031e079c2318c3f187a2c2c0898c4304ae30c4188808d188d0c460c781e7181a30f4089896718850afe2319007187d00ee01d8ea283cf063c19d81e72156079c0c78113057d079e18890f70622063c18b833908c6079a19cd28d062e095c1a4808d19350c5e2318339194e0c5c6b64311860e01040c781131ae20c446e3846320fe36d2188c18f02260d7c65542bf88c626a46da421582da491a0f3d0f51b6d078e1888c16831f168c089825706c2063a0bdc45b02f60d940e7819b0db5063e0f18463031e0b8c6ff8d4f00ae37f430d8c8d008a38020c7c4630ad6029c10a81e707ca05b40c741e7814e3f645e541e39c22078c6a080571c1e186c1b18463216a37e20f1c4631fd237e20c7c1e303ce063c73082be86cb15948cc4363808a384a1b0c11306c23f5c93d436182260d8419cc257251a0ce4893843518de128425985971f010d867ad8f3886bf0a141a7d10121d5)))) (q (q (q (ReplayFast.packedGroup 6 0x95c0e48111007a0ee480192770776005c23580f103c504460e4811100a64a3414e8257052607cc93b80f19e9603c406e41f387b242d40e0c46d072104460e4809d063e0a7412b82930b46067487f870f1e3e1e241608393036a122c80192770036005c00881f30c360d64213811108fa127c2468be304da15dc34b860c8223186c0f9801100360704088907905220d5c7d2822c8383004400d9195019607041c58fa486b3186c83291b30aee11f4306809b077e0fa422742c1852600a4215846b055e10ec22491b307b203ac11e857708fa122c80191950c360b04906860c83930c7c0e48711226617d42d18422863f168c18f83ab03960524210431f8296108407741c9813a3a4418f81c917be0f1c35780d70a250c7e2d1809d0bea108c094842708563a940ce826580ae086a0e4ce910bea168c21181fb0392083e23683b4839304a42d180570aa63f2c84982c91d6a0f1c1ff817d1c9e016c0e4809283f706cc02b8322813b02741b2831f216a07ea0f0c165131e07820d2c595039903c6132842906b2127c136409d88da0c7a041c08306f602940d24083834a02742fa845301e201dc3f780bd0f9207bc8088049041e00d4041817681e317d482187ef02261f240788376813b069423284530f923f9404e837722c21c4c3a9923b017a0b8c11e845905591196840837488c7005c03e445987aa0db2229c1a508a60a7400383750f9209fc808837688a7114c13b8077018e044a229c03106ed113e83c80ca87db17bc15b430b9bd60f1a17fc24107d903ce27d869901e5041e6c481070de9015617f830b00aa0bda226d0a9062d09b67c0826d0c7911262158402888f06a4098443d88d60eea10fc5770d460fd20e7c21f039e472a16cc49d05b110de7c086ca8863454c0494265891a0992068d1f901a110be140813f173910b637b813f2266381a031c0630d7e12640b98eef02162c7c8ae915b1ce506fe0df8e6c803b0d443c5801c885302cc1499277200620344c78333024e0044870442587b211ac1c9442387560ee402b83ba873302941cc8057063d10865ef83c6883f0eec20ec46b03c50b96052831f03f711ac0fd419d876a11ac19240e5864611ac10540dda51a49dc801880d187200441df819d05fe03740728f9b18de287c2de89d0846b09ec8da4013878e004c0a48e0704fa08d2009c3c71c0e0d8c00989f104820b9220ac36313e20d841208047040510261dd818906710fce020803900dd0d3681981d4846b3ecc35783cd05ca1f6c11e8cc1046a38ba172cfb3079a29b2168c3d5079a265a132c4b305a1097e1f9839283571aa44024051a2860142077c14701dd0326019807905ca097c13281ab0aee0324204834c881b1a3c1cd440ba3d6079a1f9c3f30649102609b847d17c5078613981e084b7096c1ad4405a0da0eb21fec7dd06b50fce0ea8ba314c10fbe1e383f307de0fe454443fb9d26264a1fcc6ab0d5e0db20c6c18d01e5096e09e90a90f66096a1fbd26d078d072e09e8147075104060ae83c681f317bc08080f919a500060138000808719e4021412d9346072a01ac12d0069028e29780a287eb117c935432989f20ca2168c4ff2349034693680d081630b4405843f182820b6a1f6c3cd04ea0a92151c7791f29007e00f82a2845f007c117429f803e0a7a1f3c01f0ed10f9600f929687bf007c5f943dd803e2c621ecc01f1c910f5e00f8b1a87a3007c5aa43cb803e2fb21e3c01f1bb50ef600f8b3a8777007c66743b9803e33321dbc01f178d0ed600f8d588767007c5fb43b1803e2fc21d7c01f17dd0eb600f8c108757007c64743a9803e31fa1d3c01f17e90e8e00f8be8873f007c5b4439b803e158a1ccc01f18cd0e5e00f8d948727007c7104391803e390a1c6c01f1c950e2600f8d56870f007c6df4385803e36b21bfc01f1b810dee00f8dba86f3007c5cd4377803e33221bac01f1c790dce00f8be086db007c720436b803e38ea1b4c01f19950d9600f8c6486c7007c6284361803e37da1afc01f1c090d6e00f8e0a869f007c69f4349803e2ed219dc01f176d0ce600f8e088647007c722431f803e31a218cc01f1c7d0c5e00f8e4c8623007c6de42f1803e34ca175c01f1ab50b8e00f8d5285b7007c67e42c9803e343a15fc01f19e10aee00f8b5284c3007c6854249803e3442123c01f1a0508ae00f8cf48437007c711420b803e387a0fdc01f18b1079e00f8d8683c7007c65e41d5803e38720e3c01f1b6506d600f8bc8834b007c6314199803e31aa0c7c01f188105ee00f8d9282a7007c6b74131803e3662089c01f1b2103a600f8c9c8127007c6cb408d803e2dfa038c01f170101be00f8cb4808b007c654403d803e2cf201dc01f017a34ca00fc03b003e00f4233806f011a012405e844500e2011407491430e223a440878ff301262c9c7af85c50b92012c2b68e5b173e13ba049c08d012600ec8a9807108c6119c6c6827701d201241248e3881d3119c01e846300761114024806f003e38ac7a58b27248a17140258e568127118c01d80a508ce309c6dc4071807602f4024846700e2353a046c467007a007c01d8445011a34345938f5f248a171415f408d88c600ec2339043198901be01e85f50faa01bc01e85f50faa32343be407188ca2df2037c03b088a01241238b270b6231bc25981330bde40e42e29244809b) (ReplayFast.packedGroup 6 0x41bc00d80b500ea0cec034810f019a0b9c03ecf8100fd01a6821803700ea01bc05e834f1e660b6c09c803b067641bc05a80ad00360124019811901fa01641e3827b079a01f404180b1019a03ac0868ceb012e01a405d89f104961c447a181bb035d02ee1e382db00de0cec06380bb1c0e10b42bb8a22816300dc05e834f078e0f34821806f04f604e419d80490066046416980b113e2031c17482e1085a3e040a6871305463d42058c037017a0d3c1e383cd208601bc13d813904961c4c3bc838306fa1a8c1a18a0904e101f613d833b009200cc08c81f3229101d683780ad00363ccc0248033023203f401d9043017a01643f780750106043c06682d300fa0eac01e83a90396031c2f780e900fe0f1c13a83cd0162084c091407f85ba4aea03ec075021e033402c80830fde41bc00d8f33009200cc08c80fd00fe01f416e8105005a1fbc0248033017a0494128410587a217bc95d407d80ea0164041807f005a043c06682d30fde41bc056801b1e660124019811901fa00ec1e3827b01021c2c73a8105079a47fc1a181d107a201f20e8c05900ea020c1e3803b00fe41bc00d87ef0066012413d802d010204963858e75009b17bc02641058fde01240198119017a0e7c4b2812301630d0c03ec26d00f901d63f7906f015a006c79980490066046407e9043017a01d41cf83ab12ca031c0588493078e0f9c841870b1cea048c1a1821f00f901d63f780bd20863ccc83780ad0242006c03a803d06d20ea40828e750e5e02c41e383e702fa410c08fc2b90d7902c62f792a1016104160be85ef024a0d0c13840758fde00ec0248f3320de02b401680751c4e0f4406382bf04ee385438982490ea6372a03ac7ef00663ccc8378121003609848c4870b1cea04e42f78049009900ee052803b2086011401b8385020a0f1c1bc87ef018e054c0e8870b1cea047c18880750e261cfc0a8810f009200cc01081e9014a054c8218045006e0e1401690a280eb02b405980750455047e82180a5008a00dc1c2803b020a0f1c1bc87ef018e054c0e8870b1cea00cc0a28257017a04840ff822b02ee043c94180cb015a047c0f9c179025709b45ca4105806e02941c287ef0bde03641bc825705060294095837e81df08c40878ff32142465203fc0bd01de0f9495f83c6806f3af47ff81f5020a00dc05280bd2102110c207857704de124c0a9839701d2051c13f807f0e263cac0f9426f888600dc3f28049058200f41dd826d013609bc0cd82d188da0da2137c03d04dd0b062bb844321021f9401b80a500560b0401d838721fa0a143898f2b014a42042fd8386858315dc05e8e1504ee1c4c3888f2b0ea63d0c16085fb07110b060248147058209162af8244858315dc2fd8049014a0f2c136809b0582066c52c816a85830f2c137c04919cd09b6024821f85360a6413141f59f16016404141f38bf60e5a082cf8b017a01247928441020a28a42e984610882041425b84ea83a30514834402f805a00bc074400384a2000c01582bf210e05ea0e4c0a50a0a067c01340f188d6091a060c0a50a0a02740cf802700a20a7404783d908d60e4c7ad81c0811f0d3c70383850b460c7c03790ff0e223a4430c835a804f014404e922906920d3c19c8027070a168c801846b00de005c1b090ff1e961c4406e835f1d222e7c2144027813a0144039922913e20d3c14e8241004e02ac0f9806e804f0144914809d00e627c4120834f004e0d240608deb12d609b41e389cb05b609d47d785ef0e721dd4047903d04de07a41a18205043e0e02047c7390e46263c01c90d508be17bc14d808f20f201340f481f5040a08042bb82d307ea465408a8d3881ab3a6c03740c1a4520cea039c0d50b420cea028c07300a203c4003809d0182072422f85ef1bd625ac0e88291834e079a0e4c1c9076e06d4134c1a503cd07260e480e904ab0ef401e81a4839310ac0a390ff20ca1c3c2bb8f1f087608f481f81a788d6024a060c39f16ce0694249407380a203c4003809d00e60c941789033075637ac1e38275045e0952039c05101e202740e481a1000e090401482690156117c1368deb078e09d44b5905f0522069c2bb8073018207a4102873b0e9e0ab2039c5cf00e6295a0d3c3c70292069c03982ad1ede2a0c3a6855f07fe2942148c9910aee069c0398a570bb629fa12ac24104a909b61e6830a84d3001c12081f703ba09d41e38deb083d09563828e80845b1d4c15641c983ee03c4003809d00f202ac0e4824103e709dc0eec98f1302099c1978335067a26244c682d113350726078805103430dfc062c46b038d0146078809d018a01441bf90b5025711b41884051800e01e40558053012e0a2402887111e8640b4088849302220234029809502f24a3409380d104aa0f1c0bd855305a9049e18681dc82234a3406ac9ad0349031607880070222035413481271bd625ac0628162824f001c0888269135a0a6402280ab216a014c04a83ab251a30e4010803f01d2049c02a82d6824f034409383c7029209d44b040d5935a04441448053251a17bc04e919f04e200447a5812b008a02ac1d580e906d2035404a855301a205e41e391d10ea20bfa095c0530bde09c40fa8f4b135a25ac0b1812b0d2a0fd4319928e8257014c281862d08ea0d9c0d08c6e822317bc88e8f41015637ac0b1812b04dd03c614e85a30526)) (q (ReplayFast.packedGroup 6 0x1f2026c009257201ba016c00900de04f409d87c9003b0f1c1f991688013008403c804d070a00241af801d069e02ac01681370272322416d401d80120d7c026838500420d8c012801d0e2646b40318e07078e44d409082db168e1f2200ec04d070a0d6c00e800906be1d4c11083c70fc60b6c034827f011e381a034c04d070a00741ad875304420f1c0108363055208f412090e713e1018e13d8081168601a416d403782da274a00ec04d070a00841b1801d02121c4c795807904fe17d4144800906be0d6c30e80ff1ff60f1c3e4803713e21b2c2258999042a02aa01bc04d070a007413f802106c604243898f2b1ff61f2407f83c722961a8c3a991eb07aa368c1a7401d80120d7c1448e07006e0d3c3c285ef21990026026838500420d8c0048e0702121c44748801d00c602140268385005a0d3c2b5838500420d8c70381090e263cac0568cfa80c70b6c19d8349026e04e40a0813f069e1f241e3856b163e117403182dd16ca14947b18f2e803b01341c2802106c6026c00e834f028e05141fb87c8803b01e40c38069078e1e3400e89f10512090406a409b809a0e1401083630012381c08487111d221c4c795802d069e026c0aa856b0a4e02b6351914a8137381c042c3fd0f910026026838500420d8c0128037069e002416d9135078e09ec03480810e223a44042809b0f9102160268385006e0d3c89a83c704f600841b1802500d20214040406982961f143e4400980420d8c012806900121f2403d87111d22023c1e3809b83b60d6a047c04d006e0d3c034802106c6009403c807b0e1639d4389873f0bde0e1419d8349131e036407d808f0686026c120845d13e1023e8cf808f048227c204dc02106c60094091800b08ba059406689f105a609dc100408fa33e08244f8828901a90026026838500420d8c012833b00120f1c5a180858e261d4c0268385078e00841b180bf06b602144f8406986760d2409b8141027e1f2405a83c6806f01341c2802d027200dc16d404d80f20cec19c804d069e015c70381c9025a1f22026c339069207940364037828e05143e4821d078d00be04787c8805b0cec1a4802d04ee09fc4f881a51c0d00b60cf807900420a740558363173a1c4c3a9802d1c0e00dc017803b853a0772017c03b005e0a9201dd0151c0d00de0168e0700420d8c5ce87130ea609044f8802f202a0aaa01ad24f06b500b603c802106c62e7438987531e56067c14e80ab049e17ec2bb803524ca0f1c3bb833f051208f488e809723020d84170802d013100d60108363173a1c4c3a989f123d600be1ea835a805b0cec1a49095004711a41af4021806a0f1c01d802304f601248218069017a00840bb823103d204dc01b81ef005e0d3c249802d22661c4c39f80ee805f01248218069006a02f40108177046207bc0ff83c70076008c13d80b30066043c06782d303d201640418037026e0f3414f87130e221d4c39f87791e860df41c1868d005e0d7c0bd802d01dd00be1e6827b02ee046c09b855305aa06dc0bc818102fe0d2c3b7809b0e360a2407a83270549008e8218069006a02f40108177016600cc08780cf05a601640418037078e00ec03783ab0fde0f340ff802f06d2068c35686bc804300d403481370076410c01b80bd00420d3c1d5802322661c4c3a980a5017a01247f9823d045e0ab2010c035078e01a401d9043004202b413d804c815b056c1d4404d80d2008401b803b006a0f1c1e681370092056c16d91330e261d4c6b94021a08600ec01a83c7006e01a402680b1005e032409b80210e161cbc899836902fa047a017c27504f603a401e80c6804339d40648049006a410c0348033006e013405883c7026e037c01e8369018e05f4843802f01d202b401080af0e7a3d0c08f40af821e012405740df806a00ec1e380491fe608f419f40c9a08601a401d8037009a02c409b833b00de0d7c06389f104961c447a1870906b502c63f78091867201b6236835e809b00d41e38069026e00ec821803702421fbc703806f1bbe1aac1ad403580d205cc0738069026e00ec01b8049009a0cec01a89f1005609dc12587130e7e01b416d8033021e0244057ca5301f9024605e834f00920084056807f1c4e0d7a036c03b00d204dc01b80e7009a0cec01a89f100b2020c058835104961c4474887130e7e09dc015833b017a0d3c1a480490bde263c10880d904e20d7c83981e9002202bc351806d0aee037c102406d8bde0d441388011009249a4306809100d901c63f780bd0bde024410892690d46035c0eb404d8fde17bc06c898f0192043c11d806902b200cc073802d026e00ec02491330e261c2c3a9873f1cea111483a823d021a0afc0388093009a465454992830209043613b80fd205240f207ec1e9213e4652064c069026e039c01d857720ca109c086827702b2043c07e80c9020a024a064c427017a0322086c0bd00d204dc073857720ca109c07e810f02b244cc389873f0192012483a85bf164e08f408780330aee174c27580e1019e0b4c0028431020b11b40bd40fd8fde012408789bb0f2e41d42c885d309d613bc33c853d0a7614e41418f031cda2e540c282ee81cf410c01b83bd00de00f43f785ef01b20a0c8218369017711b41dd40b588b61b0492580e7026502c670382c706b501fe19c8f5f00eb11ac1b04069806e012401980fd0232) (ReplayFast.packedGroup 6 0x15a48748037032215f4780801f0c3a152425b845101b2263c07d81e0803f007c01ccf01032215a42a484b50341007e0c885690a9243a427d84510eb215f47808329006e007c01c80430672013400340398ad2007c0c88549096a086c3ac8f79013a024c0199061077500ce81990010671007e0c885690a9212d47bc809d003e00e41208290803f06442b48759003e00cc069401f803e1cc42b490e909f606442a483290eb200dc0218f01009215a487481910eb200dc228857d009b0c843074049800e1f24037835b1c0e1aa46ef401f8e6215a487484fb032215241948759006e010c17a857d1e0204dc024801f0216073c00387c907e201ba024c09f100500e60c885690a9212dc25a8049026e00e4026830900be133c26880c280bf04dc39881910ad2152425b82f50afa00dc0ef89d3013e09cc00f404d809201340c885690a9212dc2be80371a25013609b87310ad20bd40c8811703be274c04f83e3003d00e60c885690afa3c0401b8f791ba200e408b833513a5012639881910ad2152425b84b521d213ec2be8f011ef200dc0cf852f0092374401c833d066a0bcc0404049949229bc4fe8a79009229dc3178a5d009a0e6c20687c114be1fd41c790bb0d8e1a1453a404d8dce1bac53a8a630caa0b3a024c6e3044e45641cd40379ef2064416682f906060c1431c821704ae017c36d829d05760f741d98569006e099c0468241149229bc52f8a79023a1bac37189fd14c629dc1ca83ea8073076418a4029805210ac23584191f921004201822508fd00de1d8803700a611ac1db4037807e0462019c00d013e021a018cf6b0e261c3c3a98f1f048247ac10183c9079e03ac01b83c680231b6c0cd8010805b14140164019803205ea015c0e50aa6067200cd03306bd004e01c8977134e0c2c178801300b237cc013837a80230f1404c400f808e00a41e6870500c1000e04e9043013a004c1e38003002213f40cb8f670092434c135835105360a6405b8135001e098a008c003013a008423e8013078e00ac1a880190106051c01985ef135a09c40089081003a44cc7858be30e22109c2bb8e9100e200c40dc4033813a013401040199f160062015c3bd007a000c00980d1078d000e04e8021000612640414003813a000c01980bb0007072c03a809d004211f4015800300c61442001c19f0f621eec73a87150005018e282819f01ad00ae01581cb00ea0274010847d00c6007489987111d2201fc964855f062e3d7c040c46b14c101fe89987111e861c4c3a9809d00920afc13b8245049100ae04e8021093a0274052807500560c441bc825700260f1c00e87ef0bde0364141402b813a02940a9802b004211f403ecbcf24fd01d68a9809c80c7027424e8020806301dc93f83a2803300740e187ee8027027400c8012805f4a340da401989320082009c021002600bc089801901d200c4026c7ef093a007200cc0a502a6008423e827b003247da017c35d009207bc1188f05003a1fbc18e80c680331c4474884468027067c017849900420f740098019191a0b940e280dc803301341cc8013805e1264010804d075a00ac1408145033e02ac04080190e2218ac7a18013093200840c783dd191a0d943848198809b00bc0cf81710e92028482f8013800e3f5c009402f810600bc04e403380660da2017c021093a00743f7814908fa01240528031006a00bc02283cd088a41d411e803306d2424c11687b8806701242229075007a00cc08c92830fee094c84a812a805f0294010849d003a1fbc01880350092052423e8d8b06261c442138e9120ea06a411e833f1b85006600c81450809006683683dd07ae01341cc845b005e0adc00c8012809b0d740c783cd02b6258a01ac35d02a209d4022402f89ee03dc1cc8006803b0ce403a90b50121006e23583388027004c00d829d093200ba00dc01b003a01bc026838500360074037834f04f237cc2fa806f02ba0b6c3e4813d02de1874505401d80c60a241c2834f04ee006c00e802b01021c4c3a9803480c70e141a782770036007401580810e223a443878f1f0e261d4c0fb801308fa01f4228806300a6012420a836323d644c40d682db093243ec3e4407da19a018e03c80630156025a031c33908da01fc1af401d8272051c16d926d0f91006e00e801b005f1f241c280a506c60d3c0e4802e803b1264009401b8026006c24c87c88037006c282801d005b00c4013401d869e0f1c2828275079a0a741f78e0680370f1c009806f09320d3c3e48275028a00ac04087111d22004c23e81a906b5004e009835f069e006c03182db02fa0e14016801d04b61f2200ec34f001201bc009801b005a00741c2835f00c60b6c0be800900de4a7c6f987c8805b002403780211c0e37cc0164063801201bc0ab806320be381a031c00900de057c0758df30f920e141af81750201004e004806f0026018a00dc0090b4601ba009c00900de48cc00d816f002501a6004806e80c7168c1c2401380360d3c004806f0042018c00981710f91018e090802d804e1f2200dc2db00360d3c016829d001201bc010806320be1872031c3c700c64174703827d1415018e1a783c7079a289414e836313e2262c12089fc80370d3c16d835b001201bc00d804d9bd6381a00dc02d009a1f24004833b069242a43dd8737168203ac3cb928307e6032c066824d0036))) (q (q (ReplayFast.packedGroup 6 0x1ec3888f430e261cfc14e82850afe37a41038e710ca6016c04181af0ab21dfa018cfd7014a027400b80790272009401583d900f61c44748844d008500ae0158031006610cc00680db09663d6c01c829d04ae115c10690470b2612840c692688067005c03c805700660304021403380623cc40154031802e01e402b829d04ae006c0e0829d04ae006c015800d01b900ae0158033002e01e402b84250f060a7412b8c8c8057005c03c805700c1006e85a8017003a01e40ce807f191a012200bc5a3083e005c7f380a70845005e0fe829d0026107c006825701ba0a7400990b5083d00367f5800d002e006c30d802a8037005c043800d053a095c00d802b884a00ac10d8031006f3f5c00e403180e237cc211402b802e0674006846b1be6021200dcc8d21ea012a00bc039001a0a7412b80b91dba10e42da808f00aa0a4c88e80a1002e013430d8133006d005e149911d014200c414e82571dba16d4029808f05ee1a1c85a86df00aa10e463785b1001a02e401c8017006e04cc027842307c20cdc02f841b003601ac550401780620a7412b8edd0b6a014c04782f70d0e00e402a8e61001a005c015806320f20d02031c0b91dba16c47c786870b6a015421c8c6f216a0cc4330841b00ea147c888818280570a4c88e80a10c36108c00b8f41053a095c76e85b500a6023c17b8687216a1b7c00680b9007226dc02f802b0741017e14e8257078e0a1c140839704ba10da015c2df005601d2027cac705e6006e28e801a809b0bac046831680631264006402b82c20d5435c839c802f0acc15e911c801b00ac85a80330062168c85a8425033a029404e80170846015c03f90ff062e007438886a90abe10fc748851708fa160c0498285171e15dc149840f001a434a018c02b216a0132015c5a30056186c04a80a306da0724175402b8072168c01880d7053a095c052809d0086108c02f83c707b60f84032802b009e018c2da8edc80c702040ce805700c500ae052809d01ae010c211805f078e0f8414e8257052a0ac401580391f89017e012814b100e0cb41c640318b46017c30d8081041e017c30d80430102108c018856d014a0274044807d1dba10e423e8fcc8087010c1ba40898102026c042405f81ae15b402f8089012b050c14e825701ca020476e843918de12e402585b50b26023c01b405f807200c42b6829d04ae029404e805f1dba10e463784b90b6a023c36f83150d0e13bc23e85a305e61af41b682eb00fb009403e408f853a095c17d82970665017e02f808794c211ac18b405f81ae15b404a80a3011e1b6442e8ec701ae15b431b850100be3b0425e8033084a021c35480a113bd021e212819d053a026402b8086813310fc00e819d00fe108a047c6850ada028c06b828f063500c61498030811b015c1c6403181ae029404e80310c360234047831706320ed41ec86a900c6447405081d30845023e018861b08da023607291e3010100c601c808f013213442728c6f00620394046809b88d6018a04cc0d70ada02564e38ef305e5023e18b829d04ae11ac5308f411dba06542da9078811b067453080a30109021e63780d70ada0c641da83d9075e0f7c19183170d522aa45608ae515aa086c1e983a5082e12a41458aeb04461724538408584ca1092041cf73036102060fd839080ff109402b8071043501d605c8fe11db901c6052867d013901960e083d880c711a410d402b8846029404e80251d2a067401984250056051c4038347078d01860e4842480bf064c05b404f9f8a283a026c19d00930724019404385c6015c18c4039805e11ac1d340318062028414e8257058a39840ca809880630284018403781521e3a018c04f0326025200fcf0d24f1006e08a8e8a802f04dc03281ca8023007c1e0801b013e034c00880170d3209c200dc01b0072107a00dc01b1ef202747808031006e00e400f83c100860dfc10d83392066467c049404380723c04062801b1ef202747808031006e00e400f83c1008609dc8cf846b03cd010e018801b1ef202747b587130ea63c0401b80391ef2027400f83c1233e010c14484630f09010e154846b0482079a01cc01f032200e201bc0071c0e0d6c1c281ab00dd00c67808569003e19d401b81911eb600c431a84fb01e61a6436b9047243e18740818d1305fa16dc2034031803e0f0433a80370085006e00f8675003600c427891270d321b6c7b0800d08aa13c489380370652125485381bf082208547e740318062006a021c6db1ec20f140068017228a1622018cf5b0065006e0c8801b00620ddc2b4809f1f0d00c60c88d7700de3c04018401b803e064400d803980a63d8436d84fb0601006e00d8f010341006e7bc801b013900c609080068037006c018834d0f9100c613b829d0ace0484003835b06c2011c018401b803e0f0401c829d0242001c00d836080730a743e482390225007e0c887310ad2152425a801f00670c6423581d4803f15a487484fb006e06442be83291e02007c30e82d9007206442b487591e02007c30e90610bea152425a84a705ea3de404e804304360b241dd8339008e00940198b470e161c3c3c88f1f0f1200a2021c1910ad21d648308549096a10740c885690a9212d417a80f11ef202740128b470e261d4c23581910ad2152425a8a6100723c0400f861d0eb23de404e8043078e03e41e7840a8087) (ReplayFast.packedGroup 6 0x2007c14b02820f1c89a8246801b14442a88a6080170024002800b134e062400383608017003c0028009005a417c0b881d480130024005801d000e003422d84990042004c03083ed024d004e6f9800d801600740038edd216a10e463784b3002600344b5845f0bde43640b140139dba42d4004800b003a001c029809d00063fcc2e28016801b0024005801d000e0164030911d02220a24013804f06ee40b4089400b8012014c002802f086a010459389830b6a07e486590e3013a01842df85b9078626144e1907900b6257a004c0bd013a0044002802f00123b7421c85b5001644a44d38013002a012c31985c10b8a00640068289003e0eec19c832305860f1c15a902d0125007e002802f001210e476e85b5001600540089129009617042e2800d0c66085c009846d003d003610b810b0022014c7a08aa723923cbc8b584ef001a0d0416e900f0c0e045200fc9a700220da405e809d000a00bc144902d039a05ea00cc01100120c64236836a802b00440a1846d062d004e0088012801700440058013808a11b402a400b8022001c0058079219601b4204400b80220024005804900ca001c21c8c6f09723b7408580bd013a014c03490e3060e15dc2df85bb09de06f48e480cd1d8208dc1b7824101d200cc1cb400b800e004424e809080133cc4804800b000e0022005c167000a00bc76e856b163e395424c85b11dde0b2c1a94005800a002c0188013001f001c035400b8016432c002843c8017002c7cb8005003a00540078df3001600740038f97000a005400783bb02420b42007c00300b200640018241000e10ac1858275001d005600e8007034e0054045800b1f2e000c0028059003301441bb4015803a001c0028df304a900160058f970006016400f80190046001400e903300a2044a002c023003e002c7cb8003000a48a487183970aee00ca002c00b1f2e000c02380250032090470a870f1e3e017407587130e7e09dc020805900f2018424e90e30aee001416980cf002a171c04b402380163e5c00f8019006e000c81981a6803f007c0058f970006008c00e8007085600a401a8235078e1b043c38703162d00d60058023003a001c7cb80030856007c209870f1e3e1e2421d8233047a15dc4d58c8d0f0500a6011801d000e095c02681a480473f5c00fc307003a001c00c801f06e601dc0d2401f800e16542fa800b1f2e000c21581f7004a011c0a390fd1e161c4c385870f0e2211f43bc87911e3e1e247a1843b055e00a411e8243047e03ac076867123de45fc1e382d3079a09ec1c191ff0a0e11a41958f88803311ac02a400b803e006400580bd013a0044039874b060e015c1af802300dd007e00c800b000e042c2ca82a1007e463c8cf82cb00ce07349348631206a334a00cc00b2012007c00c8008803f1e7c114401982ce002c01f80110826001c24c856b021639542768ed91dde45741a980e109ce07c2005c4130016007c00c80070057116c0b38011093215ac0858b1f16ca3d64292818b240213a200fcfd7001500660059009001301bc24c80088017004400584690089002e00f800b005602f404e8011003100ae00f80bd013a104c0159033052100ae05e809d004600944f880090f920d6c13b847d06e215441e3812f226a0b6a011c007006a00243e4835b021211f41fd400b803e02f404e80110216008c01a89a7077601bc01e836901d20ddc21582410bde010c005898f078e059489a921d01b21af402585510d9e00ac5008a6514e6134c61d8a6b0a1a29ea015c5db0b9e00ac56c8a931459010e00f8023006a269c074801107760ddc1b480bd013a0904037842b0d7a012c367804300be487452d85db1519017e2a880bd013a0f1c37a83451021010e2a8813702ca041c1e34035800e381a011c01f002217d40038022803f02f404e80110312007c018836901d20ddc1209229077209e424e90e3021615dc35e900512f21f6409b873b134a033200fc0bd013a004400f922906ea017c1c88397048209dc70a87130e7e1274871810b0aee0e34002837105a608641e3401fa1c615dc23580bd013a007c019c033022604c4084827f054d007e02080bd013a004488687111d22007c120804f00c6011475586a90aa24a44021401fa21a1c4474887130e7e0a1405e809d004a004400f800501d60b4c0a780350086013c031804502821f7201ac2851ce207ac88687130e7e001405e809d004a007c3a98f2b0bfe47ac15483f913f60e9401a406ba196007201ac1ed0519002e005803480cb002c0b540638016370a003c00b000d018600580aa80bf002c1c3405780160e1202ac00b06fd013e005837a809b002c1bc404980161872022c00b0621010e005822a8073002c0e340338016054a018c00b008900ae00582ec803f1c4c788870e80370a144bc400d861e003437686e70de62b3a006c00d0dd61bc4581400d95961b8c566400b9e6e002c00681b3216a067200bc04b05d50036107800b8016003401582c8801700ac14e82570016005c19192290035005e0058017027200ac052809d00620f1c1498eaf24ee024c1a1801f085d00c6005802b0062072418c4031874e186c0b4400b802e04e401580a5013a0a7412b802500f200341ec807b0e1639d4018801b003a07ec03f817d1c4e49e40058033012609640714033802e04a4052809d004a)) (q (ReplayFast.packedGroup 2 0x2c0f18011041600041b08fd721c60c1c755922903aa15dc0f38247072629840a0801a8003001400483b7005e001c00081a5005500060048005000e002c0f18039017a0274008820b076e00bc0ea810b034a079c13b8e150e261c3c388873f1e3e3a44007800d000205941e3837114c1000623e82411ef6) (q (ReplayFast.packedGroup 1 0x1c1348009000a00341b080070016078c000832500060164030803903ee09dc120803a801b002400280010072002c0f18fd72452097a000c0050012) (ReplayFast.packedGroup 0 0x9000a0edc017800d06c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30644 : (runProg 6 (evenMask 217) (s30644,get4 s30644 0) p30644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h39 h56 h71 h74 h85 h86 h104 h108 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u33 := (R u39 (R u37 Z1878 37) 39)
  have u45 := (R u39 (R u37 Z1879 37) 39)
  have u53 := (R u39 (R u37 Z1880 37) 39)
  have u5 := (R u39 (R u37 Z1881 37) 39)
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s30644 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z904,Z5087,Z904,Z904⟩,⟨(R (R Z1734 u33 33) u38 38),(R Z6672 u128 128),(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨Z2781,(R Z7740 u128 128),Z2781,Z2781⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4264,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1112,(R Z5457 u86 86),Z1112,Z1112⟩,⟨(R Z2138 u44 44),Z6926,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z596,Z4548,Z596,Z596⟩,⟨(R u91 Z1382 91),(R Z5871 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2322 101),Z7359,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3341⟩,⟨⟨Z734,(R (R Z4784 u8 8) u86 86),Z734,Z734⟩,⟨Z1524,(R Z6372 u104 104),Z1524,Z1524⟩,⟨(R Z2562 u52 52),Z7528,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3616⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4004 u8 8),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z936,Z5141,Z936,Z936⟩,⟨(R Z1814 u103 103),(R Z6777 u119 119),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u57 Z2917 57),(R Z7773 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u71 Z382 71),(R Z4328 u86 86),(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1206,(R (R Z5505 u56 56) u86 86),Z1206,Z1206⟩,⟨Z2160,(R Z6957 u119 119),Z2160,Z2160⟩,Z3155⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4612,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u27 Z1399 27),(R Z6022 u119 119),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2374,Z7402,Z2374,Z2374⟩,Z3441⟩,⟨⟨Z778,(R Z4826 u8 8),Z778,Z778⟩,⟨(R Z1552 u86 86),(R Z6486 u119 119),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2586,(R Z7559 u119 119),Z2586,Z2586⟩,Z3712⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4072,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1001,(R Z5187 u56 56),Z1001,Z1001⟩,⟨(R u108 Z1859 108),(R Z6821 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2947 57),(R (R Z7807 u104 104) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4408 u56 56),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1249 u86 86),Z5736,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u108 Z2251 108),Z7004,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3204⟩,⟨⟨Z680,(R Z4680 u56 56),Z680,Z680⟩,⟨Z1446,Z6082,Z1446,Z1446⟩,⟨Z2427,Z7447,Z2427,Z2427⟩,Z3508⟩,⟨⟨Z809,(R Z4862 u8 8),Z809,Z809⟩,⟨(R u91 Z1592 91),(R Z6562 u119 119),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2678 116),(R (R Z7665 u104 104) u119 119),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3760⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4164,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u116 Z1033 116),Z5361,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1957 u104 104),(R Z6855 u128 128),(R Z1957 u104 104),(R Z1957 u104 104)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z554 91),Z4484,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u74 Z1347 74),Z5805,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 Z2267 108),Z7293,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3265⟩,⟨⟨Z707,(R (R Z4753 u8 8) u86 86),Z707,Z707⟩,⟨Z1502,Z6310,Z1502,Z1502⟩,⟨Z2455,(R Z7478 u128 128),Z2455,Z2455⟩,Z3572⟩,⟨⟨Z826,(R Z4888 u8 8),Z826,Z826⟩,⟨Z1643,(R Z6606 u104 104),Z1643,Z1643⟩,⟨(R u116 Z2695 116),Z7702,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3876,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z909,(R Z5096 u86 86),Z909,Z909⟩,⟨Z1759,(R Z6702 u119 119),Z1759,Z1759⟩,⟨Z2796,(R (R Z7746 u104 104) u119 119),Z2796,Z2796⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z4280,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨Z1148,(R Z5462 u86 86),Z1148,Z1148⟩,⟨(R u108 Z2144 108),Z6935,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3105⟩,⟨⟨(R u74 Z603 74),Z4564,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1387 91),Z5982,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2342,(R Z7371 u104 104),Z2342,Z2342⟩,Z3359⟩,⟨⟨Z754,(R (R Z4800 u8 8) u86 86),Z754,Z754⟩,⟨Z1530,(R Z6396 u119 119),Z1530,Z1530⟩,⟨(R u116 Z2570 116),Z7534,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4020 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z964 91),(R Z5153 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1819,(R Z6785 u104 104),Z1819,Z1819⟩,⟨(R u121 Z2931 121),Z7784,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z391,(R Z4344 u86 86),Z391,Z391⟩,⟨(R (R Z1224 u8 8) u56 56),Z5570,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2188,(R Z6974 u104 104),Z2188,Z2188⟩,Z3172⟩,⟨⟨Z656,Z4628,Z656,Z656⟩,⟨(R u27 Z1403 27),Z6044,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2379,Z7408,Z2379,Z2379⟩,Z3460⟩,⟨⟨Z789,(R Z4831 u8 8),Z789,Z789⟩,⟨(R u27 Z1560 27),Z6496,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2615 u52 52),(R Z7641 u119 119),(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4096,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1014 u52 52),(R Z5204 u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1891 101),(R Z6827 u119 119),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2951 57),(R (R Z7815 u104 104) u119 119),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z506 74),Z4428,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5749 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2255 108),(R Z7010 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R Z3208 u128 128)⟩,⟨⟨Z687,(R Z4696 u56 56),Z687,Z687⟩,⟨Z1470,(R Z6100 u128 128),Z1470,Z1470⟩,⟨(R Z2433 u103 103),(R Z7453 u104 104),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3539⟩,⟨⟨Z813,(R Z4867 u8 8),Z813,Z813⟩,⟨Z1606,(R Z6572 u104 104),Z1606,Z1606⟩,⟨(R u116 Z2682 116),(R Z7676 u119 119),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3776⟩⟩,⟨⟨⟨Z184,Z4188,Z184,Z184⟩,⟨(R u85 Z1079 85),Z5388,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u39 (R u37 Z1969 37) 39),(R (R Z6861 u104 104) u119 119),(R u39 (R u37 Z1969 37) 39),(R u39 (R u37 Z1969 37) 39)⟩,Z2998⟩,⟨⟨Z560,(R Z4500 u56 56),Z560,Z560⟩,⟨(R u74 Z1353 74),Z5841,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u108 Z2272 108),(R Z7299 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3271⟩,⟨⟨Z711,(R Z4761 u8 8),Z711,Z711⟩,⟨Z1507,(R Z6320 u104 104),Z1507,Z1507⟩,⟨(R u108 Z2468 108),(R Z7486 u119 119),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3579⟩,⟨⟨Z830,(R Z4901 u8 8),Z830,Z830⟩,⟨Z1653,(R Z6612 u104 104),Z1653,Z1653⟩,⟨(R u116 Z2699 116),(R (R Z7710 u104 104) u119 119),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3889,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,Z5113,Z925,Z925⟩,⟨Z1763,(R Z6723 u104 104),Z1763,Z1763⟩,⟨(R Z2803 u86 86),(R Z7757 u119 119),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u71 Z334 71),Z4296,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u85 Z1176 85),(R Z5479 u86 86),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u74 Z2150 74),Z6940,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4580,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1391 91),Z5992,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2351 u38 38) u45 45),(R (R Z7376 u104 104) u128 128),(R (R Z2351 u38 38) u45 45),(R (R Z2351 u38 38) u45 45)⟩,Z3376⟩,⟨⟨(R u71 Z759 71),(R (R Z4804 u8 8) u86 86),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1538,Z6454,Z1538,Z1538⟩,⟨(R u116 Z2578 116),(R Z7540 u104 104),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4036 u8 8) u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z973 91),Z5163,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6794,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z2935 121),(R Z7789 u119 119),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4364 u86 86),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1235,(R Z5634 u56 56),Z1235,Z1235⟩,⟨(R u108 Z2197 108),Z6986,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3181⟩,⟨⟨(R Z668 u69 69),Z4648,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1423 91),Z6058,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2388,Z7425,Z2388,Z2388⟩,Z3470⟩,⟨⟨(R Z799 u8 8),(R Z4840 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1570 27),Z6534,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2623 116),(R Z7650 u119 119),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3742⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4116,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 Z1022 116),Z5237,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1901 101),(R Z6840 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2955 57),(R Z7835 u119 119),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z510 74),Z4448,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5755,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2259 108),(R (R Z7015 u104 104) u128 128),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3220⟩,⟨⟨Z699,(R Z4712 u56 56),Z699,Z699⟩,⟨(R u85 Z1481 85),Z6258,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2438,(R Z7460 u128 128),Z2438,Z2438⟩,Z3548⟩,⟨⟨Z818,(R Z4874 u8 8),Z818,Z818⟩,⟨Z1622,Z6584,Z1622,Z1622⟩,⟨(R u116 Z2687 116),(R (R Z7687 u119 119) u128 128),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3786⟩⟩,⟨⟨⟨Z190,Z4224,Z190,Z190⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z5401,(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u57 Z2067 57),(R Z6876 u119 119),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4516,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u27 Z1365 27),(R Z5849 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2304 101),(R Z7312 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3280⟩,⟨⟨(R u74 Z715 74),(R Z4766 u8 8),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1511,(R Z6348 u128 128),Z1511,Z1511⟩,⟨(R u121 Z2516 121),Z7506,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3595⟩,⟨⟨(R u65 Z866 65),Z5072,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1657 u128 128),(R (R Z6622 u104 104) u119 119),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7725 u119 119),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3988 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z932 u86 86),Z5132,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z1789 u33 33),(R Z6730 u128 128),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R Z2828 u53 53) u56 56),(R Z7762 u128 128),(R (R Z2828 u53 53) u56 56),(R (R Z2828 u53 53) u56 56)⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),Z4312,(R (R u71 (R Z350 u69 69) 71) u103 103),(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨(R u85 (R u71 Z1186 71) 85),(R Z5492 u86 86),(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6949,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u108 Z611 108),Z4596,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1395 27),(R Z5998 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2367,(R Z7390 u119 119),Z2367,Z2367⟩,Z3433⟩,⟨⟨(R u71 Z768 71),(R (R (R Z4809 u8 8) u56 56) u86 86),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R Z1547 u86 86),(R Z6462 u104 104),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u116 Z2582 116),(R (R Z7545 u104 104) u128 128),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3694⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4052,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z982 91),(R Z5174 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6801,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u121 Z2941 121),(R (R Z7796 u119 119) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4384,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1245,Z5723,Z1245,Z1245⟩,⟨(R u108 Z2205 108),Z6998,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3194⟩,⟨⟨Z673,Z4664,Z673,Z673⟩,⟨(R u91 Z1427 91),Z6068,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2409,Z7438,Z2409,Z2409⟩,Z3489⟩,⟨⟨Z805,(R Z4847 u8 8),Z805,Z805⟩,⟨(R u91 Z1585 91),Z6548,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2674 116),(R Z7658 u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3747⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,⟨(R u116 Z1028 116),(R Z5321 u86 86),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1938 101),(R Z6848 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2975 121),(R Z7846 u119 119),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4468,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1331 u10 10),Z5778,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2263 108),(R Z7026 u128 128),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R (R Z3258 u119 119) u128 128)⟩,⟨⟨(R u74 Z703 74),Z4728,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u85 Z1493 85),Z6276,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2445,(R (R Z7466 u104 104) u119 119),Z2445,Z2445⟩,Z3564⟩,⟨⟨Z822,(R Z4883 u8 8),Z822,Z822⟩,⟨Z1628,(R Z6596 u119 119),Z1628,Z1628⟩,⟨(R u116 Z2691 116),(R Z7696 u128 128),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3813⟩⟩,⟨⟨⟨Z247,Z4244,Z247,Z247⟩,⟨Z1108,(R Z5414 u56 56),Z1108,Z1108⟩,⟨(R u121 Z2109 121),Z6921,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4532,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u91 Z1378 91),(R Z5857 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2313 101),Z7344,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3322⟩,⟨⟨Z724,(R Z4778 u8 8),Z724,Z724⟩,⟨Z1519,Z6364,Z1519,Z1519⟩,⟨Z2547,(R Z7520 u119 119),Z2547,Z2547⟩,Z3603⟩,⟨⟨Z894,Z5079,Z894,Z894⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6628 u104 104) u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R (R Z2774 u38 38) u53 53) u56 56),Z7735,(R (R (R Z2774 u38 38) u53 53) u56 56),(R (R (R Z2774 u38 38) u53 53) u56 56)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z905,(R Z5092 u86 86),Z905,Z905⟩,⟨(R (R Z1735 u33 33) u38 38),Z6678,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨Z2784,(R Z7742 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z4268,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨Z1113,(R Z5458 u86 86),Z1113,Z1113⟩,⟨(R (R Z2139 u10 10) u44 44),Z6927,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R u108 Z598 108),Z4552,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1383 91),Z5872,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2325,(R Z7362 u104 104),Z2325,Z2325⟩,Z3352⟩,⟨⟨Z747,(R Z4789 u8 8),Z747,Z747⟩,⟨Z1526,Z6380,Z1526,Z1526⟩,⟨(R Z2563 u52 52),(R Z7529 u119 119),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3620⟩⟩,⟨⟨⟨Z35,(R Z4008 u8 8),Z35,Z35⟩,⟨(R u27 Z941 27),Z5142,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1815,Z6779,Z1815,Z1815⟩,⟨(R u57 Z2926 57),(R (R Z7774 u104 104) u119 119),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u71 Z384 71),(R Z4332 u86 86),(R u71 Z384 71),(R u71 Z384 71)⟩,⟨Z1212,(R Z5506 u86 86),Z1212,Z1212⟩,⟨(R u74 Z2161 74),(R Z6958 u128 128),(R u74 Z2161 74),(R u74 Z2161 74)⟩,Z3158⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4616,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u27 Z1400 27),Z6038,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2376,(R Z7403 u104 104),Z2376,Z2376⟩,Z3443⟩,⟨⟨Z780,(R Z4827 u8 8),Z780,Z780⟩,⟨(R u27 Z1554 27),(R Z6490 u128 128),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2587,(R (R Z7566 u119 119) u128 128),Z2587,Z2587⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4080,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1006,(R Z5188 u56 56),Z1006,Z1006⟩,⟨(R u116 Z1860 116),Z6823,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2948 57),(R Z7809 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z499 74),Z4412,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1250 u86 86),Z5737,(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u108 Z2252 108),Z7006,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3205 u128 128)⟩,⟨⟨Z681,Z4684,Z681,Z681⟩,⟨Z1447,Z6090,Z1447,Z1447⟩,⟨(R Z2429 u103 103),Z7448,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3510⟩,⟨⟨Z810,(R (R Z4864 u8 8) u56 56),Z810,Z810⟩,⟨(R u91 Z1596 91),(R Z6564 u119 119),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2679 116),(R (R Z7666 u104 104) u128 128),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3762⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4176 u56 56),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u116 Z1034 116),(R Z5369 u56 56),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u39 (R u37 Z1959 37) 39),(R Z6857 u104 104),(R u39 (R u37 Z1959 37) 39),(R u39 (R u37 Z1959 37) 39)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z555 91),Z4488,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1348,Z5814,Z1348,Z1348⟩,⟨(R u108 Z2268 108),Z7296,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3267⟩,⟨⟨(R u74 Z708 74),(R Z4757 u8 8),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1503,Z6312,Z1503,Z1503⟩,⟨(R Z2460 u44 44),Z7480,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3574⟩,⟨⟨Z827,(R Z4891 u8 8),Z827,Z827⟩,⟨Z1644,(R Z6607 u104 104),Z1644,Z1644⟩,⟨(R u116 Z2696 116),(R Z7703 u119 119),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z913,(R (R Z5098 u56 56) u86 86),Z913,Z913⟩,⟨Z1760,Z6716,Z1760,Z1760⟩,⟨Z2800,(R (R Z7747 u104 104) u128 128),Z2800,Z2800⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z4284,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R Z1173 u7 7),(R Z5463 u86 86),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u108 Z2145 108),Z6936,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4568,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1388 91),Z5984,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2345,(R Z7372 u104 104),Z2345,Z2345⟩,Z3372⟩,⟨⟨(R u71 Z755 71),(R (R Z4801 u8 8) u86 86),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1532,(R Z6398 u128 128),Z1532,Z1532⟩,⟨Z2573,Z7536,Z2573,Z2573⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4024 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z967 91),Z5155,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1822,Z6787,Z1822,Z1822⟩,⟨(R u121 Z2932 121),(R Z7785 u119 119),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z405 u104 104),(R Z4348 u86 86),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5601,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2193 u44 44),Z6976,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3173⟩,⟨⟨Z660,(R Z4636 u56 56),Z660,Z660⟩,⟨(R u27 Z1404 27),Z6046,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2380,(R Z7409 u119 119),Z2380,Z2380⟩,Z3463⟩,⟨⟨Z790,(R Z4835 u8 8),Z790,Z790⟩,⟨(R u27 Z1564 27),Z6500,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2616 u52 52),Z7643,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4100,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1016,(R Z5214 u86 86),Z1016,Z1016⟩,⟨(R u101 Z1892 101),Z6829,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2952 57),(R (R Z7816 u104 104) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z507 74),Z4432,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5750,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2256 108),(R Z7011 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R Z3210 u128 128)⟩,⟨⟨Z691,Z4700,Z691,Z691⟩,⟨(R Z1473 u21 21),Z6246,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2434 u103 103),Z7455,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3540⟩,⟨⟨Z814,(R Z4869 u8 8),Z814,Z814⟩,⟨Z1615,Z6578,Z1615,Z1615⟩,⟨(R u116 Z2684 116),Z7679,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3780⟩⟩,⟨⟨⟨Z185,Z4192,Z185,Z185⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z5389,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u39 (R u37 Z1970 37) 39),(R (R Z6862 u104 104) u128 128),(R u39 (R u37 Z1970 37) 39),(R u39 (R u37 Z1970 37) 39)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z565,Z4504,Z565,Z565⟩,⟨Z1355,Z5845,Z1355,Z1355⟩,⟨(R u108 Z2273 108),Z7301,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3274⟩,⟨⟨Z712,(R Z4762 u8 8),Z712,Z712⟩,⟨Z1508,Z6328,Z1508,Z1508⟩,⟨(R u108 Z2474 108),Z7502,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3589⟩,⟨⟨(R u1 Z833 1),Z5010,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R Z1654 u128 128),(R Z6618 u104 104),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u101 Z2732 101),(R (R Z7711 u104 104) u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3976 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,Z5128,Z929,Z929⟩,⟨Z1765,Z6725,Z1765,Z1765⟩,⟨(R Z2804 u86 86),(R Z7758 u128 128),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),(R Z4300 u56 56),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u85 (R u71 Z1177 71) 85),(R Z5481 u86 86),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u74 Z2152 74),Z6941,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z3136 121)⟩,⟨⟨Z608,Z4584,Z608,Z608⟩,⟨(R u91 Z1392 91),Z5993,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2353 u38 38) u45 45),Z7383,(R (R Z2353 u38 38) u45 45),(R (R Z2353 u38 38) u45 45)⟩,Z3378⟩,⟨⟨(R u71 Z761 71),(R (R Z4805 u8 8) u86 86),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1539,Z6456,Z1539,Z1539⟩,⟨(R u116 Z2579 116),(R Z7541 u104 104),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3656⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4040 u8 8),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z977 91),Z5165,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1846 108),Z6796,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2936 121),(R Z7790 u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4368 u86 86),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1236,Z5656,Z1236,Z1236⟩,⟨(R u108 Z2198 108),(R Z6990 u119 119),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3183⟩,⟨⟨(R Z669 u69 69),Z4652,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1424 91),Z6060,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2389,(R Z7426 u104 104),Z2389,Z2389⟩,Z3471⟩,⟨⟨(R Z801 u8 8),(R Z4842 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1572 27),Z6536,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2624 116),(R Z7652 u104 104),(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3743⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4120,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 Z1025 116),Z5266,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),Z6842,(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨(R u57 Z2956 57),(R Z7836 u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z511 74),(R Z4456 u56 56),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1307,(R Z5770 u56 56),Z1307,Z1307⟩,⟨(R u108 Z2260 108),Z7022,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3221⟩,⟨⟨Z700,(R Z4716 u56 56),Z700,Z700⟩,⟨(R u85 Z1482 85),(R Z6262 u104 104),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2439,(R Z7462 u104 104),Z2439,Z2439⟩,Z3550⟩,⟨⟨Z819,(R Z4875 u8 8),Z819,Z819⟩,⟨Z1625,Z6590,Z1625,Z1625⟩,⟨(R u116 Z2688 116),Z7688,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3792⟩⟩,⟨⟨⟨Z191,Z4228,Z191,Z191⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5402,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u121 Z2093 121),(R Z6881 u119 119),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4520,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u27 Z1372 27),Z5850,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2307 101),(R Z7318 u119 119),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3283⟩,⟨⟨(R u74 Z716 74),(R Z4771 u8 8),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1513,Z6354,Z1513,Z1513⟩,⟨(R u121 Z2529 121),(R Z7510 u119 119),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3598⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5073 u86 86),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1658 u128 128),(R (R Z6623 u104 104) u119 119),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7726 u128 128),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3992 u8 8) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,Z5135,Z933,Z933⟩,⟨Z1799,Z6769,Z1799,Z1799⟩,⟨(R u116 Z2898 116),(R Z7767 u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R Z4316 u86 86),(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u85 (R u71 Z1188 71) 85),(R Z5493 u86 86),(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u108 Z2157 108),Z6950,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z618,Z4600,Z618,Z618⟩,⟨(R u27 Z1396 27),(R Z6000 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2368,Z7399,Z2368,Z2368⟩,Z3434⟩,⟨⟨(R u71 Z770 71),(R (R Z4810 u8 8) u86 86),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R Z1548 u86 86),(R Z6464 u104 104),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u116 Z2583 116),Z7554,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4060,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z985,Z5177,Z985,Z985⟩,⟨(R u108 Z1853 108),(R Z6804 u119 119),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2943 121),(R Z7803 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4388,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1246,Z5730,Z1246,Z1246⟩,⟨Z2207,(R Z7000 u128 128),Z2207,Z2207⟩,Z3201⟩,⟨⟨Z674,Z4668,Z674,Z674⟩,⟨(R u91 Z1428 91),(R Z6070 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2414,Z7439,Z2414,Z2414⟩,Z3491⟩,⟨⟨Z806,(R Z4852 u8 8),Z806,Z806⟩,⟨(R u91 Z1586 91),Z6550,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2675 116),(R Z7661 u104 104),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3749⟩⟩,⟨⟨⟨Z161,Z4148,Z161,Z161⟩,⟨Z1029,(R Z5326 u86 86),Z1029,Z1029⟩,⟨(R u101 Z1939 101),Z6850,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2976 121),(R (R Z7848 u119 119) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4472,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1344,Z5796,Z1344,Z1344⟩,⟨(R u108 Z2264 108),(R Z7029 u119 119),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R (R Z3259 u119 119) u128 128)⟩,⟨⟨(R u74 Z704 74),Z4732,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1496,Z6296,Z1496,Z1496⟩,⟨Z2449,(R (R Z7467 u104 104) u128 128),Z2449,Z2449⟩,Z3568⟩,⟨⟨Z823,(R (R Z4885 u8 8) u56 56),Z823,Z823⟩,⟨Z1634,(R Z6598 u128 128),Z1634,Z1634⟩,⟨(R u116 Z2692 116),(R Z7697 u104 104),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3814⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4248,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1109,Z5417,Z1109,Z1109⟩,⟨Z2112,Z6922,Z2112,Z2112⟩,Z3052⟩,⟨⟨(R u74 Z592 74),Z4536,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1379 91),(R Z5859 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2316 101),Z7347,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3331⟩,⟨⟨Z725,(R Z4781 u8 8),Z725,Z725⟩,⟨Z1520,Z6366,Z1520,Z1520⟩,⟨Z2548,Z7522,Z2548,Z2548⟩,Z3604⟩,⟨⟨Z896,Z5081,Z896,Z896⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6656,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R (R Z2776 u38 38) u53 53) u56 56),Z7736,(R (R (R Z2776 u38 38) u53 53) u56 56),(R (R (R Z2776 u38 38) u53 53) u56 56)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z906,(R Z5093 u86 86),Z906,Z906⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z6684 u119 119),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2790,(R Z7743 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R Z295 u69 69),Z4272,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1114,(R (R Z5460 u56 56) u86 86),Z1114,Z1114⟩,⟨(R (R Z2140 u10 10) u44 44),Z6929,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u108 Z600 108),Z4556,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1384 91),Z5970,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2329,Z7364,Z2329,Z2329⟩,Z3353⟩,⟨⟨(R Z749 u7 7),(R (R Z4795 u8 8) u56 56),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1527,Z6390,Z1527,Z1527⟩,⟨(R Z2565 u52 52),(R Z7530 u128 128),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4012 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z945 27),(R Z5144 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1817 u103 103),Z6783,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2929 57),(R (R Z7775 u104 104) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u71 Z385 71),(R Z4336 u86 86),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R Z1222 u8 8),(R Z5507 u86 86),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u74 Z2162 74),Z6972,(R u74 Z2162 74),(R u74 Z2162 74)⟩,Z3160⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4620,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u27 Z1401 27),Z6040,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2377,Z7405,Z2377,Z2377⟩,Z3449⟩,⟨⟨Z783,(R Z4828 u8 8),Z783,Z783⟩,⟨(R u27 Z1558 27),Z6494,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2592,Z7633,Z2592,Z2592⟩,Z3715⟩⟩,⟨⟨⟨Z88,Z4084,Z88,Z88⟩,⟨(R Z1011 u52 52),(R Z5189 u56 56),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6824,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z2949 57),(R (R Z7810 u104 104) u119 119),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4416,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1252,(R Z5747 u56 56),Z1252,Z1252⟩,⟨(R u108 Z2253 108),(R Z7007 u119 119),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3206 u128 128)⟩,⟨⟨Z685,Z4688,Z685,Z685⟩,⟨Z1457,Z6092,Z1457,Z1457⟩,⟨(R Z2430 u103 103),Z7450,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3512⟩,⟨⟨Z811,(R Z4865 u8 8),Z811,Z811⟩,⟨(R u91 Z1597 91),(R Z6566 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2680 116),Z7673,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3763⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4180,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u116 Z1035 116),Z5381,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u39 (R u37 Z1960 37) 39),(R Z6858 u104 104),(R u39 (R u37 Z1960 37) 39),(R u39 (R u37 Z1960 37) 39)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z557 91),Z4492,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u74 Z1350 74),Z5821,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u108 Z2269 108),Z7297,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3268⟩,⟨⟨(R u74 Z709 74),(R Z4758 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1504,Z6314,Z1504,Z1504⟩,⟨(R u108 Z2462 108),(R Z7481 u119 119),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3575⟩,⟨⟨Z828,(R Z4892 u8 8),Z828,Z828⟩,⟨Z1646,(R Z6608 u104 104),Z1646,Z1646⟩,⟨(R u116 Z2697 116),(R Z7704 u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z918,(R Z5099 u86 86),Z918,Z918⟩,⟨Z1761,Z6719,Z1761,Z1761⟩,⟨(R Z2801 u86 86),Z7754,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u71 Z331 71),Z4288,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1174 u7 7) u21 21),(R Z5472 u86 86),(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6937,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u74 Z605 74),Z4572,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1389 91),Z5989,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2348,(R Z7374 u104 104),Z2348,Z2348⟩,Z3373⟩,⟨⟨Z757,(R (R Z4802 u8 8) u86 86),Z757,Z757⟩,⟨Z1533,(R Z6400 u128 128),Z1533,Z1533⟩,⟨Z2574,(R Z7537 u119 119),Z2574,Z2574⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4028 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z970 91),Z5159,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1825,Z6788,Z1825,Z1825⟩,⟨(R u121 Z2933 121),(R Z7786 u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z406,(R (R Z4356 u56 56) u86 86),Z406,Z406⟩,⟨(R (R Z1227 u8 8) u56 56),Z5606,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2194 u44 44),Z6982,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3174⟩,⟨⟨(R Z665 u69 69),Z4640,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1421 91),Z6048,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2381,(R Z7410 u128 128),Z2381,Z2381⟩,Z3465⟩,⟨⟨Z796,(R Z4837 u8 8),Z796,Z796⟩,⟨(R u27 Z1565 27),Z6512,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2618 u52 52),(R Z7644 u104 104),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4108 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,(R Z5215 u86 86),Z1018,Z1018⟩,⟨(R u101 Z1898 101),Z6830,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2953 57),(R (R (R Z7817 u104 104) u119 119) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z508 74),Z4436,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5751,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2257 108),(R Z7013 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3211⟩,⟨⟨(R Z694 u10 10),Z4704,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u85 Z1475 85),Z6252,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2435,Z7456,Z2435,Z2435⟩,Z3546⟩,⟨⟨Z815,(R Z4870 u8 8),Z815,Z815⟩,⟨Z1620,Z6580,Z1620,Z1620⟩,⟨(R u116 Z2685 116),(R Z7680 u119 119),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3783⟩⟩,⟨⟨⟨Z188,Z4212,Z188,Z188⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z5397,(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u39 (R u37 Z1972 37) 39),(R Z6873 u128 128),(R u39 (R u37 Z1972 37) 39),(R u39 (R u37 Z1972 37) 39)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z570,Z4508,Z570,Z570⟩,⟨(R u27 Z1363 27),(R Z5847 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2274 108),Z7304,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3276⟩,⟨⟨Z713,(R (R Z4764 u8 8) u56 56),Z713,Z713⟩,⟨Z1509,Z6338,Z1509,Z1509⟩,⟨(R (R Z2485 u104 104) u128 128),Z7503,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3591⟩,⟨⟨(R u65 Z859 65),Z5065,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1655 u128 128),(R Z6620 u104 104),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u101 Z2734 101),(R Z7721 u119 119),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3980 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z930 u86 86),Z5129,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u39 Z1771 39),Z6728,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R Z2805 u86 86),Z7760,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),Z4304,(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨(R u71 Z1180 71),(R Z5487 u86 86),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u108 Z2154 108),Z6943,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u108 Z609 108),Z4588,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1393 91),Z5994,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2354 u38 38) u45 45),Z7385,(R (R Z2354 u38 38) u45 45),(R (R Z2354 u38 38) u45 45)⟩,Z3380⟩,⟨⟨(R u71 Z764 71),(R (R Z4806 u8 8) u86 86),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1542,Z6458,Z1542,Z1542⟩,⟨(R u116 Z2580 116),(R Z7543 u104 104),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4044 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z979 91),Z5171,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u116 Z1847 116),Z6797,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2939 121),(R Z7794 u119 119),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4372,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1237,(R Z5689 u56 56),Z1237,Z1237⟩,⟨(R u108 Z2201 108),(R Z6993 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3192⟩,⟨⟨(R Z670 u69 69),Z4656,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1425 91),Z6064,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2392,Z7434,Z2392,Z2392⟩,Z3472⟩,⟨⟨(R Z802 u8 8),(R Z4843 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1580 91),(R Z6538 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2630 116),Z7654,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4124,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1026,(R Z5308 u56 56),Z1026,Z1026⟩,⟨(R u101 Z1936 101),(R Z6846 u119 119),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2973 121),(R Z7840 u119 119),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z512,Z4460,Z512,Z512⟩,⟨Z1329,Z5772,Z1329,Z1329⟩,⟨(R u108 Z2261 108),Z7024,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3234⟩,⟨⟨Z701,(R Z4720 u56 56),Z701,Z701⟩,⟨Z1483,(R Z6264 u104 104),Z1483,Z1483⟩,⟨Z2443,(R Z7463 u104 104),Z2443,Z2443⟩,Z3551⟩,⟨⟨Z820,(R Z4876 u8 8),Z820,Z820⟩,⟨Z1626,Z6592,Z1626,Z1626⟩,⟨(R u116 Z2689 116),Z7691,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3810⟩⟩,⟨⟨⟨Z192,Z4232,Z192,Z192⟩,⟨Z1106,(R Z5412 u56 56),Z1106,Z1106⟩,⟨(R u121 Z2102 121),(R (R Z6883 u119 119) u128 128),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4524,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1374 27),Z5851,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2310 101),(R Z7335 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3288 u56 56)⟩,⟨⟨Z717,(R Z4776 u8 8),Z717,Z717⟩,⟨Z1516,Z6358,Z1516,Z1516⟩,⟨Z2537,Z7512,Z2537,Z2537⟩,Z3599⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5076,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6624 u104 104) u119 119),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2753,(R Z7730 u119 119),Z2753,Z2753⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3996 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z934 u86 86),Z5138,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1812 u103 103),Z6770,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z7770 u104 104),(R (R (R Z2909 u104 104) u119 119) u128 128),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z380 71),(R Z4320 u86 86),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1201,(R (R Z5503 u56 56) u86 86),Z1201,Z1201⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z6951 u104 104),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z621,Z4604,Z621,Z621⟩,⟨(R u27 Z1397 27),Z6010,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2369,Z7400,Z2369,Z2369⟩,Z3437⟩,⟨⟨Z773,(R (R Z4811 u8 8) u86 86),Z773,Z773⟩,⟨(R Z1550 u86 86),Z6470,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2584,(R Z7555 u119 119),Z2584,Z2584⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4064 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,(R Z5179 u56 56),Z989,Z989⟩,⟨(R u116 Z1854 116),Z6819,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2945 121),(R Z7805 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z491 74),Z4396,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1247,(R Z5734 u56 56),Z1247,Z1247⟩,⟨Z2222,(R Z7001 u104 104),Z2222,Z2222⟩,Z3202⟩,⟨⟨Z675,Z4672,Z675,Z675⟩,⟨(R u91 Z1429 91),(R Z6072 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2415,(R Z7442 u119 119),Z2415,Z2415⟩,Z3493⟩,⟨⟨Z807,(R (R Z4855 u8 8) u56 56),Z807,Z807⟩,⟨(R u91 Z1590 91),Z6552,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2676 116),(R Z7662 u104 104),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3756⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4156,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u116 Z1030 116),(R Z5348 u56 56),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1940 101),Z6851,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z544 91),Z4476,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u74 Z1345 74),Z5799,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2265 108),(R Z7034 u119 119),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R Z3260 u128 128)⟩,⟨⟨Z705,(R Z4738 u8 8),Z705,Z705⟩,⟨Z1500,Z6302,Z1500,Z1500⟩,⟨Z2450,Z7474,Z2450,Z2450⟩,Z3569⟩,⟨⟨Z824,(R Z4886 u8 8),Z824,Z824⟩,⟨Z1635,(R Z6600 u128 128),Z1635,Z1635⟩,⟨(R u116 Z2693 116),Z7699,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3816⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4252,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1110,(R (R Z5450 u56 56) u86 86),Z1110,Z1110⟩,⟨Z2117,Z6923,Z2117,Z2117⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R u74 Z593 74),(R Z4540 u56 56),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1380 91),(R Z5869 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2317 101),(R Z7354 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3337⟩,⟨⟨Z728,(R Z4782 u8 8),Z728,Z728⟩,⟨Z1521,Z6368,Z1521,Z1521⟩,⟨Z2558,(R Z7523 u104 104),Z2558,Z2558⟩,Z3613⟩,⟨⟨Z898,(R Z5084 u56 56),Z898,Z898⟩,⟨Z1712,Z6664,Z1712,Z1712⟩,⟨(R (R (R Z2777 u38 38) u53 53) u56 56),Z7738,(R (R (R Z2777 u38 38) u53 53) u56 56),(R (R (R Z2777 u38 38) u53 53) u56 56)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z908,(R Z5095 u86 86),Z908,Z908⟩,⟨Z1755,(R Z6688 u128 128),Z1755,Z1755⟩,⟨Z2793,(R Z7745 u104 104),Z2793,Z2793⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z4276,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨Z1115,(R Z5461 u86 86),Z1115,Z1115⟩,⟨(R (R Z2143 u10 10) u44 44),Z6932,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R u74 Z602 74),Z4560,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1385 91),Z5976,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2341,(R Z7368 u119 119),Z2341,Z2341⟩,Z3355⟩,⟨⟨(R u71 Z752 71),(R Z4797 u8 8),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1529,(R Z6394 u119 119),Z1529,Z1529⟩,⟨(R u116 Z2568 116),(R Z7531 u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4016 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z954 27),Z5151,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1818,Z6784,Z1818,Z1818⟩,⟨(R u121 Z2930 121),Z7782,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u71 Z387 71),(R Z4340 u86 86),(R u71 Z387 71),(R u71 Z387 71)⟩,⟨(R Z1223 u56 56),(R Z5508 u86 86),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2170,Z6973,Z2170,Z2170⟩,Z3169⟩,⟨⟨Z647,Z4624,Z647,Z647⟩,⟨(R u27 Z1402 27),Z6042,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2378,Z7406,Z2378,Z2378⟩,Z3456⟩,⟨⟨Z784,(R Z4829 u8 8),Z784,Z784⟩,⟨(R u27 Z1559 27),Z6495,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2594,Z7634,Z2594,Z2594⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4088,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1013 u52 52),Z5190,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1890 101),Z6826,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2950 57),(R (R Z7811 u104 104) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4420,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5748 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2254 108),(R Z7008 u128 128),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R Z3207 u128 128)⟩,⟨⟨Z686,Z4692,Z686,Z686⟩,⟨(R Z1469 u21 21),(R Z6094 u119 119),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2432 u103 103),(R Z7452 u128 128),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3515⟩,⟨⟨Z812,(R Z4866 u8 8),Z812,Z812⟩,⟨(R u91 Z1598 91),(R Z6570 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2681 116),Z7675,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3775⟩⟩,⟨⟨⟨Z172,Z4184,Z172,Z172⟩,⟨Z1036,Z5383,Z1036,Z1036⟩,⟨(R u39 (R u37 Z1961 37) 39),(R Z6860 u104 104),(R u39 (R u37 Z1961 37) 39),(R u39 (R u37 Z1961 37) 39)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z558 91),Z4496,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u74 Z1352 74),(R Z5833 u56 56),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2271 108),Z7298,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3270⟩,⟨⟨(R u74 Z710 74),(R Z4759 u8 8),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1505,(R Z6318 u104 104),Z1505,Z1505⟩,⟨Z2465,(R Z7482 u128 128),Z2465,Z2465⟩,Z3578⟩,⟨⟨Z829,(R (R Z4899 u8 8) u56 56),Z829,Z829⟩,⟨Z1649,(R Z6610 u104 104),Z1649,Z1649⟩,⟨(R u116 Z2698 116),(R Z7707 u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3888,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,(R Z5100 u86 86),Z924,Z924⟩,⟨Z1762,Z6722,Z1762,Z1762⟩,⟨(R Z2802 u86 86),Z7756,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u71 Z332 71),Z4292,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u85 Z1175 85),(R Z5474 u86 86),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2148,(R Z6938 u104 104),Z2148,Z2148⟩,(R u57 Z3118 57)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z4576 u56 56),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1390 91),Z5990,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2350 u38 38) u45 45),(R (R Z7375 u104 104) u119 119),(R (R Z2350 u38 38) u45 45),(R (R Z2350 u38 38) u45 45)⟩,Z3375⟩,⟨⟨(R u71 Z758 71),(R (R Z4803 u8 8) u86 86),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1536,Z6450,Z1536,Z1536⟩,⟨Z2577,(R Z7538 u128 128),Z2577,Z2577⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4032 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z971 91),(R Z5161 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1831,(R Z6791 u119 119),Z1831,Z1831⟩,⟨(R u121 Z2934 121),Z7788,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4360 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1232,Z5616,Z1232,Z1232⟩,⟨(R Z2195 u44 44),Z6983,(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3178⟩,⟨⟨(R Z666 u69 69),Z4644,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1422 91),Z6054,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,Z7424,Z2382,Z2382⟩,Z3469⟩,⟨⟨(R Z798 u8 8),(R Z4839 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1566 27),Z6524,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2619 u52 52),Z7646,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4112,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 Z1019 116),(R Z5221 u86 86),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1899 101),Z6839,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2954 57),Z7834,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z509 74),Z4444,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5752,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2258 108),(R (R Z7014 u104 104) u119 119),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3219⟩,⟨⟨(R u74 Z698 74),Z4708,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1477,Z6254,Z1477,Z1477⟩,⟨Z2437,(R Z7459 u119 119),Z2437,Z2437⟩,Z3547⟩,⟨⟨Z817,(R Z4873 u8 8),Z817,Z817⟩,⟨Z1621,Z6582,Z1621,Z1621⟩,⟨(R u116 Z2686 116),(R Z7686 u128 128),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3784⟩⟩,⟨⟨⟨Z189,Z4220,Z189,Z189⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R Z5399 u56 56),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6875,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z586 u10 10),Z4512,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u27 Z1364 27),(R Z5848 u56 56),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2275 108),(R Z7305 u119 119),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3277⟩,⟨⟨(R u74 Z714 74),(R Z4765 u8 8),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1510,Z6340,Z1510,Z1510⟩,⟨(R u57 Z2490 57),(R Z7504 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3593⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5066,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1656 u128 128),(R (R Z6621 u104 104) u119 119),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7724,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3984 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z931 u86 86),Z5131,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1773,(R Z6729 u119 119),Z1773,Z1773⟩,⟨Z2824,(R Z7761 u119 119),Z2824,Z2824⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u103 103),Z4308,(R (R u71 (R Z349 u69 69) 71) u103 103),(R (R u71 (R Z349 u69 69) 71) u103 103)⟩,⟨(R u71 Z1182 71),(R (R Z5490 u56 56) u86 86),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u108 Z2155 108),(R Z6944 u119 119),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u108 Z610 108),Z4592,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1394,Z5996,Z1394,Z1394⟩,⟨(R Z2355 u38 38),Z7389,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3432⟩,⟨⟨(R u71 Z765 71),(R (R Z4807 u8 8) u86 86),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1545,Z6460,Z1545,Z1545⟩,⟨(R u116 Z2581 116),(R (R Z7544 u104 104) u119 119),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4048 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z980 91),Z5172,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1848,(R Z6798 u104 104),Z1848,Z1848⟩,⟨(R u121 Z2940 121),(R Z7795 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4380,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1244,(R Z5703 u56 56),Z1244,Z1244⟩,⟨(R u108 Z2203 108),Z6995,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3193⟩,⟨⟨Z671,(R Z4660 u56 56),Z671,Z671⟩,⟨(R u91 Z1426 91),Z6066,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2401,Z7435,Z2401,Z2401⟩,Z3475⟩,⟨⟨(R Z803 u8 8),(R Z4846 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1584 91),(R Z6540 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2646 u119 119),Z7657,(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1027,(R Z5316 u86 86),Z1027,Z1027⟩,⟨(R u101 Z1937 101),(R Z6847 u128 128),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2974 121),(R (R Z7842 u119 119) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4464,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1330 u10 10),Z5777,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2262 108),(R Z7025 u119 119),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3253⟩,⟨⟨(R u74 Z702 74),Z4724,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u85 Z1487 85),Z6272,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2444,(R Z7465 u104 104),Z2444,Z2444⟩,Z3563⟩,⟨⟨Z821,(R Z4882 u8 8),Z821,Z821⟩,⟨Z1627,(R Z6594 u119 119),Z1627,Z1627⟩,⟨(R u116 Z2690 116),(R Z7695 u119 119),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3811⟩⟩,⟨⟨⟨Z193,(R Z4240 u56 56),Z193,Z193⟩,⟨Z1107,(R Z5413 u56 56),Z1107,Z1107⟩,⟨(R u121 Z2106 121),Z6917,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z590 u44 44),Z4528,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1377 27),Z5852,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2311 101),Z7343,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3290 u56 56)⟩,⟨⟨Z721,(R Z4777 u8 8),Z721,Z721⟩,⟨Z1518,Z6362,Z1518,Z1518⟩,⟨Z2541,Z7513,Z2541,Z2541⟩,Z3602⟩,⟨⟨Z883,Z5078,Z883,Z883⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6626 u104 104) u128 128),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2771,(R Z7733 u104 104),Z2771,Z2771⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4000 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z935 u86 86),Z5139,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R Z1813 u103 103),(R Z6771 u104 104),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u57 Z2915 57),(R Z7771 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u71 Z381 71),(R Z4324 u86 86),(R u71 Z381 71),(R u71 Z381 71)⟩,⟨Z1202,(R (R Z5504 u56 56) u86 86),Z1202,Z1202⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6953,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R Z4608 u56 56),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u27 Z1398 27),Z6018,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2371,Z7401,Z2371,Z2371⟩,Z3439⟩,⟨⟨Z777,(R (R Z4812 u8 8) u86 86),Z777,Z777⟩,⟨(R Z1551 u86 86),Z6474,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2585,Z7558,Z2585,Z2585⟩,Z3708⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4068,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z995,Z5181,Z995,Z995⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6820,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2946,(R (R Z7806 u104 104) u119 119),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z497 74),Z4404,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1248 u86 86),Z5735,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u108 Z2250 108),Z7003,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3203⟩,⟨⟨Z679,Z4676,Z679,Z679⟩,⟨(R u91 Z1430 91),Z6080,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2418,(R Z7445 u104 104),Z2418,Z2418⟩,Z3495⟩,⟨⟨Z808,(R Z4861 u8 8),Z808,Z808⟩,⟨(R u91 Z1591 91),Z6558,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2677 116),(R Z7664 u104 104),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3758⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4160,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u116 Z1031 116),(R Z5359 u56 56),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1941 101),(R Z6854 u119 119),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z550 91),Z4480,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1346,Z5800,Z1346,Z1346⟩,⟨(R u108 Z2266 108),(R (R Z7036 u119 119) u128 128),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R (R Z3262 u119 119) u128 128)⟩,⟨⟨Z706,(R (R Z4747 u8 8) u56 56),Z706,Z706⟩,⟨Z1501,Z6308,Z1501,Z1501⟩,⟨Z2451,Z7476,Z2451,Z2451⟩,Z3570⟩,⟨⟨Z825,(R Z4887 u8 8),Z825,Z825⟩,⟨Z1640,(R Z6605 u104 104),Z1640,Z1640⟩,⟨(R u116 Z2694 116),Z7700,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3817⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4256 u86 86),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1111,(R Z5454 u86 86),Z1111,Z1111⟩,⟨Z2134,(R Z6924 u104 104),Z2134,Z2134⟩,(R Z3074 u52 52)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4544,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1381 91),(R Z5870 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),Z7356,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3339⟩,⟨⟨Z731,(R Z4783 u8 8),Z731,Z731⟩,⟨Z1522,(R Z6370 u104 104),Z1522,Z1522⟩,⟨Z2560,Z7525,Z2560,Z2560⟩,Z3615⟩,⟨⟨Z901,Z5086,Z901,Z901⟩,⟨Z1726,(R Z6668 u119 119),Z1726,Z1726⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7739 u119 119),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30644 ok30644)
