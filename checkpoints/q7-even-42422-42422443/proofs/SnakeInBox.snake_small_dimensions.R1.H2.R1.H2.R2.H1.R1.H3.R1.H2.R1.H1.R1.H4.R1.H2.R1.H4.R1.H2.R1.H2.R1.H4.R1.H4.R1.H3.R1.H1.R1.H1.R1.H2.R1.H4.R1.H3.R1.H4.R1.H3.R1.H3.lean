import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s16044 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 96764405637168) (lf 57349) (lf 57349)) (node (lf 1564851) (lf 1153024867290447932) (lf 1564851) (lf 1564851)) (lf 13503584177088541573222) (lf 138548935098396)) (node (node (lf 14161240211) (lf 7231790284410349322248) (lf 14161240211) (lf 14161240211)) (lf 4228341791) (lf 8389615675) (lf 139651399532616)) (node (node (lf 121506572230805) (lf 84669777526798) (lf 121506572230805) (lf 121506572230805)) (lf 6107603027) (lf 3547567) (lf 8855337967672552390696)) (node (node (lf 11879653513) (lf 9445795896623801139220) (lf 11879653513) (lf 11879653513)) (lf 53332690001951) (lf 3342667) (lf 806225706286743560))) (node (node (node (lf 89070240841860) (lf 1153024867290767420) (lf 89070240841860) (lf 89070240841860)) (node (lf 12416622761) (lf 990899677543759940) (lf 12416622761) (lf 12416622761)) (lf 62129722499121) (lf 109962437656616)) (node (node (lf 7822230220957885309074) (lf 6936768480020026228744) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11806492703664571351088) (lf 139105067180221) (lf 131956831289446)) (node (node (lf 12953313433) (lf 107758448312334) (lf 12953313433) (lf 12953313433)) (lf 121510330671253) (lf 3326223) (lf 864793394579767354)) (node (node (lf 61027123601455) (lf 8707745992987516633114) (lf 61027123601455) (lf 61027123601455)) (lf 15504023779) (lf 3178861) (lf 98416222961678))) (node (node (node (lf 2617319431) (lf 129750358917200) (lf 2617319431) (lf 2617319431)) (node (lf 9224227824150620029082) (lf 1153042459476607068) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 2056439) (lf 15033794656)) (node (node (lf 10268893321) (lf 8117450172732132589576) (lf 10268893321) (lf 10268893321)) (lf 11953940559313576148996) (lf 140754603131070) (lf 8486258964412544385052)) (node (node (lf 12148121763) (lf 140746079191054) (lf 12148121763) (lf 12148121763)) (lf 16711950537) (lf 3309867) (lf 9150539925943575281722)) (node (node (lf 1369155863667154984) (lf 8707709976285125509168) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 7584145481) (lf 3449251) (lf 12013387790))) (node (node (node (lf 900803497552822404) (lf 7382745139) (lf 900803497552822404) (lf 900803497552822404)) (lf 139101174472891) (lf 16980549861) (lf 123157785346106)) (node (node (lf 102265051635858) (lf 1152996279988240392) (lf 102265051635858) (lf 102265051635858)) (lf 1477224663142137864) (lf 70926889525313) (lf 9150666010240467468316)) (node (node (lf 1026919682631073924) (lf 9445579723841686962196) (lf 1026919682631073924) (lf 1026919682631073924)) (lf 68725987057693) (lf 3375425) (lf 9150666034429723279432)) (node (node (lf 1482805) (lf 9445723854422925869104) (lf 1482805) (lf 1482805)) (lf 893035) (lf 1080949679992627228) (lf 846775146571595802)))) (node (node (node (node (lf 155655) (lf 882808893070671932) (lf 155655) (lf 155655)) (node (lf 2023615) (lf 1062952873400975420) (lf 2023615) (lf 2023615)) (lf 7584211053) (lf 102265185058846)) (node (node (lf 46731190542357) (lf 8707529810309797806088) (lf 46731190542357) (lf 46731190542357)) (lf 12953575599) (lf 17114816699) (lf 123159664394326)) (node (node (lf 14832607389) (lf 990888681219162126) (lf 14832607389) (lf 14832607389)) (lf 1744981) (lf 3227913) (lf 9371954888128416448552)) (node (node (lf 163831125229602) (lf 792718202181648410) (lf 163831125229602) (lf 163831125229602)) (lf 12913288357932669026334) (lf 3293521) (lf 882803942382665736))) (node (node (node (lf 172037) (lf 1112510067393658948) (lf 172037) (lf 172037)) (node (lf 16711688377) (lf 1153029265337073732) (lf 16711688377) (lf 16711688377)) (lf 70926083956785) (lf 126455112319016)) (node (node (lf 2080579607) (lf 792708307516522504) (lf 2080579607) (lf 2080579607)) (lf 141300197728433) (lf 141304224522429) (lf 139654083887216)) (node (node (lf 15100780697) (lf 120952453726222) (lf 15100780697) (lf 15100780697)) (lf 1540295949585891350) (lf 3424537) (lf 1035937877001551944)) (node (node (lf 104465417232550) (lf 1062934181703188506) (lf 104465417232550) (lf 104465417232550)) (lf 7852564549) (lf 3342701) (lf 103358119960590))) (node (node (node (lf 1122439) (lf 7986856016) (lf 1122439) (lf 1122439)) (node (lf 35738222026805) (lf 140746079191134) (lf 35738222026805) (lf 35738222026805)) (lf 9224480056518695862450) (lf 16912842876)) (node (node (lf 10268876937) (lf 9445615746041636225032) (lf 10268876937) (lf 10268876937)) (lf 1026937276696404100) (lf 70927023841393) (lf 837764099160358940)) (node (node (lf 12148088965) (lf 9445426601454356086804) (lf 12148088965) (lf 12148088965)) (lf 1008923978503880856) (lf 3375413) (lf 9371954901322555981888)) (node (node (lf 8855301943827497320616) (lf 882802290296651824) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 6912811049) (lf 3375485) (lf 846775146168942612))) (node (node (node (lf 900812294652502148) (lf 666607512983814152) (lf 900812294652502148) (lf 900812294652502148)) (lf 139101174472885) (lf 16443416757) (lf 139650460008506)) (node (node (lf 51129237069845) (lf 792714901499052046) (lf 51129237069845) (lf 51129237069845)) (lf 13490495625) (lf 70926084087873) (lf 1008900885134966814)) (node (node (lf 11342766215) (lf 8707745989688981749780) (lf 11342766215) (lf 11342766215)) (lf 12839492372788973043740) (lf 3547567) (lf 8855473108646722584676)) (node (node (lf 12685090997) (lf 1062946276465541168) (lf 12685090997) (lf 12685090997)) (lf 1639371844329750628) (lf 138548666662936) (lf 135800021450778)))) (node (node (node (node (lf 548883) (lf 103362079621180) (lf 548883) (lf 548883)) (node (lf 4362543157) (lf 1153024867290693692) (lf 4362543157) (lf 4362543157)) (lf 8657969263) (lf 131951999451166)) (node (node (lf 83418980840616371454885892) (lf 6936669400828223897608) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819325087) (lf 70926889492541) (lf 131956428636256)) (node (node (lf 52228882915343) (lf 882808885621522446) (lf 52228882915343) (lf 52228882915343)) (lf 12544200348022960848916) (lf 3244301) (lf 8855473075661373751336)) (node (node (lf 12685025453) (lf 7231970438291049119770) (lf 12685025453) (lf 12685025453)) (lf 70925010329681) (lf 3424599) (lf 1062947927477813256))) (node (node (node (lf 1122437) (lf 107764152909892) (lf 1122437) (lf 1122437)) (node (lf 1531963) (lf 1062970465587003472) (lf 1531963) (lf 1531963)) (lf 17181843632) (lf 139649252048936)) (node (node (lf 1253401) (lf 7231970428395444469768) (lf 1253401) (lf 1253401)) (lf 17248559281) (lf 139104127525053) (lf 7379400274593406222360)) (node (node (lf 123155906789528) (lf 140746078945294) (lf 123155906789528) (lf 123155906789528)) (lf 15101255881) (lf 3162395) (lf 1080987067414872160)) (node (node (lf 1450033) (lf 990876587799576602) (lf 1450033) (lf 1450033)) (lf 15906676933) (lf 3482023) (lf 7986610190))) (node (node (node (lf 9740061028098481635332) (lf 1062970465587003443) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 68723570860085) (lf 8121131061) (lf 105565196386356)) (node (node (lf 32437673631771) (lf 74774173319176) (lf 32437673631771) (lf 32437673631771)) (lf 14430052487) (lf 70927023808609) (lf 1116987276057837596)) (node (node (lf 15369412781) (lf 8117360107336654782484) (lf 15369412781) (lf 15369412781)) (lf 6241869851) (lf 3408183) (lf 9298276011418640646208)) (node (node (lf 434227) (lf 990888681219424304) (lf 434227) (lf 434227)) (lf 8121000009) (lf 3539325) (lf 1112510064172433428))) (node (node (node (lf 17985404932) (lf 882780298318823432) (lf 17985404932) (lf 17985404932)) (lf 9298023808194401697948) (lf 974935) (lf 136352327729216)) (node (node (lf 4093878293) (lf 1062930883167813646) (lf 4093878293) (lf 4093878293)) (lf 181426532859970) (lf 141304224751809) (lf 837764099965665320)) (node (node (lf 15503515783) (lf 81370169344020) (lf 15503515783) (lf 15503515783)) (lf 138553499295956) (lf 3260741) (lf 9150666050922397696102)) (node (node (lf 516153) (lf 882808887366418492) (lf 516153) (lf 516153)) (lf 139104396091621) (lf 102265050841116) (lf 882803945067020336)))) (node (node (node (node (lf 1335429) (lf 1062952874139287612) (lf 1335429) (lf 1335429)) (node (lf 4362543129) (lf 107759522152516) (lf 4362543129) (lf 4362543129)) (lf 62129856716849) (lf 11544100904)) (node (node (lf 99516071190661) (lf 693629115714191368) (lf 99516071190661) (lf 99516071190661)) (lf 70922862567473) (lf 114852675792889672658419772) (lf 126459138850916)) (node (node (lf 12819095707) (lf 103361475477518) (lf 12819095707) (lf 12819095707)) (lf 14832804037) (lf 3162383) (lf 9298275998224501112872)) (node (node (lf 129754989985965) (lf 9445579727140221845530) (lf 129754989985965) (lf 129754989985965)) (lf 1843421) (lf 3162463) (lf 135798813736968))) (node (node (node (lf 1613957) (lf 135804450734160) (lf 1613957) (lf 1613957)) (node (lf 105016045559963) (lf 7382745168) (lf 105016045559963) (lf 105016045559963)) (lf 2023669) (lf 12886310976)) (node (node (lf 1261038683667218452) (lf 8707709954294892953608) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 811075) (lf 70927023726687) (lf 9372026936926361485336)) (node (node (lf 123158188490904) (lf 1153042459476590606) (lf 123158188490904) (lf 123158188490904)) (lf 16711950549) (lf 3408159) (lf 1144050656337707128)) (node (node (lf 62126769446953) (lf 7231970450385677025328) (lf 62126769446953) (lf 62126769446953)) (lf 8121016421) (lf 3539315) (lf 129749620252686))) (node (node (node (lf 9740205152083657170948) (lf 120958292443228) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 11658900736126696767516) (lf 7852564565) (lf 138550545711156)) (node (node (lf 102815008792731) (lf 990866692194926600) (lf 102815008792731) (lf 102815008792731)) (lf 5436416069) (lf 70927023611969) (lf 8855464061865049227292)) (node (node (lf 1026919682631073954) (lf 7231970434992514236436) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 51133398294557) (lf 3522875) (lf 8855464086054305038408)) (node (node (lf 1482931) (lf 1153018270220681264) (lf 1482931) (lf 1482931)) (lf 8121098281) (lf 15033172035) (lf 1112518860265586708))) (node (node (node (lf 1215997190170861574) (lf 1062924286097997832) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 4362592315) (lf 13872528070710259515448) (lf 123158724870216)) (node (node (lf 10537361557) (lf 882790193923571726) (lf 10537361557) (lf 10537361557)) (lf 184725470445649) (lf 3252619) (lf 1008900885806055464)) (node (node (lf 11879653543) (lf 8707854076080038838292) (lf 11879653543) (lf 11879653543)) (lf 138553297895580) (lf 3162443) (lf 9372081032898448162936)) (node (node (lf 1564857) (lf 990895278289190972) (lf 1564857) (lf 1564857)) (lf 131957302001836) (lf 123155772080156) (lf 96765009969200))))) (node (node (node (node (node (lf 155653) (lf 1153019922709741616) (lf 155653) (lf 155653)) (node (lf 1466535) (lf 8707854098070271393852) (lf 1466535) (lf 1466535)) (lf 13503521126143666995246) (lf 139648446742556)) (node (node (lf 7748434236364146507923) (lf 666607517010395144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243487) (lf 8523833435) (lf 123159530176596)) (node (node (lf 121508719730843) (lf 846773490995822606) (lf 121508719730843) (lf 121508719730843)) (lf 14430150867) (lf 3383707) (lf 9150485872852442087464)) (node (node (lf 12416524425) (lf 1153002877058138132) (lf 12416524425) (lf 12416524425)) (lf 69825498701855) (lf 3178833) (lf 806229004821676040))) (node (node (node (lf 1089541) (lf 107764152664132) (lf 1089541) (lf 1089541)) (node (lf 12416622745) (lf 9445723865418042146884) (lf 12416622745) (lf 12416622745)) (lf 8657969233) (lf 117659019165736)) (node (node (lf 7822230218758660702340) (lf 7231916385199915925512) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953575601) (lf 139105067049149) (lf 136354877866086)) (node (node (lf 15100797081) (lf 1062957271447273486) (lf 15100797081) (lf 15100797081)) (lf 134704470204565) (lf 3227925) (lf 1080966176693944378)) (node (node (lf 61026184060943) (lf 882790196742488090) (lf 61026184060943) (lf 61026184060943)) (lf 1876069) (lf 3195245) (lf 84665818103822))) (node (node (node (lf 1543626759) (lf 135805524607056) (lf 1543626759) (lf 1543626759)) (node (lf 1126003273486450842) (lf 1062970465721352284) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 2056419) (lf 15302230116)) (node (node (lf 10268876937) (lf 882780300064096264) (lf 10268876937) (lf 10268876937)) (lf 11953940565910645915652) (lf 140204511772862) (lf 8855193845887406506012)) (node (node (lf 15369347235) (lf 6936669407425293664276) (lf 15369347235) (lf 15369347235)) (lf 15101141145) (lf 3178801) (lf 9150611983537613340730)) (node (node (lf 132504104607919) (lf 846773494351364144) (lf 132504104607919) (lf 132504104607919)) (lf 7584145449) (lf 3506553) (lf 140754065293326))) (node (node (node (lf 900812293645844612) (lf 140754065293406) (lf 900812293645844612) (lf 900812293645844612)) (lf 139100906021045) (lf 16980549813) (lf 131953878499386)) (node (node (lf 102265185853586) (lf 1062924286232985608) (lf 102265185853586) (lf 102265185853586)) (lf 1646789) (lf 70926621089889) (lf 9298239962830412316700)) (node (node (lf 3154452519) (lf 882786896194338836) (lf 3154452519) (lf 3154452519)) (lf 68725718556701) (lf 3440961) (lf 9372026976508780085344)) (node (node (lf 11363716799950966136882) (lf 1062946276331208752) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 909419) (lf 1008911876090257472) (lf 1112492472388780058)))) (node (node (node (node (lf 286727) (lf 882808889044140092) (lf 286727) (lf 286727)) (node (lf 1368215) (lf 103361475756092) (lf 1368215) (lf 1368215)) (lf 70926084202605) (lf 109961766567966)) (node (node (lf 46732801155093) (lf 666607519023661064) (lf 46732801155093) (lf 46732801155093)) (lf 12953575583) (lf 2072701) (lf 131955757547606)) (node (node (lf 121508719730837) (lf 96763331870734) (lf 121508719730837) (lf 121508719730837)) (lf 46734814781461) (lf 3326217) (lf 8486529186987256873000)) (node (node (lf 163834346455074) (lf 8117360110635189665818) (lf 163834346455074) (lf 163834346455074)) (lf 1843297) (lf 3342673) (lf 1112496869227397128))) (node (node (node (lf 565253) (lf 107764152778820) (lf 565253) (lf 565253)) (node (lf 12416524441) (lf 1062957271581818948) (lf 12416524441) (lf 12416524441)) (lf 141303419347121) (lf 131952670539816)) (node (node (lf 5838675991) (lf 8707655911099364409352) (lf 5838675991) (lf 5838675991)) (lf 17248559293) (lf 139104664527069) (lf 138555109113976)) (node (node (lf 15101075613) (lf 6308888590) (lf 15101075613) (lf 15101075613)) (lf 1761491) (lf 3473689) (lf 1080973873275338824)) (node (node (lf 11812593830) (lf 84669777969178) (lf 11812593830) (lf 11812593830)) (lf 15906676963) (lf 3211631) (lf 107764152565774))) (node (node (node (lf 1368199) (lf 16576790608) (lf 1368199) (lf 1368199)) (lf 35738222026781) (lf 2007157) (lf 105564793733166)) (node (node (lf 12416393353) (lf 990866690986868744) (lf 12416393353) (lf 12416393353)) (lf 125358554259588) (lf 70927023841377) (lf 864785696924631068)) (node (node (lf 15369412777) (lf 6936768486617095995412) (lf 15369412777) (lf 15369412777)) (lf 1117015867253227672) (lf 3391797) (lf 9150666030031676768320)) (node (node (lf 1080961229026328744) (lf 8707746005082144538672) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 8121098341) (lf 3391869) (lf 882803943187972116))) (node (node (node (lf 17985404932) (lf 693629111150690312) (lf 17985404932) (lf 17985404932)) (lf 139100905971869) (lf 991351) (lf 109964048269376)) (node (node (lf 4093878299) (lf 882786895388639246) (lf 4093878299) (lf 4093878299)) (lf 745539) (lf 141304359002361) (lf 1144008873956327454)) (node (node (lf 15503532199) (lf 882786898207604756) (lf 15503532199) (lf 15503532199)) (lf 12839492374438441811996) (lf 3178821) (lf 9150621013826612281444)) (node (node (lf 12416622741) (lf 9445795912016963928112) (lf 12416622741) (lf 12416622741)) (lf 1639378441600868458) (lf 86871887822876) (lf 1062947928685772826)))) (node (node (node (node (lf 548899) (lf 135802303152188) (lf 548899) (lf 548899)) (node (lf 3825639465) (lf 990899676335702084) (lf 3825639465) (lf 3825639465)) (lf 7584211025) (lf 136350046027806)) (node (node (lf 99516071190675) (lf 7231817306008113594376) (lf 99516071190675) (lf 99516071190675)) (lf 17114325179) (lf 70926889361469) (lf 136354475212896)) (node (node (lf 52231030431759) (lf 103359462211598) (lf 52231030431759) (lf 52231030431759)) (lf 12544308438262509764628) (lf 3260685) (lf 9150620980841263448104)) (node (node (lf 15906250925) (lf 846761397710192666) (lf 15906250925) (lf 15906250925)) (lf 70925010313297) (lf 3195229) (lf 1112518859460280328))) (node (node (node (lf 13221568645) (lf 107760126378052) (lf 13221568645) (lf 13221568645)) (node (lf 4094124059) (lf 120953661784144) (lf 4094124059) (lf 4094124059)) (lf 958547) (lf 11678351406)) (node (node (lf 13745439023113) (lf 846751502105542664) (lf 13745439023113) (lf 13745439023113)) (lf 9445602264933595545776) (lf 9445872513900345131228) (lf 900814493675225112)) (node (node (lf 1008911880251736216) (lf 120952588042254) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 16711868617) (lf 3195163) (lf 1144037462198173792)) (node (node (lf 35737416622121) (lf 9445723842328297963546) (lf 35737416622121) (lf 35737416622121)) (lf 1099008066820260036) (lf 3359091) (lf 16576544782))) (node (node (node (lf 9740205143286557491204) (lf 1062970470351863900) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 68723570860061) (lf 8389566565) (lf 109963242962996)) (node (node (lf 50031738724379) (lf 1152996279988125704) (lf 50031738724379) (lf 50031738724379)) (lf 15503794311) (lf 70927023808577) (lf 7379508363183486566428)) (node (node (lf 15369347205) (lf 8707655917696434176020) (lf 15369347205) (lf 15369347205)) (lf 6376087579) (lf 3424567) (lf 9372062987713613070400)) (node (node (lf 483379) (lf 96763332132912) (lf 483379) (lf 483379)) (lf 8120999977) (lf 3383707) (lf 1062930883168067604))) (node (node (node (lf 148436083138566) (lf 74772159512584) (lf 148436083138566) (lf 148436083138566)) (lf 9298023808194401632412) (lf 2040055) (lf 138551351017536)) (node (node (lf 6241361941) (lf 81371242594318) (lf 6241361941) (lf 6241361941)) (lf 1513271053890756680) (lf 9482770506746634698944) (lf 864785697729937448)) (node (node (lf 1384489) (lf 1062930883168305172) (lf 1384489) (lf 1384489)) (lf 123160135106716) (lf 3342661) (lf 9298276037806919712880)) (node (node (lf 466967) (lf 8707746011679214305340) (lf 466967) (lf 466967)) (lf 139104127590573) (lf 105563585773596) (lf 98418102501424)))) (node (node (node (node (lf 1204359) (lf 103361475477555) (lf 1204359) (lf 1204359)) (node (lf 3825541145) (lf 1153029265336959044) (lf 3825541145) (lf 3825541145)) (lf 8657969261) (lf 95668786282536)) (node (node (lf 117110136316053) (lf 8707556831907562078216) (lf 117110136316053) (lf 117110136316053)) (lf 11806492703664705601592) (lf 114852675792889672658288700) (lf 131956697071716)) (node (node (lf 104464276209814) (lf 1153024867290284046) (lf 104464276209814) (lf 104464276209814)) (lf 16443482325) (lf 3211535) (lf 9372080988917983051816)) (node (node (lf 1433647) (lf 882790194729222170) (lf 1433647) (lf 1433647)) (lf 17248821469) (lf 3318163) (lf 1153019920025387016))) (node (node (node (lf 1105927) (lf 16576659536) (lf 1105927) (lf 1105927)) (node (lf 138001394393243) (lf 129749754937424) (lf 138001394393243) (lf 138001394393243)) (lf 2056437) (lf 13423181896)) (node (node (lf 1261038683667218440) (lf 846751504118808584) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 1613893) (lf 115457138711704186634616894) (lf 774711505353768988)) (node (node (lf 1368227) (lf 129749620604942) (lf 1368227) (lf 1368227)) (lf 16711852233) (lf 3440927) (lf 9372026952319524274228)) (node (node (lf 1369155862660497448) (lf 846773492338098224) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 6913040457) (lf 3252619) (lf 129754385448974))) (node (node (node (lf 92919001325703) (lf 1153042462899437660) (lf 92919001325703) (lf 92919001325703)) (lf 11658900734477227950108) (lf 7852433461) (lf 105565599039546)) (node (node (lf 837756402579759250) (lf 9445723832432693313544) (lf 837756402579759250) (lf 837756402579759250)) (lf 44535120437257) (lf 70926889590897) (lf 9150611967044938924060)) (node (node (lf 1026915284316078212) (lf 846758099175309332) (lf 1026915284316078212) (lf 1026915284316078212)) (lf 68725718605853) (lf 3277117) (lf 9150611991234194735176)) (node (node (lf 1532083) (lf 990888681353740336) (lf 1532083) (lf 1532083)) (lf 7583899689) (lf 711654507528044572) (lf 81371242848276))) (node (node (node (lf 1812111379) (lf 74774172778504) (lf 1812111379) (lf 1812111379)) (lf 4362592303) (lf 1153058410315284664) (lf 131954818023496)) (node (node (lf 12684861595) (lf 84667764260878) (lf 12684861595) (lf 12684861595)) (lf 1513271053890756680) (lf 3318163) (lf 7822257249148155150376)) (node (node (lf 11342766217) (lf 990873289264693268) (lf 11342766217) (lf 11342766217)) (lf 1135030266232471708) (lf 3195211) (lf 98416223772692)) (node (node (lf 1515687) (lf 103360401899580) (lf 1515687) (lf 1515687)) (lf 138554573168812) (lf 125354795368476) (lf 1062946276330856496))))) (node (node (node (node (node (lf 286725) (lf 1153057306105086000) (lf 286725) (lf 286725)) (node (lf 1466519) (lf 990895279497248828) (lf 1466519) (lf 1466519)) (lf 13503584177088541573166) (lf 92369580261406)) (node (node (lf 1220629) (lf 8117233999950018412552) (lf 1220629) (lf 1220629)) (lf 8523341855) (lf 17114833147) (lf 131955623329876)) (node (node (lf 12684861589) (lf 882802288551657486) (lf 12684861589) (lf 12684861589)) (lf 14295916691) (lf 3178761) (lf 8855401018067335692328)) (node (node (lf 101716705222793) (lf 6936768489915630878746) (lf 101716705222793) (lf 101716705222793)) (lf 69825364451359) (lf 3211601) (lf 806241099449761800))) (node (node (node (lf 73733) (lf 135802840023108) (lf 73733) (lf 73733)) (node (lf 16711622837) (lf 1062957271447486532) (lf 16711622837) (lf 16711622837)) (lf 8657969201) (lf 123156577386536)) (node (node (lf 7822230220957683957892) (lf 792708306576998408) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 17248559295) (lf 141304224653533) (lf 136355548954736)) (node (node (lf 15101075615) (lf 107759522054158) (lf 15101075615) (lf 15101075615)) (lf 9003002017000365523092) (lf 3375385) (lf 1080969475228827712)) (node (node (lf 4228243471) (lf 9445615755937240875034) (lf 4228243471) (lf 4228243471)) (lf 6778806341) (lf 3244397) (lf 96760446189582))) (node (node (node (lf 10134560903) (lf 7382630451) (lf 10134560903) (lf 10134560903)) (node (lf 1126004372998078618) (lf 1153042459476738140) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 2056371) (lf 16107536496)) (node (node (lf 12416393365) (lf 8707745983091911983112) (lf 12416393365) (lf 12416393365)) (lf 116561655931012) (lf 2105473) (lf 9150341751067296202780)) (node (node (lf 12148121769) (lf 7231817312605183361044) (lf 12148121769) (lf 12148121769)) (lf 16711753881) (lf 3211569) (lf 8855446067257749012544)) (node (node (lf 132504104607917) (lf 882802289357127728) (lf 132504104607917) (lf 132504104607917)) (lf 8121016393) (lf 3187075) (lf 1112473780288176148))) (node (node (node (lf 7379454317793297612932) (lf 129749754937395) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 106115557138605) (lf 16443547861) (lf 136351925076026)) (node (node (lf 1286173) (lf 9445795890026731372552) (lf 1286173) (lf 1286173)) (lf 13490495625) (lf 70926621089857) (lf 7822176178857304195102)) (node (node (lf 6912548903) (lf 8117450179329202356244) (lf 6912548903) (lf 6912548903)) (lf 12839366271999406669852) (lf 3506497) (lf 9372063005305799114848)) (node (node (lf 93091568025198314593337364) (lf 96764405989424) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1941613) (lf 1080987063388209219) (lf 882803943590625306)))) (node (node (node (node (lf 548871) (lf 103359462211635) (lf 548871) (lf 548871)) (node (lf 2023591) (lf 1153024867290562620) (lf 2023591) (lf 2023591)) (lf 62129856946257) (lf 117658348077086)) (node (node (lf 46732801187861) (lf 9445399573259522048008) (lf 46732801187861) (lf 46732801187861)) (lf 17114341567) (lf 68727732019293) (lf 136353804124246)) (node (node (lf 990895282651873428) (lf 1062946276330831886) (lf 990895282651873428) (lf 990895282651873428)) (lf 51132995510293) (lf 3178765) (lf 8855464068462118993960)) (node (node (lf 163834346553390) (lf 8707655920994969059354) (lf 163834346553390) (lf 163834346553390)) (lf 53332690051153) (lf 3539285) (lf 98415418146824))) (node (node (node (lf 4630683653) (lf 1062957276212330564) (lf 4630683653) (lf 4630683653)) (node (lf 16711622825) (lf 9445795923012080205892) (lf 16711622825) (lf 16711622825)) (lf 17181843692) (lf 136350717116456)) (node (node (lf 5838725143) (lf 792708308590264328) (lf 5838725143) (lf 5838725143)) (lf 12953526449) (lf 139104664527037) (lf 139654620758136)) (node (node (lf 15101075609) (lf 129749620490254) (lf 15101075609) (lf 15101075609)) (lf 14430150857) (lf 3490073) (lf 1008923975818674262)) (node (node (lf 12752126127) (lf 990876586725834778) (lf 12752126127) (lf 12752126127)) (lf 15369789637) (lf 3285391) (lf 5369126926))) (node (node (node (lf 1122313) (lf 140749501890640) (lf 1122313) (lf 1122313)) (lf 68723839311931) (lf 8389599349) (lf 131953073193006)) (node (node (lf 1253513) (lf 74773099577352) (lf 1253513) (lf 1253513)) (lf 1761481) (lf 70927023841345) (lf 1008900885000749084)) (node (node (lf 15369314437) (lf 7231916391796985692180) (lf 15369314437) (lf 15369314437)) (lf 1117015867118911640) (lf 3522869) (lf 9298239982621621616704)) (node (node (lf 1080969475564863656) (lf 882802291370393648) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 7584129097) (lf 3416479) (lf 1112496870032703508))) (node (node (node (lf 2195460) (lf 792708304429236232) (lf 2195460) (lf 2195460)) (lf 7084401006900703232156) (lf 1040503) (lf 123158187999296)) (node (node (lf 6241361947) (lf 81369229328398) (lf 6241361947) (lf 6241361947)) (lf 876611) (lf 141304358904001) (lf 9150539910550412492830)) (node (node (lf 15503515811) (lf 9445615752638705991700) (lf 15503515811) (lf 15503515811)) (lf 139103322218653) (lf 3195205) (lf 9150666049822886068324)) (node (node (lf 12685058197) (lf 882808886426894396) (lf 12685058197) (lf 12685058197)) (lf 1639378441399517284) (lf 92369446043676) (lf 84669777731610)))) (node (node (node (node (lf 1106053) (lf 990895284127760444) (lf 1106053) (lf 1106053)) (node (lf 3825639449) (lf 107758448410692) (lf 3825639449) (lf 3825639449)) (lf 7584210993) (lf 138549069316126)) (node (node (lf 117108525670547) (lf 693629114774667272) (lf 117108525670547) (lf 117108525670547)) (lf 17114325151) (lf 68727329366109) (lf 138553498501216)) (node (node (lf 10551960982613777399830) (lf 103360401735694) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 14832804051) (lf 3293453) (lf 9150666016837537234984)) (node (node (lf 130304812916909) (lf 8117414153830718210074) (lf 130304812916909) (lf 130304812916909)) (lf 1585337444088922204) (lf 3277149) (lf 74774173081608))) (node (node (node (lf 1220741) (lf 1153057307447263300) (lf 1220741) (lf 1220741)) (node (lf 8254890043) (lf 1153042459476590672) (lf 8254890043) (lf 8254890043)) (lf 1007699) (lf 12081004596)) (node (node (lf 31337759285257) (lf 8117414143935113560072) (lf 31337759285257) (lf 31337759285257)) (lf 565315) (lf 9445872513900345000124) (lf 7379508360984463310872)) (node (node (lf 123158188507292) (lf 1062970465587003406) (lf 123158188507292) (lf 123158188507292)) (lf 14430052505) (lf 3277083) (lf 1117024660526923888)) (node (node (lf 62125695688745) (lf 84669778083866) (lf 62125695688745) (lf 62125695688745)) (lf 135255434215590) (lf 3391859) (lf 120952453488654))) (node (node (node (lf 9740205152082650513412) (lf 1062970466325332060) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 35738221977629) (lf 8389566549) (lf 123157382692916)) (node (node (lf 10404368998033204142098) (lf 990866691121184776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1892567) (lf 70927023743073) (lf 8855337961075482624028)) (node (node (lf 15369412741) (lf 792714905660030996) (lf 15369412741) (lf 15369412741)) (lf 1810525) (lf 3359035) (lf 9372081002112122585152)) (node (node (lf 417827) (lf 1062946276331094064) (lf 417827) (lf 417827)) (lf 6778593321) (lf 3441023) (lf 1062947928283119636))) (node (node (node (lf 148437156880390) (lf 990866690986328072) (lf 148437156880390) (lf 148437156880390)) (lf 9298010295745849426076) (lf 2089207) (lf 139650862661696)) (node (node (lf 51131384569877) (lf 1153002877057400846) (lf 51131384569877) (lf 51131384569877)) (lf 184724396580936) (lf 9482770504547611443392) (lf 900814494748966952)) (node (node (lf 2751782921) (lf 81371243085844) (lf 2751782921) (lf 2751782921)) (lf 1135030266232471708) (lf 3457353) (lf 9372063014101892137072)) (node (node (lf 93696104730989123072213014) (lf 882808888440160316) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 138554573168868) (lf 109961632350236) (lf 990890336124108848)))) (node (node (node (node (lf 1335431) (lf 103366106398780) (lf 1335431) (lf 1335431)) (node (lf 8120639529) (lf 990899676470018116) (lf 8120639529) (lf 8120639529)) (lf 7584194641) (lf 102265856147496)) (node (node (lf 6641530511650192507012) (lf 693629116787933192) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11806492703664705601584) (lf 141304224768237) (lf 136354743648356)) (node (node (lf 12953313437) (lf 107757508788238) (lf 12953313437) (lf 12953313437)) (lf 14832803989) (lf 3244303) (lf 837768498280611892)) (node (node (lf 3288719375) (lf 8117450182627737239578) (lf 3288719375) (lf 3288719375)) (lf 2105569) (lf 3490145) (lf 1153057303420731400))) (node (node (node (lf 1006706695) (lf 129749620490291) (lf 1006706695) (lf 1006706695)) (node (lf 855787295844221082) (lf 1153051255569743952) (lf 855787295844221082) (lf 855787295844221082)) (lf 2007251) (lf 14228488276)) (node (node (lf 1261038683667202056) (lf 9445579717244617195528) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 55531042054213) (lf 140754603163894) (lf 7379454319987958022172)) (node (node (lf 1859747) (lf 140746079059982) (lf 1859747) (lf 1859747)) (lf 14295834777) (lf 3162411) (lf 8412670162993851039802)) (node (node (lf 1369155863667154990) (lf 8117414165925346115632) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 6913040425) (lf 3408249) (lf 129750358917134))) (node (node (node (lf 92919001325701) (lf 1153057309057876060) (lf 92919001325701) (lf 92919001325701)) (lf 11658900736126696718364) (lf 16980582645) (lf 109963645616186)) (node (node (lf 86871888846994) (lf 1062924286098653192) (lf 86871888846994) (lf 86871888846994)) (lf 4899512329) (lf 70926889590881) (lf 8855473069064303984668)) (node (node (lf 1026919682362589316) (lf 8117414150532183326740) (lf 1026919682362589316) (lf 1026919682362589316)) (lf 68725987057749) (lf 3309885) (lf 8855473093253559795784)) (node (node (lf 1466531) (lf 8707854091473201627184) (lf 1466531) (lf 1466531)) (lf 8120770601) (lf 864776894858919964) (lf 98416223698964))) (node (node (node (lf 10403094675) (lf 5682263782215928414216) (lf 10403094675) (lf 10403094675)) (lf 4362592287) (lf 8523849851) (lf 136352864600136)) (node (node (lf 14832345243) (lf 990876586591076366) (lf 14832345243) (lf 14832345243)) (lf 1728595) (lf 3416479) (lf 8412616109902717845544)) (node (node (lf 97318121824393) (lf 9445723839029763080212) (lf 97318121824393) (lf 97318121824393)) (lf 69825498701915) (lf 3260747) (lf 74770213355528)) (node (node (lf 1515671) (lf 1062952873400860732) (lf 1515671) (lf 1515671)) (lf 138554371768492) (lf 131951865233436) (lf 1062947930162167856))))) (node (node (node (node (node (lf 548869) (lf 882808885621522483) (lf 548869) (lf 548869)) (node (lf 1564839) (lf 9445723861019995635772) (lf 1564839) (lf 1564839)) (lf 1974385) (lf 11544018974)) (node (node (lf 29139004497941) (lf 666607517949919240) (lf 29139004497941) (lf 29139004497941)) (lf 12953575611) (lf 16980598971) (lf 138552693194836)) (node (node (lf 14832345237) (lf 96762392346638) (lf 14832345237) (lf 14832345237)) (lf 117661972979858) (lf 3211529) (lf 9298167911833444024360)) (node (node (lf 828759099802173576) (lf 7231916395095520575514) (lf 828759099802173576) (lf 828759099802173576)) (lf 69825364418591) (lf 3244369) (lf 846775145363636232))) (node (node (node (lf 4630585349) (lf 990899682174271556) (lf 4630585349) (lf 4630585349)) (node (lf 12953526441) (lf 107759522267204) (lf 12953526441) (lf 12953526441)) (lf 7583965233) (lf 125355600674856)) (node (node (lf 7822230220957885309060) (lf 8117360100739585015816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12953559217) (lf 141304224653501) (lf 138554572243056)) (node (node (lf 12953297049) (lf 1153029265336860686) (lf 12953297049) (lf 12953297049)) (lf 12618104422856248672278) (lf 3408153) (lf 1008916279237279816)) (node (node (lf 7449468943) (lf 990876586591518746) (lf 7449468943) (lf 7449468943)) (lf 7315693637) (lf 3309933) (lf 98418102239246))) (node (node (node (lf 11208302727) (lf 12013387856) (lf 11208302727) (lf 11208302727)) (node (lf 1548349) (lf 129749754937438) (lf 1548349) (lf 1548349)) (lf 1859763) (lf 16644407416)) (node (node (lf 1253525) (lf 882780301137838088) (lf 1253525) (lf 1253525)) (lf 125357748953220) (lf 70927023841401) (lf 810742501396086812)) (node (node (lf 15369347241) (lf 8117261028144852451348) (lf 15369347241) (lf 15369347241)) (lf 1117015867253227720) (lf 3309873) (lf 9150593972437638709312)) (node (node (lf 132504104607913) (lf 8117450194722365145136) (lf 132504104607913) (lf 132504104607913)) (lf 8121016361) (lf 3219847) (lf 806241100255068180))) (node (node (node (lf 900812294652502150) (lf 140754065293422) (lf 900812294652502150) (lf 900812294652502150)) (lf 106115557138589) (lf 16443547829) (lf 138550948364346)) (node (node (lf 1946378261) (lf 1152996279988371464) (lf 1946378261) (lf 1946378261)) (lf 1646729) (lf 70926620958785) (lf 963864888861179934)) (node (node (lf 11342766243) (lf 882786897133862932) (lf 11342766243) (lf 11342766243)) (lf 12839492374438441861148) (lf 3522881) (lf 9372081019704308629600)) (node (node (lf 11363716797751741530132) (lf 1153018270220795952) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 13429788193594314408036) (lf 131951596797976) (lf 98416626106394)))) (node (node (node (node (lf 286739) (lf 103366106153020) (lf 286739) (lf 286739)) (node (lf 9076653869361316282518) (lf 9445795918614033694780) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 62129856946225) (lf 123155906297886)) (node (node (lf 83418980732527781374738436) (lf 6493947543058389352456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819325103) (lf 70926889492573) (lf 139652339056726)) (node (node (lf 1302559) (lf 1153018270220419086) (lf 1302559) (lf 1302559)) (lf 64327135043605) (lf 3195149) (lf 9150611973642008690728)) (node (node (lf 163834346553378) (lf 9445525683944693301274) (lf 163834346553378) (lf 163834346553378)) (lf 70925010329693) (lf 3359063) (lf 990890333439754248))) (node (node (node (lf 10000343173) (lf 107759522054195) (lf 10000343173) (lf 10000343173)) (node (lf 16711622809) (lf 1153029265337204804) (lf 16711622809) (lf 16711622809)) (lf 16175169712) (lf 138549740404776)) (node (node (lf 14429708439) (lf 9445525674049088651272) (lf 14429708439) (lf 14429708439)) (lf 17248559289) (lf 139104664395965) (lf 139654889193596)) (node (node (lf 105563720745112) (lf 7382630414) (lf 105563720745112) (lf 105563720745112)) (lf 14430150809) (lf 3522841) (lf 1144031964640034902)) (node (node (lf 12752117926) (lf 8707854079378573721626) (lf 12752117926) (lf 12752117926)) (lf 16443613413) (lf 3309935) (lf 12013142030))) (node (node (node (lf 40134926082057) (lf 140754065293392) (lf 40134926082057) (lf 40134926082057)) (lf 33539064504349) (lf 8121131093) (lf 102266661453876)) (node (node (lf 1515673) (lf 1062924286098538504) (lf 1515673) (lf 1515673)) (lf 1892553) (lf 70927023808625) (lf 1080958479038808092)) (node (node (lf 12148121733) (lf 792714903646765076) (lf 12148121733) (lf 12148121733)) (lf 6376104027) (lf 3359031) (lf 9372026958916594040896)) (node (node (lf 1466419) (lf 9445615768031868780592) (lf 1466419) (lf 1466419)) (lf 7584129065) (lf 3441021) (lf 98416223453204))) (node (node (node (lf 2195484) (lf 846751500762988552) (lf 2195484) (lf 2195484)) (lf 9298023808194401697964) (lf 974951) (lf 131954281152576)) (node (node (lf 51131384569883) (lf 81370168852494) (lf 51131384569883) (lf 51131384569883)) (lf 876635) (lf 141304224751841) (lf 810742502201393192)) (node (node (lf 15503581351) (lf 990873288056635412) (lf 15503581351) (lf 15503581351)) (lf 139103053717661) (lf 3227973) (lf 9298276031209849946212)) (node (node (lf 9002857885867424759956) (lf 8117450201319434911804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1639378441600868452) (lf 11544002588) (lf 98416626352154)))) (node (node (node (node (lf 1204357) (lf 1062952873400696883) (lf 1204357) (lf 1204357)) (node (lf 4362543145) (lf 1062957271447371844) (lf 4362543145) (lf 4362543145)) (lf 70926084202577) (lf 139648580960286)) (node (node (lf 99516339658901) (lf 8117261021547782684680) (lf 99516339658901) (lf 99516339658901)) (lf 1581121) (lf 68726792364093) (lf 139653010145376)) (node (node (lf 10671579287) (lf 1062952873400696846) (lf 10671579287) (lf 10671579287)) (lf 117112149942421) (lf 3326221) (lf 9372026945722454507560)) (node (node (lf 15906349229) (lf 8707709964190497603610) (lf 15906349229) (lf 15906349229)) (lf 17248821469) (lf 3342685) (lf 98415418392584))) (node (node (node (lf 13221666949) (lf 120958292295760) (lf 13221666949) (lf 13221666949)) (node (lf 94905178124558541550665754) (lf 129749620605008) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 111830139851395718072385586) (lf 12483657786)) (node (node (lf 1261021641035644936) (lf 846751503045066760) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 680003) (lf 2089087) (lf 8855446045267516456984)) (node (node (lf 123158188507288) (lf 120953661784078) (lf 123158188507288) (lf 123158188507288)) (lf 15101239497) (lf 3293467) (lf 1144046258291196016)) (node (node (lf 62126769446959) (lf 1153006175593021466) (lf 62126769446959) (lf 62126769446959)) (lf 7584145509) (lf 3424627) (lf 6308651022))) (node (node (node (lf 9740205152083657170950) (lf 120953661784115) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 68723839311925) (lf 8389566517) (lf 131953475846196)) (node (node (lf 10404369013426366930962) (lf 8707854069482969071624) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1646665) (lf 70927023743041) (lf 9150485866255372320796)) (node (node (lf 810742502202294404) (lf 9445525680646158417940) (lf 810742502202294404) (lf 810742502202294404)) (lf 68725987057755) (lf 3391803) (lf 8855446071655795523656)) (node (node (lf 417811) (lf 96764405874736) (lf 417811) (lf 417811)) (lf 8121098313) (lf 11677491246) (lf 1062930883906732052))) (node (node (node (lf 148437157003279) (lf 74773099036680) (lf 148437157003279) (lf 148437157003279)) (lf 9298023808193998979228) (lf 2023655) (lf 117661166649416)) (node (node (lf 6241624093) (lf 846761396367736846) (lf 6241624093) (lf 6241624093)) (lf 184725470322760) (lf 9482761497348356702400) (lf 963864889532268584)) (node (node (lf 3288670217) (lf 1153002877057892372) (lf 3288670217) (lf 3288670217)) (lf 138553499295900) (lf 3539273) (lf 9372081028500401651824)) (node (node (lf 1515699) (lf 9445615774628938547260) (lf 1515699) (lf 1515699)) (lf 1135039063399366828) (lf 116558702215196) (lf 1112510066051481648)))) (node (node (node (node (lf 1335443) (lf 1153024867290284083) (lf 1335443) (lf 1335443)) (node (lf 12953526453) (lf 8707854102468317904964) (lf 12953526453) (lf 12953526453)) (lf 7584194609) (lf 105564391079976)) (node (node (lf 7822122132367603810436) (lf 9445426594857286320136) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11806492703664705568816) (lf 139105067180253) (lf 138553766936676)) (node (node (lf 15100797085) (lf 990899676335603726) (lf 15100797085) (lf 15100797085)) (lf 14295802005) (lf 3293455) (lf 864790096044884020)) (node (node (lf 7449485359) (lf 882790195668746266) (lf 7449485359) (lf 7449485359)) (lf 6913040483) (lf 3514795) (lf 81367283171342))) (node (node (node (lf 1543577607) (lf 129754385449040) (lf 1543577607) (lf 1543577607)) (node (lf 1126004373065261234) (lf 140746079191120) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 2007219) (lf 14362706006)) (node (node (lf 10268893333) (lf 882780299124572168) (lf 10268893333) (lf 10268893333)) (lf 11953868501719538221060) (lf 1153061709118619838) (lf 8412471988117571960860)) (node (node (lf 12148088995) (lf 1153051255569743886) (lf 12148088995) (lf 12148088995)) (lf 16711852185) (lf 3195179) (lf 8486457139288823463994)) (node (node (lf 11216124835161333678120) (lf 846773493277622320) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 8121098343) (lf 3424633) (lf 135805524606990))) (node (node (node (lf 756688309476966532) (lf 129754385449054) (lf 756688309476966532) (lf 756688309476966532)) (lf 106115557187765) (lf 16712114357) (lf 117660227125306)) (node (node (lf 102265185861787) (lf 74774173433864) (lf 102265185861787) (lf 102265185861787)) (lf 5436416009) (lf 70926889590849) (lf 9150620974244193681436)) (node (node (lf 1026919682631024772) (lf 8707709960891962720276) (lf 1026919682631024772) (lf 1026919682631024772)) (lf 53332555767837) (lf 3350935) (lf 9150620998433449492552)) (node (node (lf 1466515) (lf 990888682427482160) (lf 1466515) (lf 1466515)) (lf 7449976939) (lf 900805692213452828) (lf 1153019920830693396))) (node (node (node (lf 10403111059) (lf 6936642379230459625480) (lf 10403111059) (lf 10403111059)) (lf 8523358271) (lf 8389615707) (lf 138551887888456)) (node (node (lf 103914386186389) (lf 1062934181702746126) (lf 103914386186389) (lf 103914386186389)) (lf 5839167571) (lf 3514795) (lf 8486403086197690269736)) (node (node (lf 12416589993) (lf 81371243200532) (lf 12416589993) (lf 12416589993)) (lf 69825498701911) (lf 3293515) (lf 98415417606152)) (node (node (lf 2023609) (lf 103361475641404) (lf 2023609) (lf 2023609)) (lf 62129856929839) (lf 136349911810076) (lf 1062946277069520944))))))
set_option maxRecDepth 524288 in
private def p16044 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bfe03e809e95832b0428d871b15fd2b0657f8b010a1e019c28a8547158206f4581c29715012c06287857d11652bfe03680290056256c53889ec958306742874a8780da000403a45cd833a01da2e5c50d14a614542d783df0346061403a8077070a00342a945c782222a3400480728b8b007c04e418587be068c202417d82fa061410745c1881227fa2dcc0710a1a294c01e8075034e27fa2dbc03d0a1a294c03a40679226019c4dd80e513fa041c4ad802900e21434529851509f616d61f0819d0b6301d4005818a8afb00f427cc19d00e911e601584f888e300a454342bf856a0afa161c2b505850b0615a82c0864f11c419342ff88e20bfa235c46b08f10ca62388328897711b425d41e383a2078a0f3c1d103cd15a60ed8ac08ab315a42ac452f8ad214ba2afc5c10af907d62e081f48a43157c290457b8b8e15ea2bac5b10ae9166e2e685b48b3317342e545578b9a155a2aec59b0ab9154e2e285528aff17142cc44378b7210da2bec5b7086d0bc62be82f08af715ec17845798afe0bc22a9c57905e107d62a981f48aa315440fa45a5856a0b741d380270b49299601982c68a630b7453244bd88ea12f2122c1db0489130e23a84c2898311d4260408383be020a0f7c1d903dd0ed623b83b48a1f26ec033c813101e244c29880e50a1e2bec4ad80e700ce264a57dc049018600bc17380608a1f244c29880e5116600f40128afb0a1e01f457f80dc95d3083c06281eb0139145e2b685068a1f14c407288b312b62adc4f68025007a01b416e850f0b8e141c28b855f0ae60ad457482be956f0e6455b4afb9226264c4598025007a27ec0888afa959b0ad45664aa185c62a8257fc10f15f701cc570851a8a6314c457c8afa80cf0b9c1cc80cd00ce04c40c2817d0232045c1074afd8302017a57dc8b315f60e6455b82dd13d92bee459803d004a01ac28785c707322b7a57cc04905ce033457bc03100c114c6083895b005203f44c9807b00d614342e28531151a27ea2d7c59b0b5d2bd618c82ca95e70e8c1f08a9e95e312e42024aef819a04e2576c03306322bae17482c495c3171c5704ae98112014a573c2d715b92b96156804495c700d40ad4ae18a1e01b256fc5070a36014c03980b1021e04c2022c045008e083a2d2c2c10b4a0fa256ec0cd15b70604033450b8abe142a034c5850e3601aa033c067002a01a256cc31900720b1252dc49706cd05860fa843714b615420acc16100320562534c01f014526b6283871b8b8e143a2d6c039058d16562ca85ad0ae11c6607580f713590706012817700da29a40e047078e321c1c268871a95af19d433684d10ce109060ed824095ab030c0984ad3819a04da568c0f7146116d62da8436959f00740ad4acd80560e9c27c4acb86ca164c2c2405986120de202bc0590002015a2ddc0910a4716ec29145918b82164211fc1db047d2b261cb8376958f08cc06b4ac58162027a561c1990d9d2b06243823e957f0e3c1b34abd833219122adc5ad0ab52aee2af8516957303ac0374ab786320dca2c9c5c70b252ad603e80dc956700940364ab186122512557c10902712a1e0738a86955b009402a45358b5a14d2551caa300d92aae0638aa9863e027a553c49701ee0fac2cf806e855f0a94157820e954b01ac551c59f07d529b6012817714d9151e2cd8546928b00ac4a24aa1806e0c841624a9f805201c42cf83e88b4f166c2d342c980720b222b1c4750526158a25fc475097d08b61168186812f076404b822303dd08f60ed823c8a33014c28c85c50a092a760fe81f9023516062c082f0953715b42c24a9980562a5e0368a9585ea2a4e28b855f0b152a461cc8376847b0a4411e45098b7614222d1c5c70b4508de0e980d1046d2a3e0e98236951b0d4c08880d49517174c036456d8b8e15b213dc21904f52a26286806a950f01ec03580d5150b293c286494580d60afc2e9c5170abe15ca2aac0c900c113f62e9855483cb03b44a24087810e13f40f24a83819a0182296c4730a592a06066813294ff0c542244a7d820e0dca53dc473045a14b253cc20703f2061a23dc473045a11ea2a6c47308f51406280854c83cb07440f24a7788ea121425e4a7583b209a410f846303dd16fe2e085be92bb118425a4943928603b44ae4a7388c612d22b3c5010acd16ce066805e8a5314a405d454b88e6117c112847a8173022c05c45038a0616cc21b45278a4e17342a54563891212fa27ec54b09fa149c05c454f817207d42a785248a5314a42e085628a5b117423d44ff89fe14b22c7c3e107d506b62e9858e835706ac10381ac8ee70e6406381070271090e0ed848704850a7e0ed823c84f709ec14f81f50a9e15823a5c74b0ee613343ba4a71820e0c841b9446588ca0eca115c22b030d16962d2856f8b7615ba113c227030e29be10382b294db01b4535c1bb14d3143c2e3854494cf107c531453d8b8a14f2532c2b5074e009c16044f980da144427c856f0581298e1d383e894c3144c2a0c5ad0b2913ee27d85408a7f171c29f4a5f834601d2526ca4d0a7d29761f1819f0315296e2e685b494b3103c1f4454f8ba6153a52bc53d0b8a143252ac50d14a7171428c4a518182083a527c5c50a6114ce2998a4d8b8e146a2cfc5a70b3614522cec59f0b390bfe17f8326949711dc0b5820e876f0edc3b883cf0e250ede1db83bd0e29) (ReplayFast.packedGroup 6 0x1c6c2b78585057e0bd4184838b06e92d1e38d8a53168e01aa2cac59506d12d3e1ce82ab02712d362ca836496972a4c17c450f8a1e03725a4c5150a3e01b45a3c00100e52d161f0818e96872a6c15f4b4181da2cfe015806a967b05bc1da49f9806e27e200ec015003a057a59dc34f0af12ce622a8363093509fe13f829a84fb09f414d4b378ade161c17b4b3585ee162c03a4abf869e2afa599c41305ed2cc61c682f28abf0a54261432381fa0dca0b2c32302c914162af8504961b14fc38d83e100da001458680e081a714fc38d83e10af601bc03680d3000a063a597ca5515812cb615881cc9657157c2c1458b8a42162a594c50b0b152c9e1d8819307f12c961d883f89647167c0364b21952601b258fc02900d92bae57585848a87294c2a14b1d863e028a57ec17303952b6e2858054958b009c15f805306122b124fcc31f13f1299e0ce818894b30f840c5447181c211c406e4a57805a2bf24fdc31913f30b8c16249ed87be29624ddc3e107d9264e1f08a6692b7088c0f745078a0e1c6c584491388120f7c1f444378ab210da409c3e1031e295c03745b980fa00bc18e80c9013d13d627a807288e30a442b4437b807a014a0dfcb1900d5019e2e9804680cb0444238404380ce0334489881313da00ac58e80670b722b6c4dd81bf12b600bc0ce804313f20124032837b132603b4035850d14a627ec581c11100ed0dee03e809d027f04fc01041bf92262b6c4dd881313da00ac15a80670b72010c4fc80f3061a2bd403585150a1a1444289854714a615bc2a0804713f60f541e6834f06ca06741c58077037e043c581404392262b6c4dd881313da2c740338031033a01240328173030626ec01585b900860e641bd830900da145428885470ade06ec15f83cd05850dee1bd834d094a14b256dcb1d15b6019a569c0cd15a52c761738066963701b458cc5d305812a3603d80e715190116066839902720a8c156804515a52c5e1f18ab31576160258ac3a305812c4e1f1857a955300d404f49ff86560c1a033c91313fe019a459c0371551019e45980430b5a27b416e806695c70cfc09c415b803e056a2d6c3b10b59029e57181ee8143029c00b80a095172acc4d68aac93ff0b5c17189ed00ce244a2dbca8b057d019e15a8b1313f22bd44ad80c713fe0ad457a895b006a22cc01e80250b72069c2db807501da146c4c9856d00fa019c15f4b13873222cc01285b913fe069c2e6851b0ada0afc1848372961f0ebc1d58b0e96231c6c5594b0f86ee0dcc24f8a7e95eb03cc1868944955700dc5554a8380720ec457a45b98b7200c42dc804915060b9c2dc45b18a2a143427d8a530b612c2e0058074960b0b941d88a6495ff295c52e4061806603340304afd861a0afa575c71b00dd2ba601c83b105952b560128ac109eb2954038448989ee13d424284c285270a4c24484c294a3105453643a187420ed22dcc9131166039401285b8902300e440849fd8a6a0bc2409c039008620461d882e3058d203e1a880d68197032c528480d8ae6176e55d806a8bab00c40c085b3809216ca2e5c13b035d16de45985b716151706019831f15d50186172804900c1157e52980728a1f04640708569152112ee00d806080f314cc03c4453809200821f5c3e10af5017e022805e86b712ec2af85d4842f00f452f41f5879a0f3c02a41bd81f22ad2021c5c10086244a0c2c50d00dd05f609d802082cb0c5c22440c581e600a403840678612027a031c0f915fd011e18682c28087019c4fc89fd13fe0f7c062810f0086011c4dd81a300da01bc03b80070a36168c2bd835b07d5011e021880f1026018c07280ed01e6264c4ad8119022e01f455988b3018600bc0be805f008e04be01a8ae880c72b54021c10f07be2034408850d0086294c4dd8b0500c6264c076812e80c7203c4098119022e27ec0be834f0aa60ad44f6803300920b94031412f949e0d4457e80d4818b27f44ff83df00ce27e44068811018a26ec0d1804300da000400380750a3627ec094c34f0af5010e0d183df0a2a14342e585a70a8e16bc52983eb037606f40c2840300ea01dc247848d02ca09f410b84bb008607d42ea40c593fa27fc03389f9101e204c287812908a604bc079895b156622cc061802f018904be4078813161601c4011802912b6030c062c181025e0a8c062445383620f7c40688110a2a14342d384fb07d20fac229848f091a280415889fb069e154c00982b9056e10dc2b385db01da03cc4c9895b00fa2c3406d45db8bb61774089829c9603293c1a880d715fb00442a9412981ca04a457e8b0b00e2008c0c0804900bd2bf64fe89ff07be019c4fc85150b4e0fac247839d14012b4e0188afc8a1f019c4fc89fd15a6143c4ff83df0a2a169c1f5848f16012b4e0728ad315ab2c2c0248071004600a44ad80c315f92b4e4ff89fd07be019c4fc85150a1a169c1f5848f14020ac45698ad4961b08c40c74ad594a62b52585c8b3161300940354b07806e0c84165406780ce17062e089fc960b22cc572c03d00e503160978ae500bd02fe05f80c5041d2c0650082b102692b564598ac1807a069c03a45cd807a01d2033c0671225143e559806d116600a456a895a80cf019c2878ab300da22cc01180290056256c4f680c30642029c04f82cb0036052c02f450f9582043c287850d14a61732560c3991581)) (q (ReplayFast.packedGroup 6 0x352032c35300c901ee073807a94d7109c53540dd80260372364c02d0e050f061e086c895230ad457a4047805a011a2bcc0310af12a161cd8b6494cf12c41fe46af8d5a19d426f86ae8b7316e417b471f884e1c7a053c0a702b116e654d82c083ab00ac03685a30a2a0f8c27d81d303aa063a080c1010b71284616c8b50940303f41bb491b89622a4202cc25b00b2024245ec02b10cb0b6442bc4271419211616c82c115362cca40dc2d9166502fe01a80be901f03e408c817d050e04ca3f6c0ed16822a143f640c383da0282017c02f0186018a3f6c1d703a6203a3edc119054604d22d1c5a310891e561718ad885d70e6406682ea8b7700ac0eb81d1018a0c342dd45db806a176a033c02b00ce0312219c41d086517061c982f8817f07b402580bf16b1168e3f681d10b821c6c2d18b1f00da01bc3ed802b01ca20bc3ca885701ee206c430c1ed0c691e56583832107460ec4432841d06f2122c1f745c1917a170416c882e8b8322f42c285c110ca107416f82f90f2a2bb4430838d10ad22f62c285c116f621922e0c91b0fda22f42e0491b880e0bdc16f82d90f2a018441748bd8a2215bc1fc83a3076220bc0158b5e8b832c7c3ed806d156600ac3ca85c1105d16ee07985bb0a21200615a89448fdb22f440081d303aa246c40d819310ca2d1427d851500de2d2458f8ab901ca043c3ed8ab50fd927de1728a64923722f40c88800917b22f427d851512360004036491b917a13e627d851f09f122f60e981d514cd208607d82390232036a40fc34f16a5165e2cb8285957603120c6ca0116420a144fb818d00c222f2142c91b0056207c4108a1108260f8c0d3828496f7107417b4b21831a22f416c806113ed16d62c18a530b0a14fc2da418d831a27dc16e8b2114012b7e01e8ade964306344fb802716422dea5cbc09300412dee5bd803d12352dee5bd8b9712352e661c682f4972f06344fb881f10422e4e0138b6d00d92dee5c9818d13ee246c17b8b7b079e01525bdc02700da16dc288808916f52e5618485b6972706344fb8adb804e2c6a562c10115891ad616e817715b614c2046c08d0d692bf616f867a941f066c57e418d808600940c68a0f172310745b1c2df141b2d8c0364a0781fa2ada4ccca5309f125861a78368831b2a0c5038043141a0e345c8891b007a2a0c50385850b061c6c529818d00e6266408781bd018a25825c8c2df05e906360c6807295b72b6c2b945bd869e154a0bec07d01b5012e025817c8a7b03cc07888b4893713042b1828d04e511a6240849a817b0e0405e409b88d2026c4ad446b8b7e11aa294c1ad0b9102be057811a84fb02a410c852904f90bbe2408a8e831b246c0888a0c801f14f4527818d03120bbc00780d68b3316642de40d586a20354542806e8a0f12a41bb4055804a00f42838054844b08940f7455b81d608cc038825b0ab6144a5c7c4b107f52e360ce84f900ee002c06881888aab00bc2aa4af7819a012457b4b8b81ee01ba535c03d02ee29aa257c4af0891150e27c854303752e2616f82f6970f06740dd4b7f8b9a058c01e8073004a014c054828316fd2e1601e802505ee16142c185870e36294c2848b0900e6014c0728b2f821e02c40994acf965e2aca00ac015159d189634983dd0c492cde16f8aaf807a0bdc594805494d70b7c530c2f716522ab229bc1a314d601ba176c71b01890bae1538aae81bb0bac00882ed01ba08cc29b84fb031d037611980ef01ad01fe03f811701b9176e0f681568af7041415582768af305ec09d815681ab03b406a453594c201ba241c181039911661d783ab08910e7e5a580c4870b0e3417c435b892e0f7c5524301881a0be2142c2b505ee16142c485830ada15ec2d78a53057e0b04201840500ee0c0422c839f09060a141c2835a88670b6459b8b6085e30f8411982f10af214d427d80d7001e2d121b3c02705b60afa189c02b057d0166245805886230d9c2ed859685ff129c1fb41f3862610cc18840b9842a02e205ec0ad05fd02de05e81f3016d082e10581869707171c2864b8184661c8211ac40716c5058611a816096db0b6c01e850d0a22294c284807500e601545b680a90506058c5bfc21b0a9d2df607585c696f714245b64a69806a29a40af406981ce01a254aca9500d52de621182fa8bf717fc2fd83d30bd92dde16d82f496eb106417b4b73806a028c3acc01f02b91c7e16c82f68e270444572470381e201aa37fc10b01411b1e227846a84ab195c33782490cc5092e12a824b0d8e0924365424b84aa092c127871e8d931c4c38183bf0dfd141601e850500a901ee03d80290eb2035a12ac6c90e3a09543904b71821209ca5b7c2c115360bd25b6c2db004e014a5b5c02b00d9146601e851900e92da616c82df0f112d9e31383d90d352d9608484a906e9171e5278a530b8d2d8e38d858505ed2d861d38b5f85b20b020dfc02b037d1d6629a851300e11bf63ac86fc96bb14042e846dd878e1b723afc4fd0b911c4e1ec83c30ebd0f061e083d707b61c4a2dbc02b0b6d2d6e01e805496b300d404e4a6d883e29b23adc2b501e2251223cc2b508f11d663ac875b07b60f34387475b8eb21c541ea876c8eb30f5c1ee83d10e191bf637e875b0eb20f4c3b0475b879e0f643ad46fd8e021c0c1e586fc96af0f7c2a94b5588420be25a9c0f3018a29841b24b518a22) (ReplayFast.packedGroup 6 0x3c403885110ade0b04548893507321efc3dd892d008223fc07e807f0fb605fc2f683cf0ef90106119807b06a624ea01fcacd10f2029448b802b036224b4036871b0b0a00fc49a8b99127500fe015806d0a2215bc160871b0b0a142428a855d0f721efc3de87bb020e04cc47f80eb001e08cc17b8b51084607d41e7848b008200fc02b827b04b104ce0838b44814b02940c08b19005606042368407141a2b344b98a9105d628c2052c36703222b34015806d014a1444284856f058211940998a9117ba28c40eac03d03ea2832099cacd0b6e0644052802b00da14442b782c10746075418482a702122a141cc8bc90a5a04cc11c86cb0d9a1b4427388e4826704245668191014a11942db802b01ce02244d688cf0266226a232c7d311110d9e566836703022c644788a9105d624d21b3cacd032221e4015892d00da16dc28883090a1215bc16083a306ce23c45488935150a24fc2118a0c847300ac03581bf0e3616142888509007a07d417b8acd12e62a4451882b5128a00ac035850d14a601540b985110a1206fc01e83a302b20dec058830900e6043c5d14133959a1e443c9813300fe05fc01582390ade161c40d88e284730b045e582be82ff05fc0bc820e8267046411c8bb082170b0415f83a306122e3a06bcad10085029656682bb020a2f94052817301ae042c4678a3100aa03b406388611351042e0828acd0056042c2b9850b08ca233a06bc2bb020a2f940f682a7159a00ac15a86ff01ae235c063886101422ac444d40d782662c5406b46ff818e1bfa5f2c18101492f8e16083a307f911be23788748faf12941fa41af839207ec0d747d38fa625cc3eb8b9297c303c45014bdf92be03dc4bc4bdd91122a4446b4133807a15ac2b9856f14a6142c2c381328507022415f421b81da171a0d7c1f9035d058e10d803d0b9a01cc0b1828297b701f407c80e08f3f1e7c46a839111b52f6610681ae97770414153813885ff065417f454f87c62eea141c0a90506153a04ec07d01f20272558c0ed15611196015846502e62d6a507c2f7080e283a099c37b05ea01cc058838b0265283e5ad8a0f0b992f5e0cd817303912f0620b82f69757077c5d54b19832200ac15d80a51782039458c4bbb80562eea5eac2a903992e9e0ec81dd02ad042e16082bf07460c2401a819103da042c5c74ac580fa2b1256bc1d9174d11960158bc103da176c1d1801f05822d642b980b10a160dea052c03503da2f042ed801f027a119405244d9896e2b5c26984d90d252f4e07b80eb134d2a260eb80f7151104be07c812e83ab06440ea42f387220bca578c1a715e12f4616e88d295a706440e449fd86a627f45464015830200545694bcf8612122c5e44bc7978e06325e6c8fb01ce23b25e5c3a30612056c0ac8bc904c6038200cc01f003202925e4c39917512e8e1cc8ba2978f03c407b897c825f01f40974bc588160f7c24880f11549027e03e809e9787064402149ad956626b41bd4bc183222bd2236c2a708d92c8e1d18b1a94c72b345738ba5159a0b741f08b2314c610244684b2380562c8a2d2c3df081216923dbc1910f6d2efe01a8062977b0f7c20683e89777069c2d8c5b100d92c2e03685150a1a13ec5298b0b14b12d0e1848a7f96860bda237ca9110d111b60c881cc86b703dc1ad4133821e04ca007c23301d6003c544431b863629fa200c46d08de1002081c10306ed2ee6445830d11b121860f68860976f039c0354bb5881a283258cc07107462c625d9c3df0812298a279c39d09e52ec607e80de975f0e6418e837484c30a1c1308568813f031c18e809e974704245d18ba8975b04f40104bab83b2028a4c9c02b00da264c28a46d987a61b625d4c10906e92e9e10f820e974b00ac21949e9882627a25d1ca7502652e862c28b98813f041c04f40c3820a030a231c09b03de118c1ba4b9f85120aca5cec3df0b790a3614684c08dff0c7437f4b9b804e10ca5c7c0a5003e057a5a6c1770c31295e1a1833d06e126d61e986a4888f1a941d9c3c70d410bc60ec81dd087e111c1d9815c8307060c0bd820e81ff03fc07040ef86a203bc17846ff83da1bfa4c9c5a7132510160cf840490c301f407f8b5882b7005c0ad47ed83b207740af46998d321a6c1df869c8f6f07b408287b5854e09da3d4c30d169a295a3d2c0eb01e221f23d1c9b5072226da3cfc38d072623823bec02b141916ee0ca8b8e8a2f0d4c2a9436783da29a40ac82bd816205cc02b41e985ba23320ebc34f07c6154a0eac17f03d1074e1b582bd05e907460ef81db01c1035e16d803502b2057c0b9801f16b20294058830900ae145c1b3405983aa1eb445e81d500b2064c3d2405983aa21843d481d703a600ac036850d149e01643d180eb01ae0d4c3db40598b761ed401587ad00da1c6c2c285110ade148c28a855d01fa01643cf81010efa0d9c5bb830907160dca02cc1d703a6074407880588b7703dc3f685bb0f461e7c07c85ee90c307543d681d510c21ed4508c4b1021200ac508806c90c307540e885bb10c21e7a5b2c07d01fe00d40f680a492b7119c063895a88f30e8c16c847895370afc54d82fa96bf007c0638b58969716141c24b45806a01f40de807f0232012c0974aa98612031c5544b4196b20cf40524b21969601aa0f4c1e902b12c1e1608a9b17312bd60f68158893729dc24d40d581da))) (q (q (ReplayFast.packedGroup 6 0x161416f8b988f231d4403089f28643142c3c88321122d1e46286875113e627e41cc831913f6257c1918023176e265a190c75113e6293c4fc83990632257c1918a8d132d048e01b8321037a29c409180628eff039455b825d0ef700dc063831f00c51d4616c803f138200ac42b474d807a2cac5bb44f3856213ca285ca0b0a161d342ea89be8e9b142c3a689f1160a1d423bcc3a313ed1d465048751074627b42d085a9122a1dde5298abb03462a1a3a8c50b0e9a27dc4f8474d8056010c20c879086f70bdc594837a8cab0b7c5bd450b8a161d3445b804305be010c012806d137e24540c986548a17010c50488b71416142c16f80428e9b010c45b8a6b12290dae186836a8e8f0b5c548471f9332143225dc01709751c761868b528d9b043c07281308c3f17cc3a5861b8be6187a264c4c90e9617cc30d44c9899e135c26487508c3f13843bc45f389ca134c2f9461b899e131c3a645f389be1dda2dbc02b101a0b0a2cfc4a51591141e0ce8b0a872f03b4584436788320be20f3c2150116079a13ac27506ce1d1c26b876486cf1354274875284eb139427184cf0e91057e01a81ed02bd09b6158818c83bb03b403541d5872e141a0aec62b0c3e06dc30d40a7814e057416b8add16d1057601d803915ce107416f89fb0f1e05743c381d387c22a9a0aec03b03ba076c0ec82a706ce064409980e502be2bcc3c040a7814e00ec53187ab0f82142c3bf80d385ca2b72053c15d0076077c17b87a50b0a069c06980a70fdd057620e803a81a71c6c03780e51619029e38d806d000e034a034c107018e029a01dc03b00d21c7c5b4406980d2167c01d883102ba1fc45ba84190b0a283429f81cf800a29720aec27b0f1200940ea40a7863a0282034c59f0be600ac3d382d900d22a4403681cf03ba076413d819302be00d43c0877b16da1e82034c59f0be61e9c16c81d3005607740ec80a7102a1bfc3f0819302be207401a8b3300d21f22053c26d0b3e17cc3d382d904ea00ac036871b0b0a029c5998858814f0b640e9802b00da1c6c2c28b330a221bfc28485b7061210fc0fb81dd03b607640c980a702ba05cc3ee87ef00ae08cc045871c84eb00ac036871b0b0a2ccc3cb426d8b3e09ec2f941d385b200ac13680e500d61c6c2c28105032a076c0ec82a704de122c13a86cd03a6216c5e0885883a700ac03585110ade0b0438d85850a26150454881d307261f7a3d3c59f0be600ec1d1802b04f62da458d426d83b60764153819504d909d60ca82748be717cc21387a682bb00d40ae82bd17551e9e2cf871f0be6101c3c282db004e1e9c2118803164605743e38a910fae1fd23d3c20303ee061a3c9c4b1175105760ee81d9006a05723c8c2d914191c7e01884528dff03f40e845f385b21df22cfc03b105a1e4c01d882d0f761ff40ce87b90e3d0d9e0ed81d9054e06441364205807a01d4074cb110a3500ee01c89fb0dfe00ec3f5859f040608040fb820510a617cc1b380e9018a14342e3885e8be700e406385f28077074437f803908a61e440ee81df004200ec2cf81db01ca2c242868a5300e6043c07146ff80722c14336c20303ee19b43e98193030d1b360ed81d9032a1b32314c3bf07b218a22cfc0390dfe1eec2cf8b050efd167e16f87a703ba077c0bb859f15151f4e0ee81d90762057237fc0390dfe1eea3dfc3d5079e283213ac1db03b212c408482748f7b0e3440f47b98b0a160c38d8a53150d1e9659a80011419196e01581bf00da03945a846518072065c33642518ca2196c12886728f270b6401f4761804a2e423aec585168e160a180c58306011bfe0c9866c8d9b129c13746cb834e0f8c2d8427b832609ea336c1dd03b20ec40af4655804a1434288871b14a614242c28a0e84f7060413d45f383b2077c58e45db85be17160148a9488a707740ef84528b3f00ec010455d8cc21954124866c8477167c5de40ff80fa08ec07f450b804a2ed2257c4870969128e2e285da88c7088c231446588561192236c58516ed119625283f68753104c1cf4277829609da1b3c7d90faa083a13dc031174d09e6073899484bb2f7c0798be084b7250c07580f7128d0966015856d17c505fe0ca817e84732d4403641d5882628320bfc42b17a9040e258810282c3128c2574133820a07b4136404183da0102085c3c10ec21d741e3870081af17f42f984d70c0502963d2889101ce21fa020c035021500fe2ea803f014a2b34015806d0a2214242b782c10082035c5ee8465007a2a440fa8a0d1461035e052803f00822b342a780d7010a00ac03685110a1214345298133119e210441e89ad02c62d6a099c02b00da14442b782c1159a05fc50640d7810a00ac03685110ade0b0409980f701ae235c42a885116d90106566804108ca00ac03685110ade0b0409980f10b6e0c2c1d483a50a1214542ae830903aa233c420883d135a2d6c1cc80b50166022c0ba8239135203f41ba848b04b6097413c81608473019451b41d581e200ac03685110ade0b0438d8585159a283440d817f879e0154471413380da144428488b903aa010a020cacd010a01040158acd0b6e0c240838133175e031c24580a103c2156a099c035005601b4288856f058214240bf8a0d079e2d6c3c987910266226a0bfc8cf135200f45624041902e206445c8b93008500fe2ea802b159a029448b803f11e2) (ReplayFast.packedGroup 6 0x2fc02d826504b5052602d82ab0a9504fe4bc80e7135d02fe1a2805b04d2099c1a1833504ca097c1238121017b18fc32486370c8e17bc31e86410c0e120426e8b390a5202f204dc1c70bb5025e07680e712f9024e33384dd0cc1020e2fc84dd0bfd017616d877c80b7016c02e81490126020c0b34093847e048409380de80bb0a2c1118093047e026c09f8667047e199402e823f0c3a04b411f8661047e025c111805b040e0acc09083630c12131413685c30b3a0e541c18223012e016c10382b3047e19a427680be827f026c111809700b6081c02e82b3098a048409f836308aa094c240814f0b9e17242df84fd038605b4090861283870a0411b416d84da1b1c0f88a8f01a2181209fc62f018e088c0f784670d3e0f4c355409b81361a1c093812d01360dd4341805d0446025c02d8207056613140938121047e026c1b0813f0dda1d0414080d104a6120454789950ab205f42e881ef0896053a09fc05d06c2088c04b805b040e0acc2628121047e026c226813f043a0f4c1e3816d029e11ac2e7416d8136088c39e873f08ce05b40f7414f84a611a209fc6e50df60a04068825309020884234405d84460174049c45f029d01764ad81270bf5016e0ec80930412016c157854a80b7083c0418097038608ac02e805b027d070e09381c312b617ea145c0c714e90a262fb844f0bfd0a1e35f86c507961b0a13cc6e1079e1b6a136c21d0d8d096e31d864707a2190a107c127041d087e2fc85eb0706180a107c23f01260a2c06f41c3825a070a09ec13d0891070e0728093051608fc06380df0385071e072828706bd05c644b80eb1169042e08581710c2e0dfc30641c5831a142c1c8804282e30e041c1868e8127088c0b88ad68107088c049808283870394231813b8276096c079827882f327bc0b7c0f312b1042e34b8689070e183a04bc0970562152a04cc09902160f041e283dd0e21036e06d816f0d820efc361416f87b21b7206dc6c50dc20f0c36f409792b6025c06d81c50c85025e0b781790396036c0a88b67012d05be04b8179038605bc0e383d90765071e314862a82df0a2423b816f15ad05061e186a28133042c1e0877107921c5204bc0970c8e05e406d814102a2064c0e286db0dfa06143b681c705a602620e3c0db047e1d0c53a876f04a60c8420d826c812f036c04b84670d3905e60a581c701b6088c0ec82a314961a6206dc22301b605e4151820f02e310e40a7c0c703dd04ee078825a81b7049c1588121054604b41d1823f044604ec0e2815b01b6031c0f78a7508c610ec0b8814f066a12fc10f83d3076e0634021850b0e0e0e442638708876f1aec2f98718843f1aac36886650d261ab412984cb031905c61ea83d10c59053e33e83d30c4104ee093812105460e8c11f8223030a11dc56b816f027605c40e5814f02da008406f808383de10f4041416d82da1ad20c2c185076e1db410f876a8d6b05c404c428786c60d84341423f8242049c11f8287156a0a7a11fc223050e07bc21d823e8bb70d7c2fc835d0bed0d7e300868706be1a520b4c3df154d026604c8b9682cf05a40b340378d6a26e42858af9114200dc4de85db1296281c4c285331205176e35a89b90e1e00de35a89b90a162be445085db1296031c01b831f00c6010c3bf89848bb7010c57c88a10a160e342ed46b595f2142c35a89bd00860e3445082db004e1bac4a58b77018e161438d856d03ba0c4c4c28309177d1ba6013805515221ccc03546b592062be445086e90d6a0c82374caf91142010c16d80270dd2261407e859f1386063420b8a0c8dd32be445080430a1614cc088894b0e9a1c2c37447338a2214242868a5316fd1cbe1a7838d0e391c3e55089bc8e1b0e4454c470b894a1e82374c39103191ad65cd80428b6b16d45aa416782ce00820ebc2b503ad0ee657689d086cb1074190423b847601ba10fc3c30e1d06160c2821f0e1a0ee4388421f87a60f1c3b4418587b20efc1e5870a817f0f64331402f804e1ad2016c9e7043e278401689571006201401780ed017d00be57586e913b2087c4f0838d069e00b44ab8185131e01f403785130a820d94184802f115e2ddc55589ce830b061448746e9921e00b44ab80f9131e06162e381848dcf0b6c54c40bf931e03dc03e818d104202fa369cb130b090c065ab8300843f00b44ab8107018e01a43d083990ee604c4134821f0d630a2c159402d805a273c37386d313ce1b9c01689cf13b20ba401986b10f7914ce54685330e251b9e37489e1005a273c3738ad88e5b0e34375c0f30b891ba64f389d9071a22bc2edc0f30bb51b9e01682e3139d1b4e57689e08d630c24162408d8d62022404646b18d62022c369402d93b20b6437389e113b21ba44c7802d073210cc4f5810306460634184875a8dd300b4073890f00d614342e389e68dcf1d1c57b8751115d13ae0ee80ed170508863af8a8e841f0764110820e854313ac53b429d854207c414e45f38be61cb437483870e6517ce2f986e706fe1baa2f9c38107061cba264c4b70e9617cc3a744b7896e1322336c0390cd9116e0148bb683cf116c0f342ff88560bfa3d0c107175d1e5e01d883e817f041405f43218642010a3c8c5090ade07d4160475185ba2a42190c79111720c84501850b0ea2265c3bfc797072d1d463c888b90642280c285875113e61dfc58487978e36)) (q (ReplayFast.packedGroup 6 0x1e1c3cd878305322e02074c03101d21e2410180bc81d300d401880e904061e04033878e840f05341d583f1040d09ae135894d120a261c29989c884d705dc0ae4207890a00d400b82a114ee157c2618293094e12940718207021a04ec06d4203840601340d881f7030e2d32103c207076905262078148835b0ad42c040bb852e101c0dc815c815702ac0d680ba84d313c411442678ace0a72043c21508a2021a132c4a50856097e0c983fa84a7067428383e1000a000427c818a814b029444a423f894e07b40cb857a82ff065c53340a581ca011443e80a5112e03dc448817f047e094c23c8892847f0ec41294019861207b400c823e84a707b45af823e827b12842568ae907620c5c09e823e84730e8c17f417f814a225c44d817f083a0f842c78aa30b4e001c59d889882ff029444b80f71122011443e836109161edc44785b510d50296022887d01ca0292073c399063a29f2052c399063a0dca039c3191791011603980e7008a0214052813f01ca05fc258889517920c64508889282ff225444d8ba5156e224a022c13f01ce00a4078817f008601144c48aed133608e44d4806d083e0e9c28a85110b4e15bc1f78bcf058508e60bf80e5027e03c448d804282ff05fc022c1b1017a039c09f80f101ca0bac3f1804482ff094c0bf8253047204fc073802901e2039412f8aed073626441558aee84bf2bb44d089a5133e0e4412dc06d15262d52129c239027e039c014898d0866094a11cc13f01ce03c411c825b15da264212dc0e501e2039c09f82390052096c57689a3096201b438d858506ce0e2c1bb425b81ce04fc078823904a72bb44c3423982fe284401b417f80522192046c08506120234110834c827f03cc03980e7112e0394042813b134e05fc09f8061133905fe213841d0846262c4d789b3054e0bfc0ca84a704ee05fa09fc0f300e6039c44b89a705b2021409d82e70052033417b85850ada0c4c5b08089135e065c3594073827e01cc0428bcc827f04fc03980e701e203940218239131200f438f8ab284730e643f487e7047226a4531899b00720c640b083ad059508e6258837682c30ddc1b9831502c104fe07980e7134e01ce09f807301e6039c11c8811133908e6073802901e601cc11c82db11fa0dec0448a7e8473104c4d8413f85be01cc0798085027e10740148a0c80e7039407880e700e608e455b8990847303c403982db01ca039c014823914fe02241bd88f684732adc4c882db0866108c190818d094a08e2039c0e5156e0b7c03980e70052094c12d8857130d096e2588399172a2ea2129c39901ce00a4072806d0e362b7c47c8acd11fd01ce073802901ca0a9c12982df073201cc01f88f880e701b42868a53007a26b4597807284a70a9c0ca84b10b3e1ed45b885630b76101c2a582df04a60bdc2c28259133e26941cc839109721d943b384df0e91094e4d187a304b211b211fc19702bd02fe1ef81a70b62001400080bf14b1053e0a789ec82db2b0428f85af0a3a009401e83e3034e0b740b687910805088e25282230cb508f60bb8b36846f0e4c5bc41cf839e01b2114c2290a9908ae22b825703c502e60f38527017108961358a72835b149429581ad0aea0ca417082fd05760c92110c45f044907be06c823c83b30b7c59940d3882e170205ec0a701d2076405e80d300d21f2a069c0a701a603a43c487ab017a1bfc3f28533105502f605e81db03b208dc15381ef01d2029c41180d30f12209c11087cb01e60094245822a844302f411b82a70442111421f81db03b20414063827109660e745dd4237814e03a44138823044220b406987891012125c01280f7045707c44154221814e03a41f2820f8076208a074c20f00761ebc110820f007603a4560884684470e8c3eb4221841e034c01d878c843b0f7c2c0420f94c602f2069c0a7017a09ec0c0803105e1029e05e80d3014d07c61a7838d0621071e52a8ae4814f02f43ca81db03b200e433680a70f2e1e3441b87af07c200f455985150a22169c28481c707d20fb420d848b092e213402182b103df064413741c7804a0e8c0fa87ed154e2f0a05ec7f3007602f420e80ad0f0902f63f980bd007506ee25b861f0ea905b601382dd1582146c28e856d0a120b041de8b5a829f16843bb85a88293068c090c54303760004570854481a30b6c55740bf949a01d2056c2df015902f63f98ba50fe200cc22940ad804a283204dc6590492199a049c03d00da1ccc545408385b60dea02dc05b024207bc0968149017e031c049832f04d2099412f82670556052c1238083013619240a786468137026c04b80df1365024e02d8121025a0524132826704be09a412380930179020e0e380830c01024e05f814b00b60aac09081ef025a0524133825f04d2091c19e816d012617fc1ee85ec812702b433086650cce197c304809306c20e0452040ad815a18141ee8612815b034414081f1015a18920f8c62307ba1a320f7c12d00b6099c134837682db197433b86790c1605b42fa41c7813617dc2f68601051217fc2f884690b3209b20e1c1c30d8a1b5c1ed86e08387070c35e83d70d85070e1ee83d90da9059e2638630822b28740798966817f02fc19f8166815b02b41c0811482db0e040688281015a045608a853b0a7216442ab8327086a070a0b3c05b04ca02fc19e825a829f137432040bf8292) (ReplayFast.packedGroup 6 0xf2c31640c3818e030a053c87f01ee221200ec07d0362029c01c819103da03fc5d683ad003909ee052817181da05c204fc035013d09de0f6810516b1059621b82ee81ff03fc0b28b64827b0ec409e427592122a4447440c3863e030a00bc0170eb109c61f1840484df109c348426d8736040a135c987129a228c08089c682c304240b0426981e613d2127ca5302c504a60948b4a84972a4c5cc4241871a2a5a11cc41d13d103be0778b988457065c57a40c985d2032425d88b2827b065c09e83fc84271084506421184720b020e7c71b0a7e073a077c5c70b05037606e80ee84170ec41fb420781ee296a101c71b0b0a07620bec0f902f9080608880ed09e907ee580858283ef198c2fe824f0cad07c64da869a8157095c0554083804e020a0f4cb9903ae160a055c45701562d7424c41e5855613da0efc3570aa5076e0cf81a7120d07560fe820a83a304240ea414d89ae05320e1c029178906a601582c082f311741344155804e2db20a6c4070c3502e605480b8822b076c0d3819f120903d60fd8a6e815708441154081804a1462035c0c710c1011e01a81ed032e0414251402383be020422c400f822a055407a80ab094e011c16b800f006a053401183b107e60fc4596817901ee2d3403589050a1a294c56089cc82f305e4488803702ee015208ac155015600c40a683b107e60fc459688a30c8a109c45f40f5801e0ec40558155006223040a683f307e22d3459689c6815702ac007803500460ec4245815501ea286c0e88a2281eb0ec400780350046122c08a8a1514260e3c07a41158762011c16b800f084604542c282f3046e287208ac3f1076200d4007820700621c6c2c9811507221d8c0d484b91441045608a8b09118506a601a83b109162afc25c80f312d5055602382d703e103a6211802c8157011c00783b107e60e8c07482cf015504fe09f81e512c902ae023800f006a005c19b8331060e02ac0aa813b0942116409f87d101da1f120aac0e5008e0ec419b8331002e0c1c007838b05ae00d401183a301c2121c22c8155058215ac2b7858705ea212c41d81d71071055641480f30f9902ae02383370662005c1838341001e053423083f101b604ac08f80ab01f612bc07140ab87e20fcc0a68031039a011c16b800f006a0ec41d1810d09421164104820d035206fc135878a808f05540fb81c301560e2c00780350062008c1d8848b074607a407a82dd008e232a0aac1c3001e00d41d8896312de05544b841f7838602ac1c5800f006a008c1d8848b03e203d6509896301ea28520f8c3a300462c6a0e1c0ab006a00c40a6802307620fcc23083f10746070c0f882df03ed074651481d112d907de33d86210846109c1ec867d09de09a40e6802c83e30e2c24581f705b20b042b8856f0a82161c5cc888701e60daa0e1c0ab0716003c018802307620e8c0e188c105b22dba0e1c3f101560e2c007803507620b7c0e189650b8a03c44f784a71446108c33d41c385be02ac1c5802307460b042b7858716ed03d61a780f30621011e079830d069e011a055c0ab01ea00d401183b107e2122c1d181c305be08040f882c10ade161c16f8b9900ce25fa0f8c96b01e607c4513420185be104c42282f70eae16141c6871b018a259a0e1c0f5015600d401880230762122c0e182d903ef220446181d181e607c20e1c0ab01ea00d4018802307620e8c0e188451666220417685848387231c033888a81eb02ac00780350062053401183ab07620fcc1f883a301ea230442288d881eb0b7c0e88b3d05be03d438081770b7228744e3820103920ac451140f58846104c4bd8a21148a06fc25380f1140902ae055800f0062008c1d883a31426232c51982dd058215ac5298ac1125102ae01a83b10156258c05580f502ab00d401880230746220c16e82c10ad6075c4ba40f5806a25c2055c3b1015603d45488a1481eb02ac1d881c307e60e8c1a7830909161c9c1c78155094e010c07a859706d1011e2ca804682ab286c02380f30b2902ae01a84610762003c0e183250606081c0aa8031029a0fcc1f881e901561a441ed86f8815707dc10183dd0d160dfc3ba873b067e084c35c804f0155080e38b837f0e0907de1ed863106fe1bda0f4c1e91429074639586f507861ca20e1c1c30746019a0e1c0230762208c41280f3142a074422c849d0385074600b89fe83870d3c2458a1b071e0c42007c3f1001e0e640a681f7013211dc01a83e504062c3c0e1803b0f9e0744022420386de0b541a342018722108c3ab41f78732003c24f84a5075611cc29681f7045e116418d832b0691076e4e6819d1249003e01883ab001e005c1f981db093e080422c831b13fd08061048bd8801f0e64018800f094a0fc41f9814d039600b400b81db0406081c100864109aa138c39c42018e6a1cdc2688730801f005c258800f01fa11c2007c1b1002e0fc41f9803103b6080c25284b1029a080412181f9001e2e7c0dc4203893e11cc19d845906660c1a100c4b1093e09041f981b107e212940a6800f056607ec0d481b98c8a18640da8632801f12c41f983f1006205542528207029a008c007818d073209d439a872509ce1cc2007c24b06da080400781b902ee1bbc12486f283731c8c37881b90e41003e473889f033e003a100c27505321c920edc4a50962076c0fb82010dfe02f40d882030566)))) (q (q (q (ReplayFast.packedGroup 6 0x26200ac1ab002a015e04a802c802b06ac53b81f101d229ec296864d0c5606e406781150bce00ac2dc804f05d9003e0c983f90036003c00a8a8300b6127c0c9809702f2015c04d845907560e6418d8b0f0656049c1a5409b906a1e743e1816d10cd025e00d8015003e12c402d818d0326025c0a58248812f064c0e6405b803602ec0bc801514ee083202bc2a30302016c5ec81ca804705e4106401f8962127c12180230ad10056408801f01ae064c00d809700ae005405181930376032c32240578326003c4ae844100ae016e15182ad00b5025e0c681930906026c0dd80a30196015c04b809d02e6037c17b85850b061c6c07a80b117b60a1c58440b1978e2c2204ec159030e02e204bc487048615a4539829102b206f40b98bc701be0bdc2c285830e362c2407a4057814606ec0c683a312ba03642438bdb050e03ba00fc0d703260a9c24181bb0036026c051809d0196025c0b980df05ee160c2c380f50a12015c058801f05de00ac5ad893d11ea1cb449c40df928228bc473802b155d025e250822b02b2056c131822501c2025c13c40cb882629244a08a45145e239c065802b0e5a0b4c1e7898305d626da04ec4a1001e0272051ca3f1262028c50d409d8746064c15384830196104c17b85830b0e142407a810b020a07b4099809d057a037a085c2ef0056211207ac8db1192075c47040df8392055c14785ca8197292452280cb145d035e00d80bb02f20a9c130819314ee035c06dc1b50256049406f83070bfe17f4267860281af108c32240bb8326006c53b809b03e102e60e48b3d030902760f6813316b2028404e8245060a082422c40ab818e011a04dca7b035e14b204cca3311a21d444ba4095812a02640cf864c8133106404aca49148a28bc12088e680bf057402f80bb0275017e33781b30c99006e00d83b107e9006e110805f04be03d4146801b029a2be4113809b01fe0a341d183a101320e64055837706120cb4072809481570dc40958378814705b4469409b87320b5202fc05f0442028c00d8af9031a06ec1fd809b02a2051407f409b87ca026c2b180ab0732280414f8a57025e0dda051c1c500bf04dc00d822107f609441fa854b07ca0ebc2a683991402035a011c2090045016e0c0805b00bd0086208842513ad006e57c8221017205341fd8193044e03fc1fd81930172088411380f5029a0a341d183b102a20e840a08099021a031c00d83370256028200dc22101720a340a683fb0326089c0a8815301ea0e840a083b101320e8c08680c7013a0c0c0a1802100360b440518b410612025608e810b05f500861d183b1021a03d41d08227059a00841a5809501b505060a08166829b08a41d783f48173088405c847308ea053442e884f10c6063443380f7071a104c59082c300560c24574883481732be405c425187ea00c40a385b281730fec05c814707e902e605c83f4826f130425e81f90876153205cc3fb032606ac11083e50762054405c8251038a026c01681bb0ac6057405582cf028102e61fd8151075e0ec41d1819304420f942a6822f03fa07e426080d7009602e4086c1bb01b32f1c17840d783f208bc54e829f026e026c1a08295015502e608680b901b2035c09c82fd068203a405586a704ae0a5205cc13706720d0405c80ab052a095c21280e90619095e33782570cad03be0df89271452288c07789a485f716dc5144221832e0fea106c399036b06d417d86a509a21aa20dac6970d26133c34840a78a7a029a09ec6510279024e0128092827706d4325411f84aa2dcc19c813a81c7088400b8255021a0384071811f0277157427484d50ce9043609d810d01ad07fe07b8310830f110c539411b83fe08340c340ab8cfe194c340866b08fa133405540cb80562c1a05cc6150cb217a405c86868183046c09b405b8182016c2bc80ca838b071418a84e109ca1aaa18ac67109b619ca187c54b08f6056204bc097008a2522185c30b071e0e4c4e9430b93b60e444e842d586160b52186c8a505ba2712185c2fb0d52132c35342fb89c6135435642d585aa1a52178c2f105fd07c60f882fb09ca135c35642fd85fa010a17dc6a509a61aa2128c043006e063421481c58d4e1a9426f866e81b3039406c809b00860714074825085e703dc4e3429585e6010a0ddc1bb17a2286a0f7c1310d6204e20b3c62f02ce18b2097c13703de0a54097425185e62bac17d412f81360942025c03500fa012c0974251831a136435741f18cde19c4267867481ff03fc0f883d9079e1a72126c0e90c89026e128809b049a095c327430797a6010a181c18d050f03dc14342ff946a25dc0338a1a85fb03dc078896e85e70b7c16c88b0850f03ac4d94279850e09e41ec86d885e306fc177ca2914461cb44b641bb85be0b64464414d896e06ec264814d09b61d4a176c2d911450bae282810f0379092631a8637049218e211ec4270479090601282db04810b5e01e82db004a2b6c3df8a8a85ab1a4426d869285a704441c6874c859703ac5c18b3e8013002427a424b84962cfa159c0f3056503a621380e885870e341a78acb0709008e011829885670e3c1a787a880e712c403942a181ee03b447b429981fa143a14bc39d00590a2e5a7802c82bf0d4c0af4289818e007a0afc23300f5007e0cb8277003e057a140c30b061e166a0a0c44707b2050207fc62b0c4e) (ReplayFast.packedGroup 6 0x254a026c1f507d9001e1f0800700d901260828040806700cc005802d00be002c0268047009201bc3b088a680df00b41ce838d083a1a42026c047009200cc005802d03a201841ce841d174a27344e3834f071a01d2024c00b006600b402380490099019e0638105027101364528025120e00f4026805f13a101361ce82ab0402262407d8b4f026a031c0878269129d01260058033008e01241dc8049120e0d3c4eb83df0812030c4a780f3018a143410d8553131203ec2f04049938a012448340338016011c019804d00de021c3ca8761114501360378aed010e01bc01b890500ce261c07e804d06aa00dc13580f1083a2b0a043c06f138a00dc4838067140e2622037c06f006e007c4e3841d015a229c01b801f15f6254458f85150b4e277c3bc891280df01bc4e2407f88120d6a037c03713a203dc24b806f0a2615044b083090a2a169c17182c9074626ea019cba5006501de16d8ade8067002c01940498a9e275a019cb6b0a2a169c5d989d6803f0d3c1c680868017011c019800b003e0124516807700fe2684254892300ca1e844b4407f89520e6c5004077864201dc4d080eb00de14342e3892280ef0c8450b80fd033201dc4628ab30a1a294c2be892280ef109c36780f1020225a203ac5e50601012600f800b0066012402f8253124d015e2d78056809301242108abc80cf2df42868ab8809f009c068401f917a007a018c39b020e1e8418e80c70ee613c41a58131054a02ba00fc047132628f4005892d0056007c4d4811100da2d2428684fb14a62e342e3401f925a00c4467804f021e007a027c0fd073606f45d8813512e60aac02180f10526087a018c03110861e5c2d9817b073603f403f8183055e0464540400b8066011c027800b143e28b450b839d071a09ba005c04f001622f451840018002297a005c00b009e2be4023838d0135002e023804f125a00ac036819d0a2a14342a384fb14a6086c2e6807500ee26a4467800b021e00c40c4823102fa16cc4b9817300ce2a441e68b86809f013c5d28048809f01240238033012e094c48f40498066264c129891c80671e5404c8049009e011c04e8427126a00cc2d981730142290c29b80e501920972050c0330b6605cc49a80c312f200a403685150a8e2e1a04ec427069e0e3417c839f0b0a160c38d857f17160c8402680cd013a030c4c0409d873a0aac3a286b704fa02dc10c838909fe159413f409981320124027809b884e026c1ce869081372394535893e813301240278047071a235c012842716c5001e0038128812f10841c6834f070a096c2c2800707d5013e0308049009e00e421089fb012a1e7c46d8b55073e1614446871b01862e2c0c64095804a0b7c1094069820a2aaa027c047009200e44fd82e3073a108415d86910cf60e340348095010a031c18f85e705921a140f9858d0a0214bc0f380b70cae013c0a5862a812b00e44fd82e3084219ec1ce8691071a025404b82c707460b7c053823b11b1025e171839d055603ec5a7813502320b1419f8488812b0b7c4428065112d01a616f887480bf0e6c08482ab00d22b8c542404980be012420a8a3a8093017c02487951461012602f8047012a012417280970aaa25ca04bc92d0072031428a85b30a8e05cc5c34095919e05dc0128797108624b401e82010c5626a453c81d5009625cc062850d14a6085c51d405f883e018402f82e302ee191433d862b028e1a6c1dd83d10d421a940b5822c810f03dc29a820680d30e6c25481e480bf094c4394047808e278c48580bf13c9011e0238069012a021c512805f11b9021e0438095808e025403488dd14d624ea04ac047084201a4171867b05be094c43b406980d2011c04a88bd144902560348087808e2e94129892080d300cc0238069084e24ec2d98173033a0482034c42104a62bb4174893307c22a9c28580c311de03cc54f83a314c9017e013823d1275016e1718afc80af103c1ef81a3029e05241de8402808f28dc4e98253125500ee0c9820a80472cfc38d8585103500860108023007613142a787af001d00ee26283e5041e003a011c021098a211c0074021898a0f9401d800e803f071c559401b892607fa00bca530aa60ffc2e64015944e249446387131345003e57c800f003600542588017020e0e6403480c703d607ba00bc0151506006c00a84b1001e06ac53b801f07e6005c01680a3031a109c043805f028a29e42b48254802f29dc01184b103e229ec296854b002e07f40fc822f07320a64060401f8962007c01681b90c8a18cc11381b70c71007e25584b1003e0c3c0f88a75044e056200fc4b1003e008c0f88a7b0a9606e41248036802b003c00d8015008e065c1f989f9035629dc010808703e2117453d852d0a9612d402f80cf090e047c01b4047964a005400781ab003629dc010805702f2011c144805a808f29dc02b826102f206d4095812d049a036c1d783ab094207b402382770142046c182844880af07c453d852d0a9606e40fc80ab006e15a41244015801e006c00a819707e620440d58a770042015c043c17900b7089c07f405783e2117453d84b500be121c0718036802b2c94007801b002a0e8c1fc4021835600b404a80a2802b06ac53b8021002a05e453a826100ae06d4074812b024a04b40fb86a50cae17f430885e70152021a010c1ab05fe0084326811503b6)) (q (ReplayFast.packedGroup 6 0x760048003003a2244285835311760f8c0d6852110de069c581401d804e002c0048003017a0b64019802b007e064c0df83a308ca0074007403381d60292016c02d14c601a2016ca6311ad009e004800305b200b4019802b006a22ec2858413071a008c0138a9b01ca01f4554403581ee008a019c8d90a9e21d200bc359002d008e59f80230e3623645d088de804f029c013402d803e05c459f80230a1a236443d821b11bd009e40080231771007e44e80a50045002e005800911562e94001400b8016002400182bb05da002400188a9003e1c34016401f8056088c00ec4071419002e00488ad00060aec45482ed0012229c0f480028013000c004801d0016009c219802d13c60e44373400b898a0024001801d0016101c02e401d8012007400182bb006600d401382db0736129400f8375080e2d0a019c033005900d607282db003e08d459f401d80120074016830b0dce000a019c4310041007600e800900060b6c01982ab073a019c13a82db008e104c5c2403385b600dc0198909121603dc1254033806e0b6c02c8033152203dc59f871b02aa16145cc87f8806700f41ce8037004e02f43fb89df13b600cc4c5803512a203c40114035818e06f44078117009500ce08880eb09e900760048003098a0b6c005840700660aac3b089dd121a1ffc3fd89e31662162c00e403385b600dc5cd89dd121a1ffc3fd80f70dd1007e16d8222802f0ad4369881a8013002400182db007e007c16b801700b9007e21582228013000c004801f05ae0b6c01f819305b62a444798035004e031c0198407002e08fc48c80f7100206fc18483a300c629a41fb890103c2122c2ad4033818e00d401382db05ee16e453f858507460c2438d828900c60a8459f401f85ae24da00ec02705b629fc0278083170a058c1c580890b890026001841300b9000e00e80091146000c3ca88a68013002400e80331399007600f801d0006230443888c707c6069c0738881005216c2018c3e315e1007e00e80030f2a21d44fc888500521b2c46c401d8006002400e8033124a0b7c00f839901ce25ac01889f5054e16ec2038b848063007c0788b0904ca1c6c517858508462e2200fc7611455007648f80971441002600187610011005e209842312810056149849b094e09ca002c4a700090026408879514862b3c49a400380060024454886d115a06ac0d383e30bae104c0944009800600244e68009000624144e4838d069e00544a680c5073e143400b8417052e176200ac03d004a08044c38355018e03e40de810f15ca13d452982f30b0600dc069828a8013000c4088239085e016a002c42b09e5000e00280150012000c01d841d11c5000e0048002800f0e142c2871b000d000e001887b11be1e641c68385073e160c445821b003a2272001c03b00060d9401d8076800700ec001886f10f2007c43b400386aa01d43bd80031122142c13d8030800701d43bd8003003e021a03ac07503a60214444407791c6007c46f403b80ee0234203842311ce129c01d408d91be1e641c6839f027a222a03bc077080e2c9a03bc8bb01ee01dc46f40878a16237406e889880130b8c00480c30b5a021c1c688dd017e21da043c08d01260e7c2068086812702fc444408d875221a2004c9f9011a1034004807590fe01d41cf408d9022021e4448413010b031438d8585070a237203bc2c306122ba203ac38d0a1501a643c8003913623740888002802b00cc00a405580fa01a200ac0050ec2204416f8025152e0e345234005800a005402a88b101ee231c575807480ab015403b80f7011901de0128085101624444038295007a104c0ec8a6106f6093c2c1405593ea03dc02a4033882602b200ac0050066005444080c50e36161403ac413070a230a019c8c700660156584871b0b0a143452982df046e01dc0c98925145e173402a82b108562f5a00ac0330119001600a81910f6e0a9c2458133046201ac03a889301da0014462823f118e23241f181fb01a500161f08813083a0014551407580ea07642c285830e36294c1cb808680eb0214419882f124a0b7c0494015802a01d404c809b12d202fc475409b8406031204cc871017e231203bca2b0caa231a00ac01500ea03ec03b80f311d6220404bcac10b16076203bc077018a1c6c2c280d30a1a0f8c0ec88c90856129c209839f0bc2077c3714075918e25ac15380c50a1a144438d892514a614242c2803d0b9a066c16f8b89155a101c0b98ad2802b0d5409f8075002902361018b0880eb0f8c03b80c50a2a143438d84fb14a6161404383510aa6004c0c581a700e9021e4498ac111f101de4758ad5110101d60ec8870802b231c584850d14a60052037c2b51511015e02b806c801310740b4400381da0354001800880af015c28a405f850a0872000c1a307c6073c2d8851b0001011e4aa89e50e5e277a019c0f702dd00c6088875d0709002e019800b005a011c037879513aa0e6c48689cb00ea22ac02f8077131a00c4299895280ef00dc01580fd00ee1c6c364809f12a501d64e5839b05b2074401b80750596263203ac2e7019a2bec07e8953006e02343ad406f808e002c016803300de27544ee838d00c222ac4ea82e3073a0b7c33c406f93aa27741c6834f0ff61ffc48689cb0e3a254c063839d00de22ac16d874d0d9a1ba2037c9dd13960d3c1c6871d15f6) (ReplayFast.packedGroup 5 0x19c503802d0a6601da022c033003e021c536806914c600fc01d85330b9a00ac28d8a070e36031401a4027818a00d401380430d922a0c01f4033803e173428d871b018a008c019881100b100ce00f85cd0a361c6c01480270e06010a013c01f0732040c0398045167e00cc299804e80470b7401485cd0102146c38d856d05062cfa00fcaf9011a0174408808d0052007c2ea805d00ae008c503802700ca018a02bc0610052007c03e85d507be018c02f8027034e015a02fc08d00c200a400f807d0baa0174171807f00860a9c20480f3036203ec02f85df0bc2177403a842d0aee1314133405f8052018403e801f0baa024c02f4061811a00dc030803e81270d3c031408d8a9e2be401b401f95f2007c01b4013804a0d3c58b806d00262bfa03cc079091a12545298025007a16f41008ae500260ae415b811302ca063a03ecaf900f902260848ab6809b0f84026858e80f3009424b804d154d015e08889fd151a003403c401f803e015c03e400180022122043c0011475010e0008042810b00043d8408380021eca03ec001119d01de0008a3680eb000417040698002275a033c0011461018e00088cc80bb000445f405b8002285a02cc0011425013e0008a148097000448e4047800225d2020c001110500fe0008a188077000451c40378002234201ac001146500ce000899a8063000447d402d800226a2015c0011355009e000889480470004465401f8002229200ec00111d90066000892e802f00044954015800224a2007c0010f5d002e00087ac801300044394007800224b2002c0011261000e483800195f20014004800b05c62b64002800300020024003825310e9001e0028003001200042108253000e21da004c00500060254000c00f0012238c0078009000a000c0008878801f002440880050017000c4388001118d00260048795000a000c0058a6b126a0094036871b0b0a109c1c2893a80172044004c005000606c40d581150bae002420c81cf00022c5c2c285ab12420be41be8270801306c408a82051249001645e800f00160024001801905b200fc16c8195000a12c4136801e800b065407d82a7002a008c002801d0b0a16242b685af03520c4c1d1828908de2ee4209801711aa00c446d401980060024005800f00320b6401f8109096206542cf82d9003f007412c8584803b206c17a88df0722239a00cc00b0012000c016800f0016002400182d9003e007408281950056006446c81dd0ba6010200ec01d11b22a44445401d803e00ac40d85850e36077422d8884803300ac209884514fe0e8c00c400f8016000c05e8027003a0b6401f82d901fa167c00784070ef9))) (q (q (ReplayFast.packedGroup 4 0x10c41598195003a075c012856b0091004e00b80070012009400c8033006a00a416e801303ae000c2b58210806b001c01984a7032e0ec41fe4033802e001c00c8009006620440144033804a01bc021403195f20022017c531173a15aa016c0111739000600080848057000404140298002012a013c00100610076000801c8033000400c40178002005a00ac0010029003e000800e8017000400540078002001a002c0010009000e000800280130004004401f803e0e640b0401f875605fa000caf9003e2b3c000401f8002007c02089f90a9e0172000c001006a039c01440018052009c01b85a3004a00ec000803f09d600ac16e86e901ee01ac0214027806e009401e8027005a080401d402d80522a8401a4029803e011a013c02b003e1dec023402380fe010a00fc023004e007c4088086803f009c0118039003e00f4014806d0a2a143428885a709f6142402683e10002168c01e803b13f601e401a4023834e008a013c023034e00b4011801f007a00a42d18027000200fc28882dd0a1215bc54883130582014c55680350612022c1d280b3016a05d41cc83230f2600ac02181a5046601ec2ad855108fe0a02016c023003e00f40d38087007e298c01780688047011405f802d0066007c011805a805b007c02285cd0a361c6c0628033017e) (ReplayFast.packedGroup 3 0x4559840f154e2a8c28a850d0a221254246848f0b5e16f428484010572003415b800b004a140c2b0817714a2070402881a104320a6a000c0090032004c00d800100522c2407980f701da00740218055004d0006012800307be145428685110a26169c2de802d0a4615040108023003600a41a78025000a0aa4123800b00020adc15c839d01860074079802f092a123428185490ac20a742f1835d0122023c10a81e2805f030c00e80f305c60f7c1b4830908120f9c1d182c88043123c205858e80370ad40174013802e0d3c0048025002600141c780210036010a010c013002e001c00c800910220014014802105ba)) (q (ReplayFast.packedGroup 2 0x6400380030052169401840038032001c1ef8031004a000400a80090086002c0068005081612440e18aa5003a03ac001400d800200541cd8323004e00c400c802501d601c42868a4f002e0d4c1ef851700222b1a005c00106320052004c00101120052001c123004d000657c80170032004c1ef8009004a) (q (ReplayFast.packedGroup 1 0xa41848031004a0b7415f85731576001c00e86c90085001600380050039001e00080e70029001600080150732000c3c980430646009c0af80168007) (ReplayFast.packedGroup 0 0x14015800f0006000400f8014800b000400a80050632))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16044 : (runProg 6 (evenMask 217) (s16044,get4 s16044 0) p16044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h22 h38 h52 h72 h80 h82 h85 h99 h103 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u104 := (R u103 (R u101 (R u99 Z1985 99) 101) 103)
  have u111 := (R u103 (R u101 (R u99 Z1995 99) 101) 103)
  have u119 := (R u103 (R u101 (R u99 Z1996 99) 101) 103)
  have u71 := (R u103 (R u101 (R u99 Z1997 99) 101) 103)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s16044 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6485 u119 119),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1383 91),(R Z7711 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2827 u39 39),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R u65 Z450 65),Z6754,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u27 Z1565 27),(R u57 Z3112 57),(R (R Z4867 u8 8) u72 72)⟩,⟨⟨Z704,(R (R Z7066 u71 71) u119 119),Z704,Z704⟩,(R u57 Z2070 57),Z3339,Z5378⟩,⟨⟨(R u82 Z1027 82),Z7291,(R u82 Z1027 82),(R u82 Z1027 82)⟩,Z2389,Z3670,Z5962⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z6531,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z1422 91),(R Z7757 u119 119),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2875,(R (R Z4789 u8 8) u72 72)⟩,⟨⟨Z508,Z6818,Z508,Z508⟩,(R Z1632 u16 16),Z3193,(R (R Z4894 u8 8) u72 72)⟩,⟨⟨(R u80 Z809 80),(R (R Z7132 u71 71) u111 111),(R u80 Z809 80),(R u80 Z809 80)⟩,Z2161,Z3390,(R Z5443 u22 22)⟩,⟨⟨Z1157,Z7359,Z1157,Z1157⟩,(R u121 Z2516 121),Z3810,(R Z6102 u71 71)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6619 u104 104),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1496,(R Z7836 u111 111),Z1496,Z1496⟩,(R u121 Z2935 121),(R (R (R Z4806 u8 8) u22 22) u72 72)⟩,⟨⟨(R u80 Z596 80),Z6842,(R u80 Z596 80),(R u80 Z596 80)⟩,(R Z1735 u38 38),(R (R Z3262 u111 111) u119 119),Z5083⟩,⟨⟨(R u82 Z914 82),(R (R Z7172 u71 71) u119 119),(R u82 Z914 82),(R u82 Z914 82)⟩,(R u108 Z2266 108),Z3524,Z5677⟩,⟨⟨(R (R Z1227 u8 8) u22 22),Z7640,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,(R u52 Z2653 52),Z3861,(R (R Z6162 u71 71) u119 119)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z6681 u111 111) u119 119),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1530,(R u121 Z2977 121),(R (R Z4842 u8 8) u72 72)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z6877 u111 111),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R (R Z1840 u35 35) u44 44),Z3279,Z5187⟩,⟨⟨(R u82 Z935 82),Z7247,(R u82 Z935 82),(R u82 Z935 82)⟩,Z2345,Z3614,Z5783⟩,⟨⟨Z1307,Z7677,Z1307,Z1307⟩,(R u37 (R u21 Z2710 21) 37),Z4175,Z6250⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6494,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1389 91),(R Z7724 u111 111),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u52 Z2860 52),(R (R Z4772 u8 8) u72 72)⟩,⟨⟨Z472,Z6761,Z472,Z472⟩,(R u91 Z1584 91),(R u121 Z3144 121),(R (R Z4876 u8 8) u72 72)⟩,⟨⟨(R u80 Z713 80),(R Z7112 u71 71),(R u80 Z713 80),(R u80 Z713 80)⟩,Z2117,Z3353,Z5402⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z7335 u104 104),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,(R Z2406 u39 39),Z3694,Z5990⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z6548,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z1427 91),(R Z7762 u111 111),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2879,(R (R Z4794 u8 8) u72 72)⟩,⟨⟨(R u27 Z518 27),(R Z6824 u111 111),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1647,Z3200,(R (R Z4900 u8 8) u72 72)⟩,⟨⟨(R u80 Z816 80),(R (R Z7146 u71 71) u104 104),(R u80 Z816 80),(R u80 Z816 80)⟩,(R (R Z2194 u35 35) u44 44),Z3434,(R Z5468 u22 22)⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R Z7374 u104 104),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,(R u52 Z2555 52),Z3817,(R Z6125 u71 71)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z6623 u104 104) u119 119),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1501,(R (R Z7848 u111 111) u119 119),Z1501,Z1501⟩,(R u121 Z2945 121),(R (R (R Z4811 u8 8) u22 22) u72 72)⟩,⟨⟨(R u108 Z606 108),Z6847,(R u108 Z606 108),(R u108 Z606 108)⟩,(R Z1762 u97 97),Z3266,(R Z5090 u22 22)⟩,⟨⟨(R u82 Z923 82),Z7187,(R u82 Z923 82),(R u82 Z923 82)⟩,(R u108 Z2271 108),Z3563,Z5737⟩,⟨⟨Z1249,(R Z7647 u111 111),Z1249,Z1249⟩,(R u52 Z2657 52),Z3873,Z6190⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z6731 u71 71),(R Z193 u72 72),(R Z193 u72 72)⟩,Z1539,(R u121 Z2982 121),(R (R Z4848 u8 8) u72 72)⟩,⟨⟨Z678,(R Z7041 u71 71),Z678,Z678⟩,(R u108 Z1859 108),Z3284,(R Z5215 u22 22)⟩,⟨⟨(R u91 Z970 91),Z7254,(R u91 Z970 91),(R u91 Z970 91)⟩,(R Z2354 u38 38),Z3620,Z5853⟩,⟨⟨(R u82 Z1344 82),(R Z7685 u119 119),(R u82 Z1344 82),(R u82 Z1344 82)⟩,(R (R Z2776 u22 22) u38 38),(R (R Z4749 u8 8) u72 72),(R Z6264 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6503 u104 104),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z1395 27),(R Z7732 u119 119),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u52 Z2864 52),(R (R Z4780 u8 8) u72 72)⟩,⟨⟨Z484,Z6768,Z484,Z484⟩,(R u91 Z1591 91),Z3173,(R (R Z4885 u8 8) u72 72)⟩,⟨⟨Z739,(R Z7118 u71 71),Z739,Z739⟩,(R Z2139 u44 44),Z3375,Z5408⟩,⟨⟨(R u82 Z1132 82),Z7343,(R u82 Z1132 82),(R u82 Z1132 82)⟩,Z2443,Z3719,Z6018⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z6562 u119 119),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1447,(R Z7805 u104 104),Z1447,Z1447⟩,(R (R (R Z2910 u104 104) u116 116) u119 119),(R (R Z4798 u8 8) u72 72)⟩,⟨⟨Z565,Z6829,Z565,Z565⟩,(R u80 Z1652 80),Z3204,Z4911⟩,⟨⟨(R u80 (R Z825 u72 72) 80),(R (R Z7151 u71 71) u104 104),(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,(R u108 Z2254 108),Z3441,(R Z5490 u22 22)⟩,⟨⟨Z1201,(R Z7386 u119 119),Z1201,Z1201⟩,(R u82 Z2586 82),Z3830,(R (R Z6139 u71 71) u104 104)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6661,(R Z162 u8 8),(R Z162 u8 8)⟩,Z1507,(R u57 Z2950 57),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z621,(R (R Z6861 u104 104) u119 119),Z621,Z621⟩,(R u99 Z1800 99),Z3270,(R Z5099 u22 22)⟩,⟨⟨(R u82 Z927 82),Z7232,(R u82 Z927 82),(R u82 Z927 82)⟩,(R u37 Z2285 37),Z3574,Z5750⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z7661 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u52 Z2661 52),Z3879,Z6212⟩⟩,⟨⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),(R Z6738 u71 71),(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38)⟩,Z1549,(R u57 (R u27 Z3015 27) 57),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R u6 Z688 6),(R Z7050 u71 71),(R u6 Z688 6),(R u6 Z688 6)⟩,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z3303,(R Z5315 u22 22)⟩,⟨⟨(R u91 Z982 91),(R (R Z7267 u104 104) u111 111),(R u91 Z982 91),(R u91 Z982 91)⟩,(R (R Z2376 u102 102) u109 109),Z3637,Z5863⟩,⟨⟨(R u27 Z1363 27),(R Z7692 u111 111),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2790,(R (R Z4756 u8 8) u72 72),Z6454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6523,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z1400 27),(R (R Z7746 u104 104) u119 119),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2869,(R (R (R Z4784 u8 8) u22 22) u72 72)⟩,⟨⟨Z499,(R Z6774 u111 111),Z499,Z499⟩,Z1621,Z3180,(R (R Z4889 u8 8) u72 72)⟩,⟨⟨(R u80 Z753 80),(R (R Z7126 u71 71) u119 119),(R u80 Z753 80),(R u80 Z753 80)⟩,(R u108 Z2154 108),Z3382,Z5415⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z7352,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,(R u108 (R u80 Z2474 80) 108),Z3750,(R Z6024 u119 119)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z6608 u104 104),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1476,(R (R (R Z7810 u104 104) u111 111) u119 119),Z1476,Z1476⟩,(R u121 Z2930 121),(R (R (R Z4802 u8 8) u22 22) u72 72)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z6836,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R u37 (R u1 Z1678 1) 37),Z3219,Z5053⟩,⟨⟨(R u80 (R Z829 u72 72) 80),(R Z7162 u71 71),(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,(R u108 Z2261 108),Z3462,(R Z5507 u22 22)⟩,⟨⟨Z1219,Z7633,Z1219,Z1219⟩,(R u52 Z2649 52),Z3841,(R Z6157 u71 71)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z6666 u119 119),(R Z167 u8 8),(R Z167 u8 8)⟩,(R Z1524 u22 22),(R u57 Z2954 57),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z647,(R Z6872 u119 119),Z647,Z647⟩,(R u52 Z1830 52),Z3274,Z5179⟩,⟨⟨(R u82 Z931 82),Z7238,(R u82 Z931 82),(R u82 Z931 82)⟩,Z2336,Z3596,Z5775⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z7666 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u52 Z2665 52),(R (R Z4023 u8 8) u72 72),Z6224⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),(R Z6745 u71 71),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,(R u27 Z1554 27),(R Z3075 u44 44),(R (R Z4861 u8 8) u72 72)⟩,⟨⟨(R u80 Z698 80),(R Z7058 u71 71),(R u80 Z698 80),(R u80 Z698 80)⟩,(R (R (R Z2035 u8 8) u38 38) u39 39),Z3322,(R Z5320 u22 22)⟩,⟨⟨(R u82 Z1016 82),Z7280,(R u82 Z1016 82),(R u82 Z1016 82)⟩,(R (R Z2380 u102 102) u109 109),Z3661,Z5872⟩,⟨⟨(R u91 Z1379 91),(R Z7706 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2802 u102 102) u117 117),(R (R Z4761 u8 8) u72 72),(R Z6475 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6490,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1384 91),Z7720,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2829 u39 39),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z455,(R Z6756 u104 104),Z455,Z455⟩,(R u27 Z1570 27),(R u57 Z3117 57),(R (R Z4869 u8 8) u72 72)⟩,⟨⟨Z707,(R Z7107 u71 71),Z707,Z707⟩,(R u121 Z2093 121),Z3341,Z5379⟩,⟨⟨(R u82 Z1029 82),(R Z7292 u119 119),(R u82 Z1029 82),(R u82 Z1029 82)⟩,Z2392,Z3689,Z5966⟩⟩,⟨⟨⟨Z35,(R Z6538 u104 104),Z35,Z35⟩,⟨(R u91 Z1423 91),Z7758,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u52 Z2876 52),(R (R Z4791 u8 8) u72 72)⟩,⟨⟨Z509,Z6819,Z509,Z509⟩,(R u80 Z1640 80),Z3194,(R (R Z4895 u8 8) u72 72)⟩,⟨⟨(R u80 Z810 80),(R Z7134 u71 71),(R u80 Z810 80),(R u80 Z810 80)⟩,Z2163,Z3415,(R Z5450 u22 22)⟩,⟨⟨Z1158,(R Z7360 u119 119),Z1158,Z1158⟩,Z2541,Z3811,(R Z6105 u71 71)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6620 u104 104),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1498 u85 85),(R Z7840 u119 119),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u121 Z2939 121),(R (R (R Z4807 u8 8) u22 22) u72 72)⟩,⟨⟨(R u80 Z602 80),(R Z6843 u111 111),(R u80 Z602 80),(R u80 Z602 80)⟩,(R Z1737 u38 38),(R (R Z3263 u111 111) u119 119),Z5084⟩,⟨⟨(R u82 Z916 82),Z7177,(R u82 Z916 82),(R u82 Z916 82)⟩,(R u108 Z2267 108),Z3545,Z5695⟩,⟨⟨Z1236,(R Z7641 u119 119),Z1236,Z1236⟩,(R u52 Z2654 52),Z3863,(R Z6168 u71 71)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z6688 u111 111),(R Z190 u72 72),(R Z190 u72 72)⟩,Z1533,(R u121 Z2979 121),(R (R Z4845 u8 8) u72 72)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z6881 u119 119),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R u108 (R u99 Z1846 99) 108),Z3281,Z5188⟩,⟨⟨(R u27 Z941 27),(R Z7249 u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,Z2348,Z3616,Z5849⟩,⟨⟨(R Z1329 u18 18),(R Z7679 u111 111),(R Z1329 u18 18),(R Z1329 u18 18)⟩,(R u37 (R u21 Z2716 21) 37),Z4527,Z6252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6495,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1390 91),(R (R Z7725 u111 111) u119 119),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2861,(R (R Z4774 u8 8) u72 72)⟩,⟨⟨Z475,(R Z6762 u119 119),Z475,Z475⟩,(R u91 Z1585 91),Z3158,(R (R Z4879 u8 8) u72 72)⟩,⟨⟨Z716,(R (R Z7113 u71 71) u111 111),Z716,Z716⟩,Z2126,Z3359,Z5403⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z7337,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,Z2435,Z3696,Z5992⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z6550 u111 111),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z1428 91),(R Z7766 u119 119),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2900,(R (R Z4795 u8 8) u72 72)⟩,⟨⟨(R u27 Z522 27),Z6826,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u80 Z1648 80),Z3201,(R (R Z4901 u8 8) u72 72)⟩,⟨⟨(R u80 Z819 80),(R (R (R Z7147 u71 71) u104 104) u111 111),(R u80 Z819 80),(R u80 Z819 80)⟩,(R u108 (R u99 Z2198 99) 108),Z3436,(R Z5469 u22 22)⟩,⟨⟨(R (R (R Z1197 u71 71) u85 85) u119 119),(R (R Z7375 u104 104) u119 119),(R (R (R Z1197 u71 71) u85 85) u119 119),(R (R (R Z1197 u71 71) u85 85) u119 119)⟩,(R u82 Z2574 82),Z3820,(R Z6130 u71 71)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z6624 u104 104) u119 119),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,Z1503,Z2946,(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R u80 Z608 80),(R Z6857 u104 104),(R u80 Z608 80),(R u80 Z608 80)⟩,(R (R Z1763 u97 97) u102 102),Z3267,(R Z5091 u22 22)⟩,⟨⟨(R u82 Z924 82),Z7227,(R u82 Z924 82),(R u82 Z924 82)⟩,(R u108 Z2272 108),Z3564,Z5747⟩,⟨⟨(R Z1250 u72 72),Z7649,(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R u52 Z2658 52),Z3874,Z6194⟩⟩,⟨⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R Z6732 u71 71),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,Z1545,(R u57 (R u27 Z3003 27) 57),(R (R Z4849 u8 8) u72 72)⟩,⟨⟨(R u6 Z679 6),(R Z7043 u71 71),(R u6 Z679 6),(R u6 Z679 6)⟩,(R u37 Z1882 37),Z3291,(R Z5221 u22 22)⟩,⟨⟨(R u91 Z971 91),(R Z7255 u119 119),(R u91 Z971 91),(R u91 Z971 91)⟩,(R Z2355 u38 38),Z3632,Z5854⟩,⟨⟨(R u82 Z1347 82),Z7686,(R u82 Z1347 82),(R u82 Z1347 82)⟩,(R (R Z2777 u22 22) u38 38),(R (R Z4751 u8 8) u72 72),Z6282⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6504 u104 104),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z1396 27),(R Z7742 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u52 Z2865 52),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨Z488,Z6769,Z488,Z488⟩,(R u91 Z1592 91),Z3174,(R (R Z4886 u8 8) u72 72)⟩,⟨⟨Z744,(R (R Z7120 u71 71) u104 104),Z744,Z744⟩,(R Z2143 u44 44),Z3376,Z5409⟩,⟨⟨(R u82 Z1134 82),(R Z7345 u104 104),(R u82 Z1134 82),(R u82 Z1134 82)⟩,Z2449,Z3743,Z6020⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6563 u119 119),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1455 21),(R (R Z7806 u104 104) u119 119),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u57 Z2917 57),(R (R (R Z4799 u8 8) u22 22) u72 72)⟩,⟨⟨Z567,(R Z6831 u104 104),Z567,Z567⟩,Z1654,Z3205,(R Z4956 u22 22)⟩,⟨⟨(R u80 Z826 80),(R (R Z7158 u71 71) u111 111),(R u80 Z826 80),(R u80 Z826 80)⟩,(R u108 Z2257 108),Z3443,(R Z5493 u22 22)⟩,⟨⟨Z1206,Z7387,Z1206,Z1206⟩,(R Z2588 u116 116),Z3833,(R (R Z6140 u71 71) u104 104)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z6662,(R Z163 u8 8),(R Z163 u8 8)⟩,Z1510,(R u57 Z2951 57),(R (R Z4828 u8 8) u72 72)⟩,⟨⟨Z628,(R Z6862 u104 104),Z628,Z628⟩,(R u99 Z1801 99),Z3271,Z5117⟩,⟨⟨(R u82 Z928 82),Z7235,(R u82 Z928 82),(R u82 Z928 82)⟩,(R u37 Z2291 37),Z3575,Z5751⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7662 u104 104) u111 111),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u52 Z2662 52),Z3881,Z6221⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z6740 u71 71) u104 104),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,Z1550,(R u121 (R u91 Z3029 91) 121),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R u6 Z689 6),(R (R Z7051 u71 71) u119 119),(R u6 Z689 6),(R u6 Z689 6)⟩,(R (R Z2032 u38 38) u39 39),Z3314,(R Z5316 u22 22)⟩,⟨⟨Z989,(R Z7269 u104 104),Z989,Z989⟩,(R (R Z2377 u102 102) u109 109),Z3641,Z5869⟩,⟨⟨(R u27 Z1365 27),Z7694,(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2797,(R (R Z4757 u8 8) u72 72),(R Z6462 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6525 u119 119),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1402 27),(R Z7747 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u52 Z2870 52),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨Z501,Z6776,Z501,Z501⟩,(R Z1629 u16 16),Z3181,(R (R Z4890 u8 8) u72 72)⟩,⟨⟨(R (R Z776 u71 71) u111 111),(R Z7127 u71 71),(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,(R u108 Z2155 108),Z3384,Z5417⟩,⟨⟨Z1148,(R Z7354 u104 104),Z1148,Z1148⟩,(R u80 Z2477 80),Z3756,Z6026⟩⟩,⟨⟨⟨Z88,(R (R Z6612 u104 104) u111 111),Z88,Z88⟩,⟨Z1483,(R (R Z7815 u104 104) u119 119),Z1483,Z1483⟩,(R u121 Z2931 121),(R (R (R Z4803 u8 8) u22 22) u72 72)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z6837 u119 119),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,Z1712,Z3234,(R Z5073 u22 22)⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R Z7164 u71 71) u111 111),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u108 Z2263 108),Z3463,Z5649⟩,⟨⟨(R (R Z1224 u8 8) u22 22),(R Z7635 u104 104),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,(R u52 Z2650 52),Z3854,(R Z6158 u71 71)⟩⟩,⟨⟨⟨Z175,Z6670,Z175,Z175⟩,(R Z1525 u22 22),(R u57 Z2956 57),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R Z665 u69 69),Z6873,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1831,Z3275,Z5180⟩,⟨⟨(R u82 Z932 82),(R Z7240 u104 104),(R u82 Z932 82),(R u82 Z932 82)⟩,Z2339,Z3602,Z5776⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z7673 u111 111),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u52 Z2666 52),Z4123,(R Z6225 u119 119)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z6746 u71 71) u119 119),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u27 Z1558 27),(R Z3100 u116 116),(R (R Z4864 u8 8) u72 72)⟩,⟨⟨(R u80 Z700 80),(R (R Z7060 u71 71) u104 104),(R u80 Z700 80),(R u80 Z700 80)⟩,(R (R Z2037 u8 8) u38 38),Z3326,Z5354⟩,⟨⟨(R u82 Z1018 82),(R Z7281 u119 119),(R u82 Z1018 82),(R u82 Z1018 82)⟩,(R Z2381 u102 102),Z3663,Z5887⟩,⟨⟨(R u91 Z1380 91),(R (R Z7707 u104 104) u111 111),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R (R Z2803 u102 102) u117 117),(R (R Z4762 u8 8) u72 72),Z6481⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6492,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z1385 91),(R Z7721 u119 119),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2830 u39 39),(R (R Z4768 u8 8) u72 72)⟩,⟨⟨Z459,Z6758,Z459,Z459⟩,(R u27 Z1572 27),(R u121 Z3132 121),(R (R Z4872 u8 8) u72 72)⟩,⟨⟨(R u80 Z709 80),(R Z7108 u71 71),(R u80 Z709 80),(R u80 Z709 80)⟩,(R u121 Z2100 121),Z3351,Z5393⟩,⟨⟨Z1032,Z7332,Z1032,Z1032⟩,Z2398,Z3690,Z5982⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z6540 u104 104),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z1424 91),(R Z7760 u111 111),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u52 Z2877 52),(R (R Z4792 u8 8) u72 72)⟩,⟨⟨Z510,(R Z6821 u104 104),Z510,Z510⟩,(R u80 Z1642 80),Z3198,(R (R Z4898 u8 8) u72 72)⟩,⟨⟨(R u80 Z813 80),(R (R Z7135 u71 71) u119 119),(R u80 Z813 80),(R u80 Z813 80)⟩,Z2168,Z3432,(R Z5460 u22 22)⟩,⟨⟨(R u21 Z1162 21),Z7361,(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u52 Z2544 52),Z3813,(R Z6121 u71 71)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6621 u104 104) u119 119),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1499 u85 85),(R Z7842 u119 119),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u121 Z2941 121),(R (R (R Z4809 u8 8) u22 22) u72 72)⟩,⟨⟨(R u80 Z603 80),Z6845,(R u80 Z603 80),(R u80 Z603 80)⟩,(R (R Z1760 u97 97) u102 102),Z3264,Z5085⟩,⟨⟨(R u82 Z920 82),Z7178,(R u82 Z920 82),(R u82 Z920 82)⟩,(R u108 Z2269 108),Z3546,Z5734⟩,⟨⟨Z1242,(R Z7644 u104 104),Z1242,Z1242⟩,(R u52 Z2655 52),Z3866,Z6172⟩⟩,⟨⟨⟨Z191,(R Z6701 u119 119),Z191,Z191⟩,Z1537,(R u121 Z2980 121),(R (R Z4846 u8 8) u72 72)⟩,⟨⟨Z671,Z6882,Z671,Z671⟩,(R u99 Z1848 99),Z3282,Z5199⟩,⟨⟨(R u27 Z945 27),Z7251,(R u27 Z945 27),(R u27 Z945 27)⟩,(R Z2351 u38 38),Z3618,Z5851⟩,⟨⟨Z1330,(R (R Z7680 u111 111) u119 119),Z1330,Z1330⟩,Z2753,Z4659,Z6254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z6501 u104 104),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1391 91),(R Z7726 u111 111),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2862,(R (R Z4776 u8 8) u72 72)⟩,⟨⟨Z478,Z6763,Z478,Z478⟩,(R u91 Z1586 91),Z3166,(R (R Z4880 u8 8) u72 72)⟩,⟨⟨(R Z722 u70 70),(R Z7115 u71 71),(R Z722 u70 70),(R Z722 u70 70)⟩,Z2135,Z3372,Z5404⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z7340,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,Z2437,Z3715,(R Z5998 u104 104)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6558,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1429 91),Z7767,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R (R Z2906 u104 104) u116 116) u119 119),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨(R u27 Z531 27),(R Z6827 u119 119),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u80 Z1649 80),Z3202,(R (R Z4902 u8 8) u72 72)⟩,⟨⟨(R u80 Z822 80),(R (R Z7149 u71 71) u104 104),(R u80 Z822 80),(R u80 Z822 80)⟩,(R u108 Z2251 108),Z3437,(R Z5481 u22 22)⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u119 119),(R Z7383 u111 111),(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119)⟩,(R u82 Z2577 82),Z3823,(R (R Z6137 u71 71) u104 104)⟩⟩,⟨⟨⟨Z141,(R Z6626 u104 104),Z141,Z141⟩,Z1504,(R u57 Z2947 57),(R (R Z4822 u8 8) u72 72)⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R (R Z6858 u104 104) u111 111),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,(R u103 (R u99 Z1796 99) 103),Z3268,(R Z5095 u22 22)⟩,⟨⟨(R u82 Z925 82),Z7228,(R u82 Z925 82),(R u82 Z925 82)⟩,(R u108 Z2275 108),Z3570,Z5748⟩,⟨⟨(R Z1253 u72 72),(R Z7650 u119 119),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u52 Z2659 52),Z3875,Z6196⟩⟩,⟨⟨⟨(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),(R Z6736 u71 71),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38)⟩,Z1547,(R u57 (R u27 Z3012 27) 57),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R u6 Z680 6),(R (R Z7045 u71 71) u104 104),(R u6 Z680 6),(R u6 Z680 6)⟩,(R u37 Z1883 37),Z3299,Z5282⟩,⟨⟨(R u91 Z977 91),Z7256,(R u91 Z977 91),(R u91 Z977 91)⟩,Z2371,Z3633,Z5857⟩,⟨⟨(R u82 Z1350 82),(R Z7689 u104 104),(R u82 Z1350 82),(R u82 Z1350 82)⟩,(R (R Z2778 u22 22) u38 38),(R (R Z4752 u8 8) u72 72),(R Z6285 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6510,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z1397 27),(R (R Z7743 u104 104) u111 111),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u52 Z2866 52),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨Z492,(R Z6771 u104 104),Z492,Z492⟩,(R u91 Z1598 91),Z3175,(R (R Z4887 u8 8) u72 72)⟩,⟨⟨(R Z747 u16 16),(R (R Z7123 u71 71) u111 111),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u108 Z2144 108),Z3378,Z5412⟩,⟨⟨Z1136,Z7347,Z1136,Z1136⟩,(R (R Z2458 u16 16) u44 44),Z3746,(R Z6021 u119 119)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z6568,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u21 Z1456 21),(R Z7807 u104 104),(R u21 Z1456 21),(R u21 Z1456 21)⟩,(R u57 Z2924 57),(R (R (R Z4800 u8 8) u22 22) u72 72)⟩,⟨⟨Z579,Z6833,Z579,Z579⟩,(R u37 (R u1 Z1666 1) 37),Z3207,Z4981⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z7160 u71 71),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,(R u108 Z2258 108),Z3446,(R Z5503 u22 22)⟩,⟨⟨Z1208,(R (R Z7390 u111 111) u119 119),Z1208,Z1208⟩,(R (R Z2642 u116 116) u119 119),Z3835,(R Z6145 u71 71)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6663,(R Z164 u8 8),(R Z164 u8 8)⟩,Z1512,(R u57 Z2952 57),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨(R Z640 u5 5),(R Z6869 u111 111),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u103 (R u99 Z1808 99) 103),Z3272,Z5153⟩,⟨⟨(R u82 Z929 82),(R Z7236 u119 119),(R u82 Z929 82),(R u82 Z929 82)⟩,Z2329,Z3589,Z5752⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R Z7664 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u52 Z2663 52),Z3883,Z6222⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R Z6742 u71 71),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,Z1551,(R u121 (R u91 Z3038 91) 121),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z690,(R Z7052 u71 71),Z690,Z690⟩,(R (R (R Z2033 u8 8) u38 38) u39 39),Z3315,(R Z5317 u22 22)⟩,⟨⟨(R u52 Z999 52),(R (R Z7270 u104 104) u119 119),(R u52 Z999 52),(R u52 Z999 52)⟩,(R Z2378 u109 109),Z3656,Z5870⟩,⟨⟨(R u27 Z1377 27),(R Z7695 u119 119),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R (R Z2800 u102 102) u117 117),(R (R Z4758 u8 8) u72 72),Z6470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6526 u119 119),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z1403 27),(R Z7754 u111 111),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u52 Z2871 52),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨Z506,(R Z6777 u119 119),Z506,Z506⟩,(R Z1630 u16 16),Z3186,(R (R Z4891 u8 8) u72 72)⟩,⟨⟨(R u80 Z806 80),(R (R Z7129 u71 71) u104 104),(R u80 Z806 80),(R u80 Z806 80)⟩,(R u108 Z2156 108),Z3385,(R Z5431 u22 22)⟩,⟨⟨(R u21 Z1151 21),Z7356,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u108 (R u80 Z2480 80) 108),Z3762,Z6028⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6617 u104 104),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1494 u85 85),(R Z7816 u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u121 Z2933 121),(R (R (R Z4804 u8 8) u22 22) u72 72)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z6838,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,Z1726,(R (R Z3258 u111 111) u119 119),Z5078⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R Z7166 u71 71) u111 111),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u108 Z2264 108),Z3517,Z5674⟩,⟨⟨(R (R Z1225 u8 8) u22 22),Z7637,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,(R u52 Z2651 52),Z3859,(R Z6159 u71 71)⟩⟩,⟨⟨⟨Z181,Z6672,Z181,Z181⟩,(R Z1526 u22 22),(R u121 Z2973 121),(R (R Z4839 u8 8) u72 72)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z6875 u111 111),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R u52 Z1834 52),Z3276,Z5183⟩,⟨⟨(R u82 Z933 82),Z7242,(R u82 Z933 82),(R u82 Z933 82)⟩,Z2341,Z3603,Z5779⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z7675,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u52 Z2667 52),Z4147,(R Z6226 u119 119)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z6748,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u27 Z1559 27),(R u57 Z3106 57),(R (R Z4865 u8 8) u72 72)⟩,⟨⟨(R u80 Z701 80),(R Z7062 u71 71),(R u80 Z701 80),(R u80 Z701 80)⟩,Z2064,Z3331,Z5376⟩,⟨⟨Z1021,Z7282,Z1021,Z1021⟩,Z2385,Z3666,(R Z5957 u71 71)⟩,⟨⟨(R u91 Z1381 91),(R Z7709 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R Z2804 u102 102) u117 117),(R (R Z4764 u8 8) u72 72),Z6482⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6493,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z1387 91),Z7722,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2859,(R (R (R Z4769 u8 8) u22 22) u72 72)⟩,⟨⟨Z471,(R Z6759 u111 111),Z471,Z471⟩,(R u91 Z1580 91),(R u121 Z3138 121),(R (R Z4874 u8 8) u72 72)⟩,⟨⟨(R u80 Z710 80),(R (R Z7110 u71 71) u104 104),(R u80 Z710 80),(R u80 Z710 80)⟩,(R (R Z2112 u97 97) u109 109),Z3352,Z5401⟩,⟨⟨(R Z1040 u116 116),Z7333,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z2401,Z3691,Z5986⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6546,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1425 91),(R (R Z7761 u111 111) u119 119),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u52 Z2878 52),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨Z511,Z6823,Z511,Z511⟩,(R u80 Z1646 80),Z3199,(R (R Z4899 u8 8) u72 72)⟩,⟨⟨(R u80 Z815 80),(R Z7136 u71 71),(R u80 Z815 80),(R u80 Z815 80)⟩,(R Z2193 u44 44),Z3433,(R Z5466 u22 22)⟩,⟨⟨(R u21 Z1164 21),(R Z7371 u104 104),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u52 Z2553 52),Z3816,(R Z6122 u71 71)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6622 u104 104) u119 119),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1500,(R (R Z7846 u111 111) u119 119),Z1500,Z1500⟩,(R u121 Z2943 121),(R (R (R Z4810 u8 8) u22 22) u72 72)⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z6846 u119 119),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,(R (R Z1761 u97 97) u102 102),Z3265,(R Z5089 u22 22)⟩,⟨⟨(R u82 Z922 82),Z7182,(R u82 Z922 82),(R u82 Z922 82)⟩,(R u108 Z2270 108),Z3550,Z5735⟩,⟨⟨Z1245,Z7646,Z1245,Z1245⟩,(R u52 Z2656 52),Z3868,Z6186⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z6712 u119 119),(R Z192 u72 72),(R Z192 u72 72)⟩,Z1538,(R u121 Z2981 121),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨(R u6 Z676 6),(R Z6883 u119 119),(R u6 Z676 6),(R u6 Z676 6)⟩,(R u108 (R u99 Z1853 99) 108),Z3283,(R Z5214 u22 22)⟩,⟨⟨(R u91 Z964 91),(R Z7252 u111 111),(R u91 Z964 91),(R u91 Z964 91)⟩,(R Z2353 u38 38),Z3619,Z5852⟩,⟨⟨(R Z1331 u18 18),(R Z7681 u111 111),(R Z1331 u18 18),(R Z1331 u18 18)⟩,(R Z2774 u38 38),(R (R Z4747 u8 8) u72 72),(R Z6262 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6502 u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z1393 91),Z7731,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2863,(R (R Z4777 u8 8) u72 72)⟩,⟨⟨Z481,Z6767,Z481,Z481⟩,(R u91 Z1590 91),Z3172,(R (R Z4882 u8 8) u72 72)⟩,⟨⟨Z724,(R Z7117 u71 71),Z724,Z724⟩,Z2137,Z3373,Z5405⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z7342,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,Z2438,Z3716,Z6006⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6561 u119 119),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1430 91),(R Z7768 u119 119),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R (R Z2908 u104 104) u116 116) u119 119),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨(R u91 Z557 91),Z6828,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u80 Z1651 80),Z3203,(R (R Z4903 u8 8) u72 72)⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R (R (R Z7150 u71 71) u104 104) u119 119),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,(R u108 Z2253 108),Z3439,(R Z5487 u22 22)⟩,⟨⟨(R (R (R Z1200 u71 71) u85 85) u119 119),Z7385,(R (R (R Z1200 u71 71) u85 85) u119 119),(R (R (R Z1200 u71 71) u85 85) u119 119)⟩,(R u82 Z2585 82),Z3824,(R (R Z6138 u71 71) u104 104)⟩⟩,⟨⟨⟨Z161,(R Z6628 u104 104),Z161,Z161⟩,Z1506,(R u57 Z2949 57),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z6860 u104 104),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,(R u103 (R u99 Z1797 99) 103),Z3269,(R Z5098 u22 22)⟩,⟨⟨(R u82 Z926 82),(R Z7230 u104 104),(R u82 Z926 82),(R u82 Z926 82)⟩,(R u37 Z2278 37),Z3572,Z5749⟩,⟨⟨Z1254,Z7651,Z1254,Z1254⟩,(R u52 Z2660 52),Z3876,(R Z6202 u104 104)⟩⟩,⟨⟨⟨(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),(R Z6737 u71 71),(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38)⟩,Z1548,(R u57 (R u27 Z3014 27) 57),(R (R Z4855 u8 8) u72 72)⟩,⟨⟨Z681,(R (R Z7048 u71 71) u111 111),Z681,Z681⟩,(R u37 Z1885 37),Z3302,(R Z5314 u22 22)⟩,⟨⟨(R u91 Z980 91),(R Z7266 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2374,Z3635,Z5860⟩,⟨⟨Z1356,Z7691,Z1356,Z1356⟩,(R (R Z2779 u22 22) u38 38),(R (R (R Z4753 u8 8) u22 22) u72 72),(R Z6286 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6521,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1399 27),(R Z7745 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2867,(R (R Z4783 u8 8) u72 72)⟩,⟨⟨Z497,Z6773,Z497,Z497⟩,Z1606,Z3178,(R (R Z4888 u8 8) u72 72)⟩,⟨⟨(R u80 Z751 80),(R Z7125 u71 71),(R u80 Z751 80),(R u80 Z751 80)⟩,Z2152,Z3380,Z5414⟩,⟨⟨(R u82 Z1139 82),Z7350,(R u82 Z1139 82),(R u82 Z1139 82)⟩,(R u108 Z2473 108),Z3749,(R Z6022 u119 119)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6606 u104 104),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1470,(R (R Z7809 u104 104) u111 111),Z1470,Z1470⟩,(R u57 Z2929 57),(R (R (R Z4801 u8 8) u22 22) u72 72)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z6834 u111 111),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u37 (R u1 Z1677 1) 37),Z3211,Z5038⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R Z7161 u71 71) u119 119),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,(R u108 Z2260 108),Z3447,(R Z5505 u22 22)⟩,⟨⟨Z1210,(R Z7397 u119 119),Z1210,Z1210⟩,(R u52 Z2648 52),Z3837,(R (R Z6149 u71 71) u111 111)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z6665 u119 119),(R Z166 u8 8),(R Z166 u8 8)⟩,Z1513,(R u57 Z2953 57),(R (R Z4834 u8 8) u72 72)⟩,⟨⟨(R Z643 u5 5),Z6871,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1818,Z3273,Z5154⟩,⟨⟨(R u82 Z930 82),Z7237,(R u82 Z930 82),(R u82 Z930 82)⟩,Z2332,Z3591,Z5770⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7665 u104 104) u119 119),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u52 Z2664 52),(R (R Z3995 u8 8) u72 72),Z6223⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z6743 u71 71) u111 111),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,Z1552,(R u121 (R u91 Z3040 91) 121),(R (R Z4860 u8 8) u72 72)⟩,⟨⟨(R u6 Z691 6),(R Z7057 u71 71),(R u6 Z691 6),(R u6 Z691 6)⟩,(R (R (R Z2034 u8 8) u38 38) u39 39),Z3316,(R Z5319 u22 22)⟩,⟨⟨(R u52 Z1008 52),(R Z7271 u104 104),(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R (R Z2379 u102 102) u109 109),Z3660,Z5871⟩,⟨⟨(R u91 Z1378 91),Z7696,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2801 u117 117),(R (R Z4759 u8 8) u72 72),Z6472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6529,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1421 91),Z7756,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u52 Z2872 52),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨Z507,Z6778,Z507,Z507⟩,(R Z1631 u16 16),Z3192,(R (R Z4892 u8 8) u72 72)⟩,⟨⟨(R u80 Z807 80),(R Z7131 u71 71),(R u80 Z807 80),(R u80 Z807 80)⟩,(R u108 Z2158 108),Z3388,(R Z5432 u22 22)⟩,⟨⟨(R u21 Z1152 21),(R Z7357 u111 111),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u57 Z2490 57),Z3763,(R Z6101 u71 71)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6618 u104 104),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1495 u85 85),(R (R Z7817 u104 104) u119 119),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u121 Z2934 121),(R (R (R Z4805 u8 8) u22 22) u72 72)⟩,⟨⟨(R u80 Z592 80),(R Z6840 u104 104),(R u80 Z592 80),(R u80 Z592 80)⟩,(R Z1734 u38 38),(R Z3260 u111 111),Z5082⟩,⟨⟨(R u82 Z911 82),(R Z7171 u71 71),(R u82 Z911 82),(R u82 Z911 82)⟩,(R u108 Z2265 108),Z3519,Z5675⟩,⟨⟨(R Z1226 u8 8),(R Z7638 u111 111),(R Z1226 u8 8),(R Z1226 u8 8)⟩,(R u52 Z2652 52),Z3860,(R Z6160 u71 71)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z6678 u111 111),(R Z188 u72 72),(R Z188 u72 72)⟩,Z1527,(R u121 Z2976 121),(R (R Z4841 u8 8) u72 72)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z6876 u111 111) u119 119),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R u52 Z1837 52),Z3277,Z5184⟩,⟨⟨(R u82 Z934 82),Z7245,(R u82 Z934 82),(R u82 Z934 82)⟩,Z2342,Z3613,Z5780⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z7676 u119 119),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u37 Z2703 37),Z4151,Z6230⟩⟩,⟨⟨⟨(R u65 Z443 65),Z6753,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u27 Z1560 27),(R u57 Z3111 57),(R (R Z4866 u8 8) u72 72)⟩,⟨⟨Z703,(R Z7065 u71 71),Z703,Z703⟩,(R u57 Z2067 57),Z3337,Z5377⟩,⟨⟨(R u82 Z1026 82),(R (R Z7285 u111 111) u119 119),(R u82 Z1026 82),(R u82 Z1026 82)⟩,Z2388,Z3668,(R Z5958 u71 71)⟩,⟨⟨(R u91 Z1382 91),(R (R Z7710 u104 104) u119 119),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2810,(R (R Z4765 u8 8) u72 72),Z6483⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16044 ok16044)
