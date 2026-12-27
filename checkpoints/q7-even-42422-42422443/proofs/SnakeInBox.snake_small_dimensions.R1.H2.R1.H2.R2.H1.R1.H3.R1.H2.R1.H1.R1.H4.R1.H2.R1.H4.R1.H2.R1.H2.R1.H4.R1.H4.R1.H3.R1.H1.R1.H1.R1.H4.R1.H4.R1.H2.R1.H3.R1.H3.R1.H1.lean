import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s40083 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 57349) (lf 57349)) (node (lf 106113677893785) (lf 900827140340645946) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575583) (lf 9371846803936382615596) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079493) (lf 6936615357632695353352) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 6198790635083801870468) (lf 3342663) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941189316623) (lf 783712106733486108) (lf 26941189316623) (lf 26941189316623)) (node (lf 127008023060679) (lf 846775145363636232) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057823917) (lf 8707556834106585333772) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 417827) (lf 138548129792096) (lf 417827) (lf 417827)) (node (lf 647239) (lf 1112485875318915098) (lf 647239) (lf 647239)) (node (lf 1007733) (lf 8781496933888400261134) (lf 1007733) (lf 1007733))) (node (node (lf 1946378253) (lf 878307491057238046) (lf 1946378253) (lf 1946378253)) (node (lf 16845856923) (lf 8855473069064303984668) (lf 16845856923) (lf 16845856923)) (node (lf 1794139) (lf 936847140595564592) (lf 1794139) (lf 1794139)) (node (lf 17114816699) (lf 8781713116566119088160) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1597587) (lf 3178785) (lf 1597587) (lf 1597587)) (node (lf 6912532515) (lf 954873085252239432) (lf 6912532515) (lf 6912532515)) (node (lf 11806208975238779502624) (lf 9297996781644673400884) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15504023753) (lf 6936696422425988169736) (lf 15504023753) (lf 15504023753))) (node (node (lf 918820095555379332) (lf 3342673) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 131403519221903) (lf 1080956279210246184) (lf 131403519221903) (lf 131403519221903)) (node (lf 13490512069) (lf 1071955126732570632) (lf 13490512069) (lf 13490512069)) (node (lf 69826438291503) (lf 6936768482219049484300) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5838725143) (lf 107213659177000) (lf 5838725143) (lf 5838725143)) (node (lf 466967) (lf 9297933715856727310360) (lf 466967) (lf 466967)) (node (lf 1513262256791076936) (lf 806241101060374560) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056403) (lf 108861986488346) (lf 2056403) (lf 2056403))) (node (node (lf 12684861581) (lf 900827139132686376) (lf 12684861581) (lf 12684861581)) (node (lf 35738221912093) (lf 8855301933377975222302) (lf 35738221912093) (lf 35738221912093)) (node (lf 138553096569036) (lf 1071960077420576828) (lf 138553096569036) (lf 138553096569036)) (node (lf 16980598973) (lf 114362497499206) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1543577607) (lf 3309873) (lf 1543577607) (lf 1543577607)) (node (lf 11342766217) (lf 1026938375871692886) (lf 11342766217) (lf 11342766217)) (node (lf 12953526433) (lf 1080969471202164800) (lf 12953526433) (lf 12953526433)) (node (lf 7449976939) (lf 8707655911099364409352) (lf 7449976939) (lf 7449976939))) (node (node (lf 927837191354318991) (lf 3359079) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 62125695672361) (lf 837768496401563700) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027399305) (lf 891811141905858572) (lf 14027399305) (lf 14027399305)) (node (lf 9372026984762366017710) (lf 8707800028486463782924) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 31338296188937) (lf 131954482741360) (lf 31338296188937) (lf 31338296188937)) (node (lf 1368215) (lf 756690505747988508) (lf 1368215) (lf 1368215)) (node (lf 14698602707) (lf 1071944679626792992) (lf 14698602707) (lf 14698602707)) (node (lf 16980549861) (lf 8707745992987516633114) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014166282383) (lf 954870334929666092) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916399599773) (lf 810740299956912168) (lf 103916399599773) (lf 103916399599773)) (node (lf 8523571231) (lf 936857579513495603) (lf 8523571231) (lf 8523571231)) (node (lf 17114718399) (lf 8781541988576371720240) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 13356032135) (lf 3309885) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350157) (lf 126456924405862) (lf 33538393350157) (lf 33538393350157)) (node (lf 97926681115941660810297348) (lf 135805524607027) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129722712109) (lf 5682236762817187397644) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 114909770817677) (lf 3441009) (lf 114909770817677) (lf 114909770817677)) (node (lf 106114751766697) (lf 1080969473349779520) (lf 106114751766697) (lf 106114751766697)) (node (lf 1053962173398220994) (lf 1112496869630050318) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1974511) (lf 96766553096206) (lf 1974511) (lf 1974511))) (node (node (lf 85232590957989897477251082) (lf 878300893853155356) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416622761) (lf 837755299040804892) (lf 12416622761) (lf 12416622761)) (node (lf 5839052823) (lf 13959299123) (lf 5839052823) (lf 5839052823)) (node (lf 1693419988264583224) (lf 7305703374689027883040) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 35736342732825) (lf 1080971124630487086) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808194401632412) (lf 9298239969427482083368) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15369789603) (lf 1112519965682810988) (lf 15369789603) (lf 15369789603)) (node (lf 3514795) (lf 8781713137456840015942) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286727) (lf 3326223) (lf 286727) (lf 286727)) (node (lf 864779649745649816) (lf 1035935129162006586) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325179) (lf 9371909854331165917228) (lf 17114325179) (lf 17114325179)) (node (lf 61029808136231) (lf 8707502788712033533960) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7379454317793767399558) (lf 3490121) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026184060943) (lf 1134992877669023772) (lf 61026184060943) (lf 61026184060943)) (node (lf 7896134315035445444742) (lf 882780301741817864) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8855504637150434525356) (lf 6936696424625011425292) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5704491027) (lf 3416479) (lf 5704491027) (lf 5704491027)) (node (lf 1466531) (lf 7379400274593406222360) (lf 1466531) (lf 1466531)) (node (lf 647183) (lf 1112496870435356698) (lf 647183) (lf 647183)) (node (lf 811091) (lf 8781532962685419290638) (lf 811091) (lf 811091))) (node (node (lf 4093911069) (lf 107212987695134) (lf 4093911069) (lf 4093911069)) (node (lf 35738222026797) (lf 6862945487022662680606) (lf 35738222026797) (lf 35738222026797)) (node (lf 6107586587) (lf 1062946277069520944) (lf 6107586587) (lf 6107586587)) (node (lf 68727732019261) (lf 114361021104176) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 872488965) (lf 3391779) (lf 872488965) (lf 872488965)) (node (lf 11745419427) (lf 1035937878545055816) (lf 11745419427) (lf 11745419427)) (node (lf 106115691421857) (lf 1080962874132398132) (lf 106115691421857) (lf 106115691421857)) (node (lf 15503794345) (lf 8707583853505326350344) (lf 15503794345) (lf 15503794345))) (node (node (lf 1171471) (lf 3162463) (lf 1171471) (lf 1171471)) (node (lf 16040583343) (lf 900814493138354220) (lf 16040583343) (lf 16040583343)) (node (lf 114912455614601) (lf 1112473779751305228) (lf 114912455614601) (lf 114912455614601)) (node (lf 110621361578709332567638062) (lf 8707655913298387664908) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14429659287) (lf 107214464483380) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123072213014) (lf 9371846792941266337816) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 132505178595473) (lf 882793495881351200) (lf 132505178595473) (lf 132505178595473)) (node (lf 1728691) (lf 6936768489915630878746) (lf 1728691) (lf 1728691))) (node (node (lf 2214846491) (lf 1035935127954047016) (lf 2214846491) (lf 2214846491)) (node (lf 68723570810925) (lf 1080950779504492574) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135026967093543068) (lf 891820486345408580) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 2072813) (lf 130855843250256) (lf 2072813) (lf 2072813)))) (node (node (node (lf 2617368583) (lf 3424565) (lf 2617368583) (lf 2617368583)) (node (lf 828759099802173576) (lf 126456924258400) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 565315) (lf 8855401035659521736776) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 8707709954294892953608) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316511015053) (lf 3539303) (lf 97316511015053) (lf 97316511015053)) (node (lf 91882494649641645491191848) (lf 1080962876280012852) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 876635) (lf 1112518859728715788) (lf 876635) (lf 876635)) (node (lf 9372022478413690945710) (lf 6936669404126758780942) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10268893321) (lf 878288798956634136) (lf 10268893321) (lf 10268893321)) (node (lf 1515577) (lf 6862963500321660567580) (lf 1515577) (lf 1515577)) (node (lf 5704933445) (lf 11812134960) (lf 5704933445) (lf 5704933445)) (node (lf 16443547829) (lf 8781541976481743814682) (lf 16443547829) (lf 16443547829))) (node (node (lf 720663361889681550) (lf 1035935128222482476) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 106115557138589) (lf 837761896110571560) (lf 106115557138589) (lf 106115557138589)) (node (lf 12913288357932333383710) (lf 1062958375723958342) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 17114734785) (lf 7305793462074738245692) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 22541666164741) (lf 3440961) (lf 22541666164741) (lf 22541666164741)) (node (lf 12685025453) (lf 1135039060579942512) (lf 12685025453) (lf 12685025453)) (node (lf 125908377182341) (lf 639585921863368712) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129722662957) (lf 6936615359831718608908) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 114910844559497) (lf 3359091) (lf 114910844559497) (lf 114910844559497)) (node (lf 132503030833297) (lf 109960827240520) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027432077) (lf 936847138313863182) (lf 14027432077) (lf 14027432077)) (node (lf 16175194289) (lf 114358739402766) (lf 16175194289) (lf 16175194289))) (node (node (lf 120409073885339) (lf 954870333855924252) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416524441) (lf 7379562406379015110684) (lf 12416524441) (lf 12416524441)) (node (lf 14430036119) (lf 15839158380) (lf 14430036119) (lf 14430036119)) (node (lf 8389615707) (lf 7231970441589584003104) (lf 8389615707) (lf 8389615707))) (node (node (lf 10625612834976808796184) (lf 878304193998700596) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592315) (lf 7379508371979579588652) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 76974940848136) (lf 1876069) (lf 1876069)) (lf 3211529)))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 900827140743299136) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 1080958476622889004) (lf 1581121) (lf 1581121)) (node (lf 15504007367) (lf 6936669400828223897608) (lf 15504007367) (lf 15504007367))) (node (node (lf 221195) (lf 3260747) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 900806796556959774) (lf 11879702695) (lf 11879702695)) (node (lf 1646665) (lf 891787500996575240) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 8781370831999322030092) (lf 1957999) (lf 1957999))) (node (node (lf 5704687645) (lf 3383707) (lf 5704687645) (lf 5704687645)) (node (lf 11363716799950966136882) (lf 6862900447727854010392) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027448463) (lf 1112503467505221658) (lf 14027448463) (lf 14027448463)) (node (lf 2056437) (lf 8707800029585975410702) (lf 2056437) (lf 2056437))) (node (node (lf 103914654638235) (lf 1135014319085289502) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064504349) (lf 7379472335485979164702) (lf 33539064504349) (lf 33539064504349)) (node (lf 14698569883) (lf 1112519961656279088) (lf 14698569883) (lf 14698569883)) (node (lf 1711436586065690684) (lf 108864268189756) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 4630618117) (lf 3408169) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 1135017070347386952) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575585) (lf 9298239976024551850036) (lf 12953575585) (lf 12953575585)) (node (lf 16174882985) (lf 107761266884616) (lf 16174882985) (lf 16174882985))) (node (node (lf 87420906365063) (lf 3440993) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959783715618958) (lf 1035922481959714860) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027399365) (lf 12013633548) (lf 14027399365) (lf 14027399365)) (node (lf 132507192058031) (lf 8781496932788888633356) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429708439) (lf 109960827043851) (lf 14429708439) (lf 14429708439)) (node (lf 1515671) (lf 711654509474201628) (lf 1515671) (lf 1515671)) (node (lf 8855378520966094717072) (lf 891800695136108576) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121131109) (lf 8707655920994969059354) (lf 8121131109) (lf 8121131109))) (node (node (lf 4228128799) (lf 107213658980392) (lf 4228128799) (lf 4228128799)) (node (lf 95509714830349899516968988) (lf 6862963506918730334248) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6510305311) (lf 936856482619195460) (lf 6510305311) (lf 6510305311)) (node (lf 139104664527037) (lf 8707709976285125509168) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9597689991) (lf 3408183) (lf 9597689991) (lf 9597689991)) (node (lf 12550774947) (lf 13087211616) (lf 12550774947) (lf 12550774947)) (node (lf 1630403) (lf 9298239987019668127816) (lf 1630403) (lf 1630403)) (node (lf 16040943843) (lf 8707745983091911983112) (lf 16040943843) (lf 16040943843))) (node (node (lf 114908697059465) (lf 3309933) (lf 114908697059465) (lf 114908697059465)) (node (lf 11216124835161333661736) (lf 102264245846074) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1794253) (lf 806232303759261710) (lf 1794253) (lf 1794253)) (node (lf 62129856716849) (lf 8707556835206096961550) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12416393353) (lf 900827138058944536) (lf 12416393353) (lf 12416393353)) (node (lf 8120639541) (lf 9297933718055750565916) (lf 8120639541) (lf 8120639541)) (node (lf 14295916741) (lf 13153894451) (lf 14295916741) (lf 14295916741)) (node (lf 991351) (lf 96767761055776) (lf 991351) (lf 991351))) (node (node (lf 855771350710796430) (lf 1135014320024813612) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139101174472861) (lf 9371783751342576058408) (lf 139101174472861) (lf 139101174472861)) (node (lf 193520556703776) (lf 1112519963132674118) (lf 193520556703776) (lf 193520556703776)) (node (lf 17047716032) (lf 7674737355146901635140) (lf 17047716032) (lf 17047716032)))) (node (node (node (lf 9740205152082650513412) (lf 3178821) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15906349229) (lf 702645114417414168) (lf 15906349229) (lf 15906349229)) (node (lf 8412670172895966150788) (lf 720650710592782344) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13429734148749317144620) (lf 8707502790911056789516) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7674638247921714299016) (lf 3252619) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7084346957107568115856) (lf 109960827437128) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1941709) (lf 1071955127135223822) (lf 1941709) (lf 1941709)) (node (lf 16175177905) (lf 7231916388498450808846) (lf 16175177905) (lf 16175177905))) (node (node (lf 981871590655615122) (lf 1035935127148740636) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11585104751533025091634) (lf 8855301932278463594524) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14430150809) (lf 16577839214) (lf 14430150809) (lf 14430150809)) (node (lf 8523833403) (lf 7674728328156437577760) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625756967207516209176) (lf 107214464090164) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228341807) (lf 837764095133827116) (lf 4228341807) (lf 4228341807)) (node (lf 1603345245797105732) (lf 7305541231908302716936) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3326217)))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 1035935129564659776) (lf 1368103) (lf 1368103)) (node (lf 35738221944865) (lf 8855337970971087274030) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407143526599) (lf 8707556831907562078216) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1206988891270258698) (lf 3211601) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 97318524477583) (lf 1134993977180651550) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535120437257) (lf 936823497270362120) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897071) (lf 108861046964236) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10182981059645553180676) (lf 13087014923) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 134152768102578) (lf 6862963498122637312024) (lf 134152768102578) (lf 134152768102578)) (node (lf 1071971074416623758) (lf 10737836064) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2056439) (lf 8707583863400931000346) (lf 2056439) (lf 2056439))) (node (node (lf 12684861595) (lf 878304193193394216) (lf 12684861595) (lf 12684861595)) (node (lf 68723570860061) (lf 8855211861385427648542) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980336797) (lf 1112496872717058108) (lf 16980336797) (lf 16980336797)) (node (lf 2072827) (lf 108864805060676) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221601413) (lf 3359023) (lf 13221601413) (lf 13221601413)) (node (lf 1333096278779019272) (lf 1080980471888609364) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 12953559217) (lf 1135009369001033786) (lf 12953559217) (lf 12953559217)) (node (lf 126459139653800) (lf 130851011411976) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 113811198828687) (lf 3375461) (lf 113811198828687) (lf 113811198828687)) (node (lf 35737416622121) (lf 864786795630952494) (lf 35737416622121) (lf 35737416622121)) (node (lf 13490495625) (lf 1112485874379390988) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452495) (lf 8781532961585907662860) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214797335) (lf 13087408224) (lf 2214797335) (lf 2214797335)) (node (lf 1466519) (lf 6641584557038233780252) (lf 1466519) (lf 1466519)) (node (lf 5839167571) (lf 1062937480237834272) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 8707709964190497603610) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357615255) (lf 878300894926897196) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472891) (lf 6862999535715749363752) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510207007) (lf 1062957272185798724) (lf 6510207007) (lf 6510207007)) (node (lf 8523735103) (lf 8707746005082144538672) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 10134610055) (lf 3359035) (lf 10134610055) (lf 10134610055)) (node (lf 128655344124076) (lf 1080989267981631588) (lf 128655344124076) (lf 128655344124076)) (node (lf 55531042054213) (lf 1080989262411497568) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056427) (lf 8781541966586139164680) (lf 2056427) (lf 2056427))) (node (node (lf 88520417976457) (lf 3285391) (lf 88520417976457) (lf 88520417976457)) (node (lf 97318524493969) (lf 963875883037933632) (lf 97318524493969) (lf 97318524493969)) (node (lf 1925327) (lf 806241099852414990) (lf 1925327) (lf 1925327)) (node (lf 1657386792661942320) (lf 7305631307199385174030) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 32437673631771) (lf 107212585238552) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825541145) (lf 810733701276532764) (lf 3825541145) (lf 3825541145)) (node (lf 16443416773) (lf 13288128563) (lf 16443416773) (lf 16443416773)) (node (lf 2089207) (lf 114359947362336) (lf 2089207) (lf 2089207))) (node (node (lf 53328528793629) (lf 954870335063883822) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100905906333) (lf 9371810772940340330536) (lf 139100905906333) (lf 139100905906333)) (node (lf 6913024035) (lf 1112518864292118608) (lf 6913024035) (lf 6913024035)) (node (lf 3162371) (lf 8781587035567761784900) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92918464454791) (lf 3342661) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304007577741) (lf 900803498022076440) (lf 130304007577741) (lf 130304007577741)) (node (lf 98530627489893313900199942) (lf 9127780360) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507057873125) (lf 6936669403027247153164) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497287824) (lf 117657408634966) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 5436465223) (lf 16577151002) (lf 5436465223) (lf 5436465223)) (node (lf 1974481) (lf 8781442890692871716878) (lf 1974481) (lf 1974481))) (node (node (lf 1286173) (lf 878294296917508126) (lf 1286173) (lf 1286173)) (node (lf 12819341499) (lf 963856088607408156) (lf 12819341499) (lf 12819341499)) (node (lf 14363033752) (lf 882802291974373424) (lf 14363033752) (lf 14363033752)) (node (lf 16980599003) (lf 8707755003485306273824) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521357598865) (lf 107214464286772) (lf 88521357598865) (lf 88521357598865)) (node (lf 8523341871) (lf 900814489917128748) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681093) (lf 5682236760618164142088) (lf 130307497681093) (lf 130307497681093)) (lf 3260685))))) (node (node (node (node (node (lf 155653) (lf 3244303) (lf 155653) (lf 155653)) (node (lf 106113677893777) (lf 954870335869190202) (lf 106113677893777) (lf 106113677893777)) (node (lf 17114341567) (lf 954857687056285740) (lf 17114341567) (lf 17114341567)) (node (lf 1099008066820260036) (lf 7231763262812585050120) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 7379382255801213173892) (lf 3375433) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026184060967) (lf 900805697045331996) (lf 61026184060967) (lf 61026184060967)) (node (lf 127008023109831) (lf 846751504722788360) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104127590573) (lf 8781343810401557757964) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161240211) (lf 3219847) (lf 14161240211) (lf 14161240211)) (node (lf 417811) (lf 139647641436256) (lf 417811) (lf 417811)) (node (lf 7449731143) (lf 846775146571595802) (lf 7449731143) (lf 7449731143)) (node (lf 958547) (lf 7305793436785970806798) (lf 958547) (lf 958547))) (node (node (lf 4093878299) (lf 900827138461597726) (lf 4093878299) (lf 4093878299)) (node (lf 9224227824150620029082) (lf 1080949680529866780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 745555) (lf 1112503468981616688) (lf 745555) (lf 745555)) (node (lf 16846119099) (lf 103365904662576) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597603) (lf 3211553) (lf 1597603) (lf 1597603)) (node (lf 6912598055) (lf 963880284506996808) (lf 6912598055) (lf 6912598055)) (node (lf 11806208975238511067168) (lf 864790090944610356) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15504023721) (lf 7231844327605877866504) (lf 15504023721) (lf 15504023721))) (node (node (lf 918828891648401540) (lf 3391829) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11745419407) (lf 810742500590780460) (lf 11745419407) (lf 11745419407)) (node (lf 13490512069) (lf 1112519958971924488) (lf 13490512069) (lf 13490512069)) (node (lf 110621361578709332567834702) (lf 7231916387398939181068) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10268893331) (lf 94567664214060) (lf 10268893331) (lf 10268893331)) (node (lf 516135) (lf 810731503863889944) (lf 516135) (lf 516135)) (node (lf 1513271052884099144) (lf 1112492472791433248) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2056371) (lf 114359544709146) (lf 2056371) (lf 2056371))) (node (node (lf 846764701413228684) (lf 954870334661230632) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723839311917) (lf 8855337962174994251806) (lf 68723839311917) (lf 68723839311917)) (node (lf 119860996178076) (lf 1112519962461585468) (lf 119860996178076) (lf 119860996178076)) (node (lf 16980549869) (lf 129755660517446) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 2617319431) (lf 3326257) (lf 2617319431) (lf 2617319431)) (node (lf 12416589993) (lf 1035945575126450262) (lf 12416589993) (lf 12416589993)) (node (lf 12953460897) (lf 1135012667535917120) (lf 12953460897) (lf 12953460897)) (node (lf 7315742819) (lf 8781442887394336833544) (lf 7315742819) (lf 7315742819))) (node (node (lf 927837191354310790) (lf 3408231) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 62126769446957) (lf 864790094165835828) (lf 62126769446957) (lf 62126769446957)) (node (lf 1646729) (lf 1112497969007476748) (lf 1646729) (lf 1646729)) (node (lf 8855513644349823500462) (lf 8781587004781436207116) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10330428900450345598984) (lf 13087408248) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2023591) (lf 8855193845887406506012) (lf 2023591) (lf 2023591)) (node (lf 14430134419) (lf 1071944680231256096) (lf 14430134419) (lf 14430134419)) (node (lf 16980549845) (lf 8781532969282489057306) (lf 16980549845) (lf 16980549845))) (node (node (lf 87421577519247) (lf 963877534184423468) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021037) (lf 9297969753449839362088) (lf 139100906021037) (lf 139100906021037)) (node (lf 8523538463) (lf 936857586157355078) (lf 8523538463) (lf 8523538463)) (node (lf 1148555360443678910) (lf 8707800048277673082928) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477755949) (lf 1135033563021803622) (lf 59927477755949) (lf 59927477755949)) (node (lf 11953940565910645915652) (lf 806221308240166920) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 59930565189677) (lf 5903597691702104670220) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 114910844559501) (lf 3457393) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318390276241) (lf 105562780926016) (lf 97318390276241) (lf 97318390276241)) (node (lf 14027432133) (lf 891790796242968590) (lf 14027432133) (lf 14027432133)) (node (lf 16175194321) (lf 103363622961166) (lf 16175194321) (lf 16175194321))) (node (node (lf 85232590957988797898440714) (lf 878304192388087836) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416622745) (lf 8855274910680699322396) (lf 12416622745) (lf 12416622745)) (node (lf 12618104419007622332438) (lf 13960110160) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 206716307161144) (lf 7674638256163890004000) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 53328528777241) (lf 107214061633582) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298010295745849426076) (lf 1134999473396580392) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15772475619) (lf 5239505895649074839560) (lf 15772475619) (lf 15772475619)) (node (lf 3547567) (lf 8781713142954398154832) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3178773) (lf 548871) (lf 548871)) (node (lf 864779649745649808) (lf 1080971125435793466) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12819226783) (lf 1080958476085887020) (lf 12819226783) (lf 12819226783)) (node (lf 13208400242012121219110) (lf 8781289765007005958152) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7379454317793767399556) (lf 3539273) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61026049777679) (lf 756691608480841758) (lf 61026049777679) (lf 61026049777679)) (node (lf 8486430125394151096454) (lf 1112496869227397128) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9298240007368015970476) (lf 7231844329804901122060) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3557007385) (lf 3441021) (lf 3557007385) (lf 3557007385)) (node (lf 1466515) (lf 8855139800492854706200) (lf 1466515) (lf 1466515)) (node (lf 7449731087) (lf 891811142845382682) (lf 7449731087) (lf 7449731087)) (node (lf 811059) (lf 7674737325460087685134) (lf 811059) (lf 811059))) (node (node (lf 33537319477261) (lf 1026927928028200990) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026781) (lf 8855193846986918133790) (lf 35738222026781) (lf 35738222026781)) (node (lf 1794259) (lf 1112518862144634928) (lf 1794259) (lf 1794259)) (node (lf 68727329366077) (lf 129754184122416) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 73733) (lf 3457315) (lf 73733) (lf 73733)) (node (lf 15503581351) (lf 1080973869248479299) (lf 15503581351) (lf 15503581351)) (node (lf 12953575613) (lf 1135006070466150452) (lf 12953575613) (lf 12953575613)) (node (lf 16175112393) (lf 8781370829800298774536) (lf 16175112393) (lf 16175112393))) (node (node (lf 9961593097067773902854) (lf 3211615) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16040452239) (lf 954857688666898476) (lf 16040452239) (lf 16040452239)) (node (lf 1646791) (lf 806232303625043980) (lf 1646791) (lf 1646791)) (node (lf 110621361578709332299202606) (lf 8781442889593360089100) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10671546515) (lf 107214867136570) (lf 10671546515) (lf 10671546515)) (node (lf 1515699) (lf 1134990677303558168) (lf 1515699) (lf 1515699)) (node (lf 132505178546321) (lf 1112496870838009888) (lf 132505178546321) (lf 132505178546321)) (node (lf 9224480056518695862450) (lf 7231916395095520575514) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18144022421519) (lf 1080971124227833896) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570810909) (lf 86869472444446) (lf 68723570810909) (lf 68723570810909)) (node (lf 138552693850268) (lf 1112497972765573188) (lf 138552693850268) (lf 138552693850268)) (node (lf 16980484285) (lf 130857722298476) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 4764852231) (lf 3473717) (lf 4764852231) (lf 4764852231)) (node (lf 11745468579) (lf 131948912312331) (lf 11745468579) (lf 11745468579)) (node (lf 581699) (lf 1080973869248675912) (lf 581699) (lf 581699)) (node (lf 15906726115) (lf 8781496930589865377800) (lf 15906726115) (lf 15906726115))) (node (node (lf 114908697059469) (lf 3178861) (lf 114908697059469) (lf 114908697059469)) (node (lf 11216124826914795126824) (lf 1135006071808557108) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12175328519692063621130) (lf 1071955127001006092) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1974385) (lf 7231817309306648477710) (lf 1974385) (lf 1974385))) (node (node (lf 101715631349897) (lf 878296495538143256) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543157) (lf 7379472334386467536924) (lf 4362543157) (lf 4362543157)) (node (lf 7852433477) (lf 16577331248) (lf 7852433477) (lf 7852433477)) (node (lf 16443416757) (lf 8707800036183045177370) (lf 16443416757) (lf 16443416757))) (node (node (lf 855771900802187414) (lf 1080958476085649452) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 139101174472885) (lf 8855274917277769089064) (lf 139101174472885) (lf 139101174472885)) (node (lf 12913288357932064948254) (lf 1112518863621029958) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 16980517057) (lf 8707746011679214305340) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 40134926082057) (lf 3506497) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686285) (lf 1144046259834699888) (lf 11879686285) (lf 11879686285)) (node (lf 8412670172896167502018) (lf 1112467182413004808) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 68727060930605) (lf 7231763265011608305676) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114910844690577) (lf 3391859) (lf 114910844690577) (lf 114910844690577)) (node (lf 106114751733905) (lf 1026930675867746376) (lf 106114751733905) (lf 106114751733905)) (node (lf 1679557) (lf 1112503466699915278) (lf 1679557) (lf 1679557)) (node (lf 132507191877809) (lf 129751902421006) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 102815008776339) (lf 963877533110681628) (lf 102815008776339) (lf 102815008776339)) (node (lf 864792845361676440) (lf 7822284264148849655836) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 118211661586583) (lf 16577822828) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 8707709967489032486944) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625756950164884652056) (lf 878307492533633076) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592303) (lf 810742497369554988) (lf 4362592303) (lf 4362592303)) (node (lf 59930162520133) (lf 6493884492663606050824) (lf 59930162520133) (lf 59930162520133)) (lf 3227913)))) (node (node (node (node (lf 1204357) (lf 3473689) (lf 1204357) (lf 1204357)) (node (lf 1306097771362959395) (lf 954870336271843392) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 35738356260913) (lf 9298239971626505338924) (lf 35738356260913) (lf 35738356260913)) (node (lf 16040911047) (lf 7231817306008113594376) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3293515) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 963857191340261406) (lf 12819243183) (lf 12819243183)) (node (lf 44535120453701) (lf 1112497968739041288) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574827) (lf 96766418878476) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10182836931263069306884) (lf 3441023) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 103366442524850) (lf 8855148807692109463576) (lf 103366442524850) (lf 103366442524850)) (node (lf 16040714439) (lf 1062947928685772826) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 8781713106670514438158) (lf 2007267) (lf 2007267))) (node (node (lf 10805813403) (lf 1144021518340046878) (lf 10805813403) (lf 10805813403)) (node (lf 68723570860085) (lf 7822194193255813709854) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846119067) (lf 882808885621522483) (lf 16846119067) (lf 16846119067)) (node (lf 14020088513050675347516) (lf 114361826410556) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 565253) (lf 3424553) (lf 565253) (lf 565253)) (node (lf 31339370061833) (lf 1144024269602144328) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115557171361) (lf 864793389479493690) (lf 106115557171361) (lf 106115557171361)) (node (lf 131956832239816) (lf 108860778528776) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 96217938927759) (lf 3490145) (lf 96217938927759) (lf 96217938927759)) (node (lf 1450033) (lf 1080958478233501740) (lf 1450033) (lf 1450033)) (node (lf 14027399365) (lf 9396215820) (lf 14027399365) (lf 14027399365)) (node (lf 140203907735727) (lf 7305793435686459179020) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429642887) (lf 109964250185800) (lf 14429642887) (lf 14429642887)) (node (lf 2023609) (lf 8855148809891132719132) (lf 2023609) (lf 2023609)) (node (lf 1080978823360118928) (lf 1112497970349654048) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121131093) (lf 8781442897289941483546) (lf 8121131093) (lf 8121131093))) (node (node (lf 2080595983) (lf 1135014319756378152) (lf 2080595983) (lf 2080595983)) (node (lf 106115557187765) (lf 7084324435803647606824) (lf 106115557187765) (lf 106115557187765)) (node (lf 8523620439) (lf 1112503470323793988) (lf 8523620439) (lf 8523620439)) (node (lf 16980549821) (lf 8781496952580097933360) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 10134560903) (lf 10134560903)) (node (lf 15772115117) (lf 138551552344160) (lf 15772115117) (lf 15772115117)) (node (lf 1728707) (lf 1144024264971583560) (lf 1728707) (lf 1728707)) (node (lf 16846282987) (lf 8781532959386884407304) (lf 16846282987) (lf 16846282987))) (node (node (lf 97317584773263) (lf 3342701) (lf 97317584773263) (lf 97317584773263)) (node (lf 97318524526761) (lf 1080966174814896186) (lf 97318524526761) (lf 97318524526761)) (node (lf 1925325) (lf 1112477078420455438) (lf 1925325) (lf 1925325)) (node (lf 62129722499121) (lf 87970459942926) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 828750302635278472) (lf 107212585041944) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543145) (lf 7379481341585722294300) (lf 4362543145) (lf 4362543145)) (node (lf 14295916741) (lf 13154803780) (lf 14295916741) (lf 14295916741)) (node (lf 1040503) (lf 103364830920736) (lf 1040503) (lf 1040503))) (node (node (lf 1318945) (lf 878300895061114926) (lf 1318945) (lf 1318945)) (node (lf 103915996946589) (lf 864783493874843688) (lf 103915996946589) (lf 103915996946589)) (node (lf 1859683) (lf 1062963868517138483) (lf 1859683) (lf 1859683)) (node (lf 139654890127552) (lf 8707755023276515573828) (lf 139654890127552) (lf 139654890127552)))) (node (node (node (lf 9740205152083657170950) (lf 3195205) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15906218125) (lf 711652313672171544) (lf 15906218125) (lf 15906218125)) (node (lf 1630279) (lf 806232303356608520) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314407980) (lf 8781289767206029213708) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7674638256168252850316) (lf 3375481) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8855301943827497320616) (lf 1135017066924834888) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1679501) (lf 1112519959374577678) (lf 1679501) (lf 1679501)) (node (lf 16175177937) (lf 7305703364793423233038) (lf 16175177937) (lf 16175177937))) (node (node (lf 981886983952629915) (lf 1080971123422527516) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 94905178124558541550665754) (lf 8855337961075482624028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14295834777) (lf 846775148047990832) (lf 14295834777) (lf 14295834777)) (node (lf 8255266875) (lf 8707745996286051516448) (lf 8255266875) (lf 8255266875))) (node (node (lf 88521357631641) (lf 1026927929504596020) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228341791) (lf 8855274919476792344620) (lf 4228341791) (lf 4228341791)) (node (lf 1603345246266892356) (lf 7674476113383164837896) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3178765)))) (node (node (node (node (lf 1335431) (lf 3244315) (lf 1335431) (lf 1335431)) (node (lf 2751782947) (lf 1080971125838446656) (lf 2751782947) (lf 2751782947)) (node (lf 35737953509409) (lf 9371846805035894243374) (lf 35737953509409) (lf 35737953509409)) (node (lf 131407143297191) (lf 8781343808202534502408) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887652997285959254020) (lf 3244369) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403519221927) (lf 1144001176435408926) (lf 131403519221927) (lf 131403519221927)) (node (lf 1477220814650114056) (lf 1112503466297262088) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 69826572574767) (lf 114358605185036) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1237015) (lf 13087211531) (lf 1237015) (lf 1237015)) (node (lf 134153036538034) (lf 7379472332187444281368) (lf 134153036538034) (lf 134153036538034)) (node (lf 1712209) (lf 12013797408) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 96767358402586) (lf 2023651) (lf 2023651))) (node (node (lf 103914654638221) (lf 864783491727163403) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221977645) (lf 774706005379743774) (lf 35738221977645) (lf 35738221977645)) (node (lf 14295867549) (lf 1062952873400696883) (lf 14295867549) (lf 14295867549)) (node (lf 16980598973) (lf 114362363281476) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 107761535877253) (lf 3408175) (lf 107761535877253) (lf 107761535877253)) (node (lf 10920724719606218145800) (lf 116561319755860) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12953559201) (lf 8855337980866691924032) (lf 12953559201) (lf 12953559201)) (node (lf 131956832010408) (lf 7231916385199915925512) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 783713206245908614) (lf 3391845) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 62125695688745) (lf 963865987433283630) (lf 62125695688745) (lf 62125695688745)) (node (lf 13490495625) (lf 1112492471449255948) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452463) (lf 7674737324360576057356) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214797321) (lf 125357412974692) (lf 2214797321) (lf 2214797321)) (node (lf 1564839) (lf 6862945485923151052828) (lf 1564839) (lf 1564839)) (node (lf 6107603027) (lf 1062947929088426016) (lf 6107603027) (lf 6107603027)) (node (lf 8389566517) (lf 8781496940485470027802) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521357615247) (lf 878304193461829676) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399665325) (lf 7084360464600666636328) (lf 103916399665325) (lf 103916399665325)) (node (lf 8523620383) (lf 1112518863486812228) (lf 8523620383) (lf 8523620383)) (node (lf 14093884496544902529086) (lf 8781532981377116962864) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11208351879) (lf 3440955) (lf 11208351879) (lf 11208351879)) (node (lf 128655344107682) (lf 125357412778084) (lf 128655344107682) (lf 128655344107682)) (node (lf 11953940565910847266882) (lf 131949449314400) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1941613) (lf 8707800026287440527368) (lf 1941613) (lf 1941613))) (node (node (lf 97316510998665) (lf 3309935) (lf 97316510998665) (lf 97316510998665)) (node (lf 132503030849705) (lf 105562780729408) (lf 132503030849705) (lf 132503030849705)) (node (lf 1794243) (lf 1112485874513608718) (lf 1794243) (lf 1794243)) (node (lf 16175194349) (lf 7674566188674247294990) (lf 16175194349) (lf 16175194349))) (node (node (lf 50029859676187) (lf 1135014318682636312) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120639529) (lf 8855247889082935050268) (lf 8120639529) (lf 8120639529)) (node (lf 16443416773) (lf 13289021510) (lf 16443416773) (lf 16443416773)) (node (lf 2023655) (lf 129753110380576) (lf 2023655) (lf 2023655))) (node (node (lf 35736342749209) (lf 963877534318641198) (lf 35736342749209) (lf 35736342749209)) (node (lf 7084401006900703232156) (lf 9371846801737359360040) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 106993846205060452603936802) (lf 1071971072536854608) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3195139) (lf 8781713136357328388164) (lf 3195139) (lf 3195139)))) (node (node (node (lf 92918464454789) (lf 3162439) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304812884109) (lf 83572548173848) (lf 130304812884109) (lf 130304812884109)) (node (lf 98531217785703672605851654) (lf 16577003528) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104396091627) (lf 7231817308207136849932) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 221203) (lf 3473785) (lf 221203) (lf 221203)) (node (lf 8855301943827363070096) (lf 1144031962760986710) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 663631) (lf 792718200235491354) (lf 663631) (lf 663631)) (node (lf 1974449) (lf 7231970431693979353102) (lf 1974449) (lf 1974449))) (node (node (lf 2214830107) (lf 878297595452440606) (lf 2214830107) (lf 2214830107)) (node (lf 12685107355) (lf 9371909845535072895004) (lf 12685107355) (lf 12685107355)) (node (lf 117661972889752) (lf 1112496871911751728) (lf 117661972889752) (lf 117661972889752)) (node (lf 16980598971) (lf 8781541979780278698016) (lf 16980598971) (lf 16980598971))) (node (node (lf 106113677910169) (lf 1135014320561684532) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341855) (lf 8412616112101741101100) (lf 8523341855) (lf 8523341855)) (node (lf 16443613413) (lf 5903597689503081414664) (lf 16443613413) (lf 16443613413)) (lf 3293453))))) (node (node (node (node (node (lf 90119) (lf 3260687) (lf 90119) (lf 90119)) (node (lf 106113677861009) (lf 107214866743354) (lf 106113677861009) (lf 106113677861009)) (node (lf 12819325103) (lf 963864884700430380) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 7305550239107557474312) (lf 1892455) (lf 1892455))) (node (node (lf 7379454313395251101828) (lf 3408201) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 34637904994319) (lf 85771571429404) (lf 34637904994319) (lf 34637904994319)) (node (lf 118211393151111) (lf 882780298319126536) (lf 118211393151111) (lf 118211393151111)) (node (lf 9298240007368016167116) (lf 87970325725196) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 945853788618670227) (lf 3375485) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1482931) (lf 1135039057157390448) (lf 1482931) (lf 1482931)) (node (lf 5302181903) (lf 1112492472388780058) (lf 5302181903) (lf 5302181903)) (node (lf 1007715) (lf 7674728318260832927758) (lf 1007715) (lf 1007715))) (node (node (lf 33537051025421) (lf 954870333990141982) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548349) (lf 9372026939125384740892) (lf 1548349) (lf 1548349)) (node (lf 1007707) (lf 1062946276330856496) (lf 1007707) (lf 1007707)) (node (lf 9372081034554964132026) (lf 107763951239216) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 873787397950718084) (lf 3277089) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745435815) (lf 109964249792584) (lf 11745435815) (lf 11745435815)) (node (lf 11806208974138999439392) (lf 8855337974269622157364) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16175128777) (lf 7305631303900850290696) (lf 16175128777) (lf 16175128777))) (node (node (lf 918828892453732493) (lf 3359063) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16040452263) (lf 837764098355052588) (lf 16040452263) (lf 16040452263)) (node (lf 14027399367) (lf 806222408020246540) (lf 14027399367) (lf 14027399367)) (node (lf 110621361578709332567834670) (lf 7305703363693911605260) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10671562903) (lf 107213927612460) (lf 10671562903) (lf 10671562903)) (node (lf 516119) (lf 837753101628162072) (lf 516119) (lf 516119)) (node (lf 1513271053890756686) (lf 882793492458659872) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1859795) (lf 129752707727386) (lf 1859795) (lf 1859795))) (node (node (lf 1302559) (lf 107213658783784) (lf 1302559) (lf 1302559)) (node (lf 68723839311901) (lf 9371846796239801221150) (lf 68723839311901) (lf 68723839311901)) (node (lf 138553096568988) (lf 891820483057057843) (lf 138553096568988) (lf 138553096568988)) (node (lf 2072821) (lf 130855172161606) (lf 2072821) (lf 2072821)))) (node (node (node (lf 4764803079) (lf 3375413) (lf 4764803079) (lf 4764803079)) (node (lf 11879653513) (lf 1144031966183538774) (lf 11879653513) (lf 11879653513)) (node (lf 7121298999747529801888) (lf 9372026958916594040896) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8255283307) (lf 7231970428395444469768) (lf 8255283307) (lf 8255283307))) (node (node (lf 79724190736521) (lf 3424615) (lf 79724190736521) (lf 79724190736521)) (node (lf 62126769446953) (lf 900818891184865332) (lf 62126769446953) (lf 62126769446953)) (node (lf 745551) (lf 936847138179645452) (lf 745551) (lf 745551)) (node (lf 9372026984762365821102) (lf 84671925010446) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 88520954929289) (lf 138551552508028) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023575) (lf 9297915703657241051164) (lf 2023575) (lf 2023575)) (node (lf 8043744303020015894674) (lf 11811577904) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549813) (lf 7674737332057157451802) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014032031887) (lf 107213927219244) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021021) (lf 9371756729744811786280) (lf 139100906021021) (lf 139100906021021)) (node (lf 12913288357932333449294) (lf 936857582130823238) (lf 12913288357932333449294) (lf 12913288357932333449294)) (node (lf 17114833137) (lf 8781587024572645507120) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 1122313) (lf 3375425) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 1144040762276560998) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377215173) (lf 639585917299965960) (lf 125908377215173) (lf 125908377215173)) (node (lf 68726792478765) (lf 78074720927756) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 97317584773257) (lf 3482023) (lf 97317584773257) (lf 97317584773257)) (node (lf 132503030833321) (lf 1135012668878323776) (lf 132503030833321) (lf 132503030833321)) (node (lf 1712333) (lf 891811142040076302) (lf 1712333) (lf 1712333)) (node (lf 16175194289) (lf 107761669537806) (lf 16175194289) (lf 16175194289))) (node (node (lf 85232590957989897410068490) (lf 878307490923020316) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526441) (lf 837755300651417628) (lf 12953526441) (lf 12953526441)) (node (lf 14430134471) (lf 13959618640) (lf 14430134471) (lf 14430134471)) (node (lf 2056315) (lf 8707655924293503942688) (lf 2056315) (lf 2056315))) (node (node (lf 53330676293661) (lf 1135014320159031342) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298023808193998979228) (lf 1144006672785539112) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504007331) (lf 5682227753418909384712) (lf 15504007331) (lf 15504007331)) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 3195157) (lf 548883) (lf 548883)) (node (lf 864779649745617040) (lf 107214866939962) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 17114325167) (lf 1144008871808598060) (lf 17114325167) (lf 17114325167)) (node (lf 13208400238163494748198) (lf 84671522357256) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 106507) (lf 3162443) (lf 106507) (lf 106507)) (node (lf 61027123585039) (lf 774706006990356510) (lf 61027123585039) (lf 61027123585039)) (node (lf 8486466154191170060422) (lf 891787497708085256) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298226494919463764140) (lf 7674566187574735667212) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5704491033) (lf 3539325) (lf 5704491033) (lf 5704491033)) (node (lf 1482805) (lf 6346391613663047041048) (lf 1482805) (lf 1482805)) (node (lf 14027448519) (lf 1112497969947000858) (lf 14027448519) (lf 14027448519)) (node (lf 111830139851395718072385586) (lf 8707754993589701623822) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4093878285) (lf 1080971123556745246) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311931) (lf 9297915704756752678942) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056411) (lf 1071953475719815216) (lf 2056411) (lf 2056411)) (node (lf 14020088513050675347516) (lf 130853695766576) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630585349) (lf 3522851) (lf 4630585349) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 1080973874818842696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691323553) (lf 1035926878395613236) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175112361) (lf 96766150443016) (lf 16175112361) (lf 16175112361))) (node (node (lf 9961593105863866925062) (lf 3318163) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131403384938639) (lf 94567664451628) (lf 131403384938639) (lf 131403384938639)) (node (lf 13490512009) (lf 1112477078286237708) (lf 13490512009) (lf 13490512009)) (node (lf 110621361574202983892762670) (lf 7231970430594467725324) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14429642899) (lf 105562780467211) (lf 14429642899) (lf 14429642899)) (node (lf 1564857) (lf 6198817663272125448220) (lf 1564857) (lf 1564857)) (node (lf 1080978823360118984) (lf 891800691847618592) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2007157) (lf 7305703371390492999706) (lf 2007157) (lf 2007157))) (node (node (lf 2214846487) (lf 92367030124555) (lf 2214846487) (lf 2214846487)) (node (lf 68723570745373) (lf 9372026940224896368670) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510305367) (lf 936856480001851443) (lf 6510305367) (lf 6510305367)) (node (lf 2072765) (lf 7231970450385677025328) (lf 2072765) (lf 2072765)))) (node (node (node (lf 4764917767) (lf 3522869) (lf 4764917767) (lf 4764917767)) (node (lf 12550791341) (lf 131948912312387) (lf 12550791341) (lf 12550791341)) (node (lf 811075) (lf 1144024264971386952) (lf 811075) (lf 811075)) (node (lf 16846266603) (lf 7305793433487435923464) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520417992841) (lf 3195245) (lf 88520417992841) (lf 88520417992841)) (node (lf 11216124835161333678124) (lf 1144013271063314484) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1695949) (lf 1112519959240359948) (lf 1695949) (lf 1695949)) (node (lf 62129856946257) (lf 7305604285601620901902) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10805780617) (lf 878300893584719896) (lf 10805780617) (lf 10805780617)) (node (lf 3825639465) (lf 8855211860285916020764) (lf 3825639465) (lf 3825639465)) (node (lf 1531287650685304900) (lf 12617932860) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1135041811574325428) (lf 8781587012478017601562) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 855771900802187406) (lf 1080971124496269356) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 106115557073053) (lf 837761897721184296) (lf 106115557073053) (lf 106115557073053)) (node (lf 12913288354633530064926) (lf 1071965574978715718) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 17047716080) (lf 8781532987974186729532) (lf 17047716080) (lf 17047716080)))) (node (node (node (lf 9740061028098481635332) (lf 3522881) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15906250925) (lf 138551552344184) (lf 15906250925) (lf 15906250925)) (node (lf 7822338331541218279556) (lf 806229004821676040) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68726792429613) (lf 7305550241306580729868) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 6493974569610265067656) (lf 3473779) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 132503030800529) (lf 1035937875122503752) (lf 132503030800529) (lf 132503030800529)) (node (lf 15906480325) (lf 1062947927880466446) (lf 15906480325) (lf 15906480325)) (node (lf 1974509) (lf 130851414065166) (lf 1974509) (lf 1974509))) (node (node (lf 120409073901723) (lf 107212853477404) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 864776896805077020) (lf 1531963) (lf 1531963)) (node (lf 1108003719927611542) (lf 15972810803) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523833451) (lf 8781496943784004911136) (lf 8523833451) (lf 8523833451))) (node (node (lf 10625756967207516225564) (lf 900827139937992756) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592287) (lf 8855247897879028072492) (lf 4362592287) (lf 4362592287)) (node (lf 64328745918533) (lf 6936606350433440595976) (lf 64328745918533) (lf 64328745918533)) (lf 3260681)))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 107215269396544) (lf 1368227) (lf 1368227)) (node (lf 35738356162593) (lf 9372026947921477763116) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040911015) (lf 7305604282303086018568) (lf 16040911015) (lf 16040911015))) (node (node (lf 1206980094170578948) (lf 3342667) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11879702671) (lf 86871083057182) (lf 11879702671) (lf 11879702671)) (node (lf 40136939708425) (lf 936823494652878856) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929839) (lf 103363488743436) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10182981046451145162756) (lf 3473791) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1098981675520925874) (lf 711652312061558808) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 13893165199) (lf 1112518860668239898) (lf 13893165199) (lf 13893165199)) (node (lf 2007251) (lf 87971265249306) (lf 2007251) (lf 2007251))) (node (node (lf 103914386186381) (lf 878296496611885096) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064438813) (lf 7895981169550786134046) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980336853) (lf 882808893070671932) (lf 16980336853) (lf 16980336853)) (node (lf 1711436585663037500) (lf 129754989428796) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 9463472261) (lf 3457321) (lf 9463472261) (lf 9463472261)) (node (lf 1333096279248805926) (lf 116561319559252) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 12953559225) (lf 9371846811632964010042) (lf 12953559225) (lf 12953559225)) (node (lf 131956832239784) (lf 114358336749576) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 113810124972175) (lf 3514795) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941189365801) (lf 94567664648236) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912455598217) (lf 16577036300) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773485287) (lf 7674728317161321299980) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7895918115861830975622) (lf 116561319952468) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 711654511084814364) (lf 1564851) (lf 1564851)) (node (lf 1080978823360086160) (lf 936847139521822752) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8121131061) (lf 7231970438291049119770) (lf 8121131061) (lf 8121131061))) (node (node (lf 2080563215) (lf 1144021519011135528) (lf 2080563215) (lf 2080563215)) (node (lf 106115557187757) (lf 9297933724652820332584) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510272543) (lf 1062957271447273523) (lf 6510272543) (lf 6510272543)) (node (lf 16980484285) (lf 7305793455477668479024) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 11208302727) (lf 3473719) (lf 11208302727) (lf 11208302727)) (node (lf 102266259734690) (lf 139651063988320) (lf 102266259734690) (lf 102266259734690)) (node (lf 1859779) (lf 9372081006510169096264) (lf 1859779) (lf 1859779)) (node (lf 1958123) (lf 7674737322161552801800) (lf 1958123) (lf 1958123))) (node (node (lf 114909770817679) (lf 3162479) (lf 114909770817679) (lf 114909770817679)) (node (lf 97318524526737) (lf 1135009370343440442) (lf 97318524526737) (lf 97318524526737)) (node (lf 1695939) (lf 12013649934) (lf 1695939) (lf 1695939)) (node (lf 1657386792662171728) (lf 6493974567954688507918) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1269787) (lf 1026927927625547800) (lf 1269787) (lf 1269787)) (node (lf 4362543129) (lf 6862999529118679597084) (lf 4362543129) (lf 4362543129)) (node (lf 1745093) (lf 13154312260) (lf 1745093) (lf 1745093)) (node (lf 974951) (lf 107762877497376) (lf 974951) (lf 974951))) (node (node (lf 18144022470681) (lf 878304193596047406) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100905971885) (lf 864783495485456424) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040483) (lf 1062963873282097232) (lf 6913040483) (lf 6913040483)) (node (lf 17047617728) (lf 8781541999571487998020) (lf 17047617728) (lf 17047617728)))) (node (node (node (lf 9740205152083657170948) (lf 3227973) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 103915728511117) (lf 774702708455473176) (lf 103915728511117) (lf 103915728511117)) (node (lf 56630687899719) (lf 9127223304) (lf 56630687899719) (lf 56630687899719)) (node (lf 13429788191944845590572) (lf 84671790792716) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7674638256168252850312) (lf 3408249) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8855234388183685070992) (lf 1144024266179592264) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15906480269) (lf 806232304564568090) (lf 15906480269) (lf 15906480269)) (node (lf 16175177905) (lf 7674638246268285353998) (lf 16175177905) (lf 16175177905))) (node (node (lf 981886983818403986) (lf 107212853674012) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11585104750433446281242) (lf 900805695434719260) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14363033800) (lf 882802288551682096) (lf 14363033800) (lf 14363033800)) (node (lf 17114833147) (lf 8781532972581023940640) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357631633) (lf 1035935128759353396) (lf 88521357631633) (lf 88521357631633)) (node (lf 8523341883) (lf 864785692898099244) (lf 8523341883) (lf 8523341883)) (node (lf 15906676963) (lf 8707493781512778776584) (lf 15906676963) (lf 15906676963)) (lf 3195149)))) (node (node (node (node (lf 1597575) (lf 3277083) (lf 1597575) (lf 1597575)) (node (lf 3154452519) (lf 107215269593152) (lf 3154452519) (lf 3154452519)) (node (lf 11806208975238779568176) (lf 837768493180338228) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9076870067985174806694) (lf 87970057289736) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95117487743109) (lf 3260753) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015240155279) (lf 783718703803252776) (lf 105015240155279) (lf 105015240155279)) (node (lf 1477224663142154248) (lf 1062947927477813256) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 69826438324327) (lf 129751768203276) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2080579607) (lf 107212853870620) (lf 2080579607) (lf 2080579607)) (node (lf 516153) (lf 8855211858086892765208) (lf 516153) (lf 516153)) (node (lf 62128917192777) (lf 10738393120) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023603) (lf 103364428267546) (lf 2023603) (lf 2023603))) (node (node (lf 10805813389) (lf 864783491928686632) (lf 10805813389) (lf 10805813389)) (node (lf 35738221977629) (lf 9371720695450234617886) (lf 35738221977629) (lf 35738221977629)) (node (lf 16980287645) (lf 1062952874139287612) (lf 16980287645) (lf 16980287645)) (node (lf 16980599021) (lf 129755526299716) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1105927) (lf 3178801) (lf 1105927) (lf 1105927)) (node (lf 1333096279248805896) (lf 1135023667417153620) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 106115288670369) (lf 9371846814931498893376) (lf 106115288670369) (lf 106115288670369)) (node (lf 131956697792680) (lf 7305703361494888349704) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 927828394321764486) (lf 3457381) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 62126769446959) (lf 95667176079406) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712329) (lf 882803942651101196) (lf 1712329) (lf 1712329)) (node (lf 140203773255855) (lf 8707754992490189996044) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3825475609) (lf 126456924602470) (lf 3825475609) (lf 3825475609)) (node (lf 1564823) (lf 7084306414808068325404) (lf 1564823) (lf 1564823)) (node (lf 6107619411) (lf 1062937480976498720) (lf 6107619411) (lf 6107619411)) (node (lf 7852564565) (lf 7305793443383040573466) (lf 7852564565) (lf 7852564565))) (node (node (lf 105014166282395) (lf 878307491996762156) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399665309) (lf 810740298346299432) (lf 103916399665309) (lf 103916399665309)) (node (lf 8523571287) (lf 1071964475467087940) (lf 8523571287) (lf 8523571287)) (node (lf 17114816751) (lf 7674737344151785357360) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 13355835527) (lf 13355835527)) (node (lf 128655344124066) (lf 1135032463510175844) (lf 128655344124066) (lf 128655344124066)) (node (lf 11953868501719538221060) (lf 1135039055815114848) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 62129722712165) (lf 8781587002582412951560) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 114908697043081) (lf 3342703) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751783057) (lf 1026926277821235264) (lf 106114751783057) (lf 106114751783057)) (node (lf 1925315) (lf 846775145766289422) (lf 1925315) (lf 1925315)) (node (lf 16175194349) (lf 8707583856803861233678) (lf 16175194349) (lf 16175194349))) (node (node (lf 85231410240267290920763402) (lf 878294296783290396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120639513) (lf 810733702887145500) (lf 8120639513) (lf 8120639513)) (node (lf 1761367) (lf 13288529990) (lf 1761367) (lf 1761367)) (node (lf 2023639) (lf 130852622024736) (lf 2023639) (lf 2023639))) (node (node (lf 53328528793625) (lf 107214061436974) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401697964) (lf 1134999473396383784) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504023779) (lf 1112519963803762768) (lf 15504023779) (lf 15504023779)) (node (lf 3252619) (lf 8707800060372300988486) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92919001391241) (lf 3211591) (lf 92919001391241) (lf 92919001391241)) (node (lf 1062952877965025420) (lf 1080947483117223960) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 98531217821732469624815622) (lf 806241099449761800) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307900350637) (lf 7305604284502109274124) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1812127763) (lf 3506553) (lf 1812127763) (lf 1812127763)) (node (lf 434227) (lf 131951059927136) (lf 434227) (lf 434227)) (node (lf 7449747535) (lf 806241100657721370) (lf 7449747535) (lf 7449747535)) (node (lf 16174948529) (lf 7305757407988951777294) (lf 16174948529) (lf 16174948529))) (node (node (lf 18143888236557) (lf 878300893987373086) (lf 18143888236557) (lf 18143888236557)) (node (lf 16845873339) (lf 1080949679992864796) (lf 16845873339) (lf 16845873339)) (node (lf 14362935448) (lf 891811144321777712) (lf 14362935448) (lf 14362935448)) (node (lf 17114816747) (lf 8707800039481580060704) (lf 17114816747) (lf 17114816747))) (node (node (lf 106113677910161) (lf 1144021519816441908) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575611) (lf 8855337969871575646252) (lf 12953575611) (lf 12953575611)) (node (lf 15906676933) (lf 78074452492296) (lf 15906676933) (lf 15906676933)) (lf 3326221))))) (node (node (node (node (node (lf 155655) (lf 3293455) (lf 155655) (lf 155655)) (node (lf 725166411895472272) (lf 1026927929907249210) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 12819325087) (lf 8855401020266358947884) (lf 12819325087) (lf 12819325087)) (node (lf 61029808365639) (lf 7674485120582419595272) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7379454317793297612932) (lf 3457353) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61027123601455) (lf 1080949682140479516) (lf 61027123601455) (lf 61027123601455)) (node (lf 8486466157489772093634) (lf 882803942382665736) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9298240007368016167084) (lf 6493974566855176880140) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5704458259) (lf 3391869) (lf 5704458259) (lf 5704458259)) (node (lf 1532083) (lf 5829873772398985314328) (lf 1532083) (lf 1532083)) (node (lf 909391) (lf 882803943590625306) (lf 909391) (lf 909391)) (node (lf 1007699) (lf 8707745986390446866446) (lf 1007699) (lf 1007699))) (node (node (lf 2214830093) (lf 963877533244899358) (lf 2214830093) (lf 2214830093)) (node (lf 35738222026805) (lf 1134992876326813724) (lf 35738222026805) (lf 35738222026805)) (node (lf 745499) (lf 1062947930162167856) (lf 745499) (lf 745499)) (node (lf 2072701) (lf 108863462883376) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3326241) (lf 1089541) (lf 1089541)) (node (lf 15503532199) (lf 1026930679290298440) (lf 15503532199) (lf 15503532199)) (node (lf 106115691421873) (lf 9371846808334429126708) (lf 106115691421873) (lf 106115691421873)) (node (lf 16175128745) (lf 7674566185375712411656) (lf 16175128745) (lf 16175128745))) (node (node (lf 918828892453707908) (lf 3424599) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819226767) (lf 864785696119324716) (lf 12819226767) (lf 12819226767)) (node (lf 14027399367) (lf 806229005090111500) (lf 14027399367) (lf 14027399367)) (node (lf 110620845065368920025317422) (lf 7674638245168773726220) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268893319) (lf 107214061830190) (lf 10268893319) (lf 10268893319)) (node (lf 319511) (lf 8855301930079440338968) (lf 319511) (lf 319511)) (node (lf 1513271053890756680) (lf 882803943993278496) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1859763) (lf 130852219371546) (lf 1859763) (lf 1859763))) (node (node (lf 18144022454287) (lf 1026927928699289640) (lf 18144022454287) (lf 18144022454287)) (node (lf 33538661785629) (lf 8855401012569777553438) (lf 33538661785629) (lf 33538661785629)) (node (lf 138553096503452) (lf 891820490371940420) (lf 138553096503452) (lf 138553096503452)) (node (lf 16980549821) (lf 129756331606096) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1543626759) (lf 3391797) (lf 1543626759) (lf 1543626759)) (node (lf 12416524425) (lf 125357412614240) (lf 12416524425) (lf 12416524425)) (node (lf 1597507) (lf 9371900862525073948744) (lf 1597507) (lf 1597507)) (node (lf 8255299691) (lf 7305757404690416893960) (lf 8255299691) (lf 8255299691))) (node (node (lf 88520417992845) (lf 3457383) (lf 88520417992845) (lf 88520417992845)) (node (lf 11215908654132681343016) (lf 98965710962740) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 647179) (lf 1062947927746248716) (lf 647179) (lf 647179)) (node (lf 9372026984762097385646) (lf 6493947546356924235790) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10805780631) (lf 139651064135806) (lf 10805780631) (lf 10805780631)) (node (lf 9076653869361316282518) (lf 6641602571436743295004) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1744981) (lf 12013928496) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 8707755000186771390490) (lf 16443547861) (lf 16443547861))) (node (node (lf 7010483411371519295630) (lf 1026927928967725100) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557138605) (lf 7084387486198430908456) (lf 106115557138605) (lf 106115557138605)) (node (lf 12913153246644708950046) (lf 1112503470458011718) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 17114833089) (lf 8781713125362212110384) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 40134925950983) (lf 3408193) (lf 40134925950983) (lf 40134925950983)) (node (lf 59927477723149) (lf 131954482544752) (lf 59927477723149) (lf 59927477723149)) (node (lf 125907571875973) (lf 806222407751811080) (lf 125907571875973) (lf 125907571875973)) (node (lf 68727060930661) (lf 6493893502061884063756) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 114909770817673) (lf 3506545) (lf 114909770817673) (lf 114909770817673)) (node (lf 106114751766673) (lf 1144019868133081152) (lf 106114751766673) (lf 106114751766673)) (node (lf 15906513101) (lf 1112497969141694478) (lf 15906513101) (lf 15906513101)) (node (lf 16175194321) (lf 108861181181966) (lf 16175194321) (lf 16175194321))) (node (node (lf 102815008792731) (lf 900827138327379996) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526425) (lf 9297996768450533867548) (lf 12953526425) (lf 12953526425)) (node (lf 14430134423) (lf 16577593424) (lf 14430134423) (lf 14430134423)) (node (lf 8523849851) (lf 8781442900588476366880) (lf 8523849851) (lf 8523849851))) (node (node (lf 53330676293657) (lf 1144021519413788718) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 9372080988917983051816) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 5903588682303826657288) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227925) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 864779649611399312) (lf 1135014320964337722) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 17114325151) (lf 1035922480349102124) (lf 17114325151) (lf 17114325151)) (node (lf 16040911075) (lf 6493947543058389352456) (lf 16040911075) (lf 16040911075))) (node (node (lf 122891) (lf 3195211) (lf 122891) (lf 122891)) (node (lf 11142112670088899641358) (lf 864777999537930270) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8486466157489704943750) (lf 891811141637423112) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9298240007367613317292) (lf 8707583855704349605900) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5704687641) (lf 3359103) (lf 5704687641) (lf 5704687641)) (node (lf 4094107701) (lf 6641539518842936737816) (lf 4094107701) (lf 4094107701)) (node (lf 16040730831) (lf 936847139119169562) (lf 16040730831) (lf 16040730831)) (node (lf 2023669) (lf 8781541969884674048014) (lf 2023669) (lf 2023669))) (node (node (lf 88521223397517) (lf 107212987891742) (lf 88521223397517) (lf 88521223397517)) (node (lf 33539064504365) (lf 6641602572536254922782) (lf 33539064504365) (lf 33539064504365)) (node (lf 1794203) (lf 1071955129416925232) (lf 1794203) (lf 1794203)) (node (lf 1711436586065756220) (lf 107764756545596) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 106501) (lf 3375401) (lf 106501) (lf 106501)) (node (lf 1384489) (lf 109964249989192) (lf 1384489) (lf 1384489)) (node (lf 12953575601) (lf 1080962874669400116) (lf 12953575601) (lf 12953575601)) (node (lf 15369576617) (lf 103363220307976) (lf 15369576617) (lf 15369576617))) (node (node (lf 9961593105864873598986) (lf 3342687) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 131404458745999) (lf 1026915282704957484) (lf 131404458745999) (lf 131404458745999)) (node (lf 13490512009) (lf 9395658764) (lf 13490512009) (lf 13490512009)) (node (lf 140203907735783) (lf 7305757406889440149516) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671546503) (lf 107215269789760) (lf 10671546503) (lf 10671546503)) (node (lf 1515687) (lf 7895918118056491204636) (lf 1515687) (lf 1515687)) (node (lf 941365585509941392) (lf 891811143248035872) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389599349) (lf 7674638252865355120666) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214846479) (lf 92367030345768) (lf 2214846479) (lf 2214846479)) (node (lf 95509714830349899919622172) (lf 6641602578033813061672) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8523620443) (lf 936856486645727300) (lf 8523620443) (lf 8523620443)) (node (lf 16980549869) (lf 7305757426680649449520) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 4765048839) (lf 4765048839)) (node (lf 15772016813) (lf 131954482479200) (lf 15772016813) (lf 15772016813)) (node (lf 1614019) (lf 9371972920119112007752) (lf 1614019) (lf 1614019)) (node (lf 1941739) (lf 7674728314962298044424) (lf 1941739) (lf 1941739))) (node (node (lf 97316511015049) (lf 3244397) (lf 97316511015049) (lf 97316511015049)) (node (lf 11216124835161333678120) (lf 864793392700719162) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1679555) (lf 806229005224329230) (lf 1679555) (lf 1679555)) (node (lf 62129856946225) (lf 7674539167076483022862) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12416458905) (lf 878307490654584856) (lf 12416458905) (lf 12416458905)) (node (lf 3825639449) (lf 774704905868115996) (lf 3825639449) (lf 3825639449)) (node (lf 1745107) (lf 16577429564) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 8781713113267584204826) (lf 2023543) (lf 2023543))) (node (node (lf 855771900802154638) (lf 107213927415852) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 139101174472877) (lf 9297996775047603634216) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510223393) (lf 1071965570952183878) (lf 6510223393) (lf 6510223393)) (node (lf 139654890127552) (lf 8781541995173441486908) (lf 139654890127552) (lf 139654890127552)))) (node (node (node (lf 9740205143286557491204) (lf 3547567) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12684992653) (lf 139651063988344) (lf 12684992653) (lf 12684992653)) (node (lf 8412634141899923931268) (lf 1112473779482869768) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13429788193594314408036) (lf 7674485122781442850828) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7674566190327676371080) (lf 3539315) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 132504104607889) (lf 1080973871396290632) (lf 132504104607889) (lf 132504104607889)) (node (lf 13758931085) (lf 1112518859862933518) (lf 13758931085) (lf 13758931085)) (node (lf 16175177937) (lf 6936768483318561112078) (lf 16175177937) (lf 16175177937))) (node (node (lf 837756402579759250) (lf 1026927927893983260) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11584834534455804051482) (lf 8412580074508629049372) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14430150857) (lf 15973376110) (lf 14430150857) (lf 14430150857)) (node (lf 8523833435) (lf 7305793446681575456800) (lf 8523833435) (lf 8523833435))) (node (node (lf 10625756967207516225560) (lf 954870335466537012) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523358271) (lf 810742498980167724) (lf 8523358271) (lf 8523358271)) (node (lf 1603345246266892386) (lf 7231754255613330292744) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3293449)))) (node (node (node (node (lf 1597573) (lf 3162395) (lf 1597573) (lf 1597573)) (node (lf 1859747) (lf 1026927930309902400) (lf 1859747) (lf 1859747)) (node (lf 35738222010417) (lf 7379562416274619760686) (lf 35738222010417) (lf 35738222010417)) (node (lf 15503777959) (lf 7674539163777948139528) (lf 15503777959) (lf 15503777959))) (node (node (lf 1206988890263601156) (lf 3178833) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16040468655) (lf 1080950781652107294) (lf 16040468655) (lf 16040468655)) (node (lf 44535120453641) (lf 936847137911209992) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574823) (lf 107761535320076) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10182981059645553180690) (lf 109964249595915) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1098981675520925874) (lf 6641602569237720039448) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16040714383) (lf 1071955127940530202) (lf 16040714383) (lf 16040714383)) (node (lf 2007219) (lf 7231844337501482516506) (lf 2007219) (lf 2007219))) (node (node (lf 10537361549) (lf 878300894658461736) (lf 10537361549) (lf 10537361549)) (node (lf 68723570860077) (lf 774706003769131038) (lf 68723570860077) (lf 68723570860077)) (node (lf 14698586269) (lf 882808889044140092) (lf 14698586269) (lf 14698586269)) (node (lf 16980599021) (lf 130854501072956) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 13221568645) (lf 3522857) (lf 13221568645) (lf 13221568645)) (node (lf 1333091880732508168) (lf 1035944475614822484) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 106115557105825) (lf 1080966172667281466) (lf 106115557105825) (lf 106115557105825)) (node (lf 1080990369708572840) (lf 129751499767816) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 113811198713999) (lf 3228003) (lf 113811198713999) (lf 113811198713999)) (node (lf 62125695688749) (lf 1135001673762045996) (lf 62125695688749) (lf 62125695688749)) (node (lf 1646789) (lf 806241099718197260) (lf 1646789) (lf 1646789)) (node (lf 140203773485231) (lf 8707745985290935238668) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1253401) (lf 117660831580246) (lf 1253401) (lf 1253401)) (node (lf 1466535) (lf 9371657643955939688476) (lf 1466535) (lf 1466535)) (node (lf 1080978823225868432) (lf 1112503467907874848) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389566565) (lf 7305757414586021543962) (lf 8389566565) (lf 8389566565))) (node (node (lf 4228112399) (lf 878297596391964716) (lf 4228112399) (lf 4228112399)) (node (lf 106115557187741) (lf 7084333443002902364200) (lf 106115557187741) (lf 106115557187741)) (node (lf 8523620431) (lf 1062957276212330564) (lf 8523620431) (lf 8523620431)) (node (lf 2089087) (lf 7674728336952530599984) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355786375) (lf 3522871) (lf 13355786375) (lf 13355786375)) (node (lf 128654538801314) (lf 1035953271707844708) (lf 128654538801314) (lf 128654538801314)) (node (lf 1613893) (lf 1080981565830070358) (lf 1613893) (lf 1613893)) (node (lf 1925347) (lf 8707754990291166740488) (lf 1925347) (lf 1925347))) (node (node (lf 114910844559503) (lf 3211631) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751783081) (lf 900825488254632000) (lf 106114751783081) (lf 106114751783081)) (node (lf 1794255) (lf 16577052686) (lf 1794255) (lf 1794255)) (node (lf 1657386792662171696) (lf 7231844330904412749838) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 17044376608787) (lf 1080971123154092056) (lf 17044376608787) (lf 17044376608787)) (node (lf 8120705081) (lf 7379508363183486566428) (lf 8120705081) (lf 8120705081)) (node (lf 2007253) (lf 16577495108) (lf 2007253) (lf 2007253)) (node (lf 974935) (lf 108862389141536) (lf 974935) (lf 974935))) (node (node (lf 35736342749213) (lf 900827139535339566) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100905971869) (lf 9298023796645367906344) (lf 139100905971869) (lf 139100905971869)) (node (lf 6778806307) (lf 1062963869255565392) (lf 6778806307) (lf 6778806307)) (node (lf 16913400000) (lf 8707800059272789360708) (lf 16913400000) (lf 16913400000)))) (node (node (node (lf 84122371432583) (lf 3293509) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304812916909) (lf 783709907710230552) (lf 130304812916909) (lf 130304812916909)) (node (lf 98531217821735768226848834) (lf 12013600776) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788193594314358828) (lf 6493947545257412608012) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 7674638256168252833928) (lf 3424633) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8855301943827497320592) (lf 1080980468466057300) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1695823) (lf 12013748250) (lf 1695823) (lf 1695823)) (node (lf 132507057660081) (lf 8707655914397899292686) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 981886983952621714) (lf 1135014318951071772) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11585104751532957909018) (lf 9371846795140289593372) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 117661972889752) (lf 882803945067020336) (lf 117661972889752) (lf 117661972889752)) (node (lf 16980599019) (lf 7674737335355692335136) (lf 16980599019) (lf 16980599019))) (node (node (lf 106113677910173) (lf 1080971125033140276) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228243487) (lf 8855301941074556616748) (lf 4228243487) (lf 4228243487)) (node (lf 15369789637) (lf 8781280757807751200776) (lf 15369789637) (lf 15369789637)) (lf 3244301)))) (node (node (node (node (lf 1335443) (lf 3326235) (lf 1335443) (lf 1335443)) (node (lf 6912548903) (lf 1135014321366990912) (lf 6912548903) (lf 6912548903)) (node (lf 11806208975238779568160) (lf 837768494790950964) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16175128805) (lf 6493974564656153624584) (lf 16175128805) (lf 16175128805))) (node (node (lf 95118293082253) (lf 3293521) (lf 95118293082253) (lf 95118293082253)) (node (lf 131404458762415) (lf 864783497096069160) (lf 131404458762415) (lf 131404458762415)) (node (lf 1477224663142137864) (lf 1112518859460280328) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 69826438324271) (lf 130851279847436) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5838675991) (lf 107212988088350) (lf 5838675991) (lf 5838675991)) (node (lf 466983) (lf 774702706844860440) (lf 466983) (lf 466983)) (node (lf 12396716473473078771784) (lf 16577200160) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2056419) (lf 107762474844186) (lf 2056419) (lf 2056419))) (node (node (lf 12684894365) (lf 878307491728326696) (lf 12684894365) (lf 12684894365)) (node (lf 68723839311925) (lf 810734802398773278) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980222109) (lf 1112518862949941308) (lf 16980222109) (lf 16980222109)) (node (lf 139105067180221) (lf 130855037943876) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1006706695) (lf 3211569) (lf 1006706695) (lf 1006706695)) (node (lf 11879653543) (lf 117660831187030) (lf 11879653543) (lf 11879653543)) (node (lf 12953526449) (lf 8855401031261475225664) (lf 12953526449) (lf 12953526449)) (node (lf 1925227) (lf 7674638242969750470664) (lf 1925227) (lf 1925227))) (node (node (lf 927837190414786694) (lf 3539301) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 35737416605737) (lf 1080959577745129518) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027399305) (lf 1112496869495832588) (lf 14027399305) (lf 14027399305)) (node (lf 9372026984762366017742) (lf 8781541968785162420236) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3825410057) (lf 131951059927107) (lf 3825410057) (lf 3825410057)) (node (lf 2023615) (lf 7379454319987958022172) (lf 2023615) (lf 2023615)) (node (lf 14430150867) (lf 1112518861070893088) (lf 14430150867) (lf 14430150867)) (node (lf 7852564533) (lf 7674728324857902694426) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521357582479) (lf 900827139401121836) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021045) (lf 8855247895680004816936) (lf 139100906021045) (lf 139100906021045)) (node (lf 6107619359) (lf 1112519962998456388) (lf 6107619359) (lf 6107619359)) (node (lf 17114816703) (lf 8707755012281399296048) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 13355901063) (lf 3195197) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 1080990367493259366) (lf 1417261) (lf 1417261)) (node (lf 11953940559313576148996) (lf 1144046255204073568) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68727060930667) (lf 8781713103371979554824) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 97317584773261) (lf 3408241) (lf 97317584773261) (lf 97317584773261)) (node (lf 132503030849681) (lf 1035933477075992640) (lf 132503030849681) (lf 132503030849681)) (node (lf 1925339) (lf 882803942785318926) (lf 1925339) (lf 1925339)) (node (lf 132507192107185) (lf 8781370833098833657870) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85232590831888008332066826) (lf 878297595318222876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 9297969746852769595420) (lf 12953526453) (lf 12953526453)) (node (lf 5839151175) (lf 16577511494) (lf 5839151175) (lf 5839151175)) (node (lf 206716307161204) (lf 7231916398394055458848) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 53330676293663) (lf 1035935128356700206) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401697948) (lf 1080956277599633448) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15772459235) (lf 1071986465699643500) (lf 15772459235) (lf 15772459235)) (node (lf 3326211) (lf 8781587036667273412678) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110512261177481) (lf 3227975) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433647) (lf 774704907478728732) (lf 1433647) (lf 1433647)) (node (lf 98531217821735768159698950) (lf 846751500763291656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091621) (lf 7674539165976971395084) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5570256915) (lf 3539321) (lf 5570256915) (lf 5570256915)) (node (lf 483379) (lf 9664659552) (lf 483379) (lf 483379)) (node (lf 5436465167) (lf 792718204798894106) (lf 5436465167) (lf 5436465167)) (node (lf 16174948529) (lf 8707709957593427836942) (lf 16174948529) (lf 16174948529))) (node (node (lf 33537319477275) (lf 878304192522305566) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819325083) (lf 1144000075715575836) (lf 12819325083) (lf 12819325083)) (node (lf 14228717720) (lf 1112497971423395888) (lf 14228717720) (lf 14228717720)) (node (lf 17114816731) (lf 8781587015776552484896) (lf 17114816731) (lf 17114816731))) (node (node (lf 88521223381137) (lf 878307492936286266) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953575599) (lf 900814491527741484) (lf 12953575599) (lf 12953575599)) (node (lf 16443547845) (lf 6493893499862860808200) (lf 16443547845) (lf 16443547845)) (lf 3162383))))))
set_option maxRecDepth 524288 in
private def p40083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40fa8c0c193208145fe44c87f5012945f624b8522a2f709fc12b5179829a022e12280898112004404551778caa0a5c12b5175808a432a8b9c4910afd45c602d82ad017d45be0e18346a2db162c3954ffb9ff6447a883c501220d45ae2618082a2d3091c1a34857865221bc42b4819920620628b3c3650889440e32b9102a2cb0d1c02d82a30185458e31e863b0bba18728b0c2030fad420622784eb097600dc840515f889e138c236515d8fd21fd648187f4a2b7114c27051598a8e15fa8abc13b00dd45561838ffaa2a7006405e51518dce44e2869c02921a5453e1538346a29b1f0415786c4a28b10048a281cea2970d9c899815287070c1c2038382a2930aac7fc5147860e0e0a8a2c3310889450e41281e8902f205c08a89011015450620c82cca27f1964395513d84a61382884c5012211231647c88c4a277195412c484390c6210a886c53f0e5523ae475870c919b0aac32a910c901b2334481889880eb240c406407380ea00040395139897a0c9289bc6f9226b138c89a5133867a1112884d133221144d6258852ca267139427b906f8df241ba898c6e30a59203e478880e916323dc45848a791f2229a897c4550cae1382896c659225144ae10b8024a253195c39551278df214b2892c1e92247205c4808820a243014406280bea23f0aac877511d80a200d40628084a237065c88cc58f0b4d445e450882790c6209a88ad11109c1444e37087cca223194c328872aa21f10640f6510d84ba006c06144b9889e00dc25c846ea217006c12e510989f63e82883c4fb0a0e3f7a882c4e50a5d440e10b825ca203130419250ff88aa1caa87dc18f21f6028242fc90310bd43f61b38444a1f713440b850f9802605d287bc4e50a6543d637390f389ca41ba3fec8630ff9421e2aa85a2898f131c262908691b31b843de86c4904b236441250f18caa09f412c50ef8caa1b12876c6e10fa943ae06390dd002202f2874c65509c1439e06080c321cb014407b50e380a2031405e50e180a2033405e50df8caa097286ec4f3018e436e0ce80a0a1b3098c33950d78052025a86ac841113d434e04a87f30fea240448188170fd2057c0038070a1a3067c10750cf81a6433615080bea19700a403850c986f605ca863c1ff0afd431621d87d0903b05f485380fb20fd1e9e46c881c8f371e6c3d3872aa18742e404b50c18dc21f5a85fc43108820d1a85ec4cf21770c2c1848024a173400433950b78c26128c24550b5845e0b42859c7870ce542c681b87d6a15f1f5c35987d0a15b0aac05f4841915a210283dc03120f542ae00990a989ea029a815c4f12055429e046802f030e0252852c1bf03820d1a7f2c21f1fc9428e017809b200219c2468c8ad11a1428627780a6862f0c141b18316a13f1b9c299509d80de1ffe3ff89010fcd426e198832d03a1225644a84caa13321cc44c50978062425604b90938a4242463fe886311411fae47887eaa11f2004846c90311990dce17f815906e5422e17f8372921f244448750898b0e06cc0af508781f6057a842d079012d420e4008873920621ca840c55508d941fe0af907da00a1fca83dc09508ba41e63fe886310f141de1a081c6a0eb21fc4788802a0e71d547f2486d90da21bc486484991f2212242cc91110b141c62fa872aa0df12f4296506d829a020a835c14d041141a62a7872a839b1d441a881cca01f1034361484d846a0ca4807882e8fc71f8c42648a39212228a427c3290ec2213c48888f2a0cf418411d483591ca20d2832c86911ef23e447b50638fc223f218dc3050635418641a88e511f5417e182835f062d41761ad875105fa1cd40e6c7610622211c47a41c983920cf40e6482383d61fd44818822a0af1f8c43648e9a0ae050a408c8f91021231e47288c68fcb1f94474870c908f2424423505b8fca213c194505990d220ce47c8832918324444605057902223e443448e391ca238a82ac7490631414e2619051829a021a40ac493191d1f863f08814a09f38d4826c4931c61412e18387590f021caa821c7550baa410a18ac30506290c661828318a0931dac1b8c2ff06e1411e2618084a08b2304488882e914b2444452504388ea1832820c58f02e10c4e1828312967b2cf45dd8391178d40fe0ce903d8072028281dc3691ffa40e63e087d4a06f10fc2178346919f233c43ac8f110e93fde01c8ff6891711442455035807213bc0515033859640c63fa8903107d40be05e80bf010a020c098840b06d23ff2816c2970d851f7604b87f70fba21d422f502b8c9e1382814c64909c1409e37b8532a04b0a2480e502384e61a2a810c5110a61407e28786e30a61025e0468096a037038c80d501d811e02b280dc26b1ffd406614a80bea02f006c00a9015848a021243dc90110f5404e3678670a0230ca4422900f9222213a806c04b0159402e2878530a0131fcc803c9010ffd05160a28346a00b240440b50039032240c400500191a222b43fd4fff89d2028a29bc511017d14d626984d90a5d0c9629a84cd0a6d0c861908325083d1ce639c878e916722d44594ffd8eb6089c1a34ffb88121e041c14ff98a2e030a7fbc4ef08dd3fd61f681df08453fce3ac86bb1fe308ac30e4fef8ada04a42bf4fed86960bf41cd83109fd7090c11f83469fd3017c2474fe786960e1c20e4fe58baa182a3afc7510ebd303e3a88755181d) (ReplayFast.packedGroup 6 0x14240d980ae97071dec1c14b4f97061a045a75299819a0144856c5172159433e28b90cea52f025c94ad07908bd4a4e40087f5012d4a46326864b0e554a3e3a4831a917b03ec0c088bca51b1bd4945c7a90d154a2623d827f0c0a1b0a943c7fd11294a168b6872b0c9a1382941c2ab04b94a062c9838102e949fe7f5863aa4fb09b434451eb8c92144c36d91eaa3af14248eb527b8c9246c293cc47b20ea403293bc58d0b1e451a93ad0d722ba432a939c64f04da095a21ec05d0a2a034c83d80bf0532429421e9271829e083a937c1bb018549b62c8872aa4d7034c8ef82a122e207040df90a51fd610f417c52698baa087c305873d24cf230c44985eea2b713c434287af8f5e1e748b6915b0e55499627885fb0bea45b42d385a30f3a41a2931c181241d498643987eb2342117292fc273014549762899088a4b709b412286f105e9496627685fd2385495e804900ca45f193c136922ea4ab1fd404d525389e249463d48684a49f1fcc04d51d5a3aa1f5a926c0bf03ea030a925c4090f021f0a924c4f10d1141c62fd9070a48f133426c86888653231c19452458dda1a22904c50b2411490e07d92419002206445e44cb8f4e132a91ac649246946e68dc845ca47f161c91ec895103e057a91dc5510ab21caa0a2c14b028948e643c87fd012948de3f98094a46b1b743445233880a451a918c7f5012948be27686f10bfa1a22916c783070548ae1a39229825604bc0125227a00e02aa912c49508f5488e2f5914ca4431c94301521f84d645da90ec6e10d85486e3098486a43311bc23685510e8e17dc3955217a28e440a90ac27f2039484e02b8024a42346e422f520f81f6057a906c4cd0141482e24a845ca07b13bc81e5209807e4092903c29705f148160a684c30afd480e2ae8574a40322b446151ff89ae0a5406051fd8a2a017413f80c2a3f7005412b51f9836a215a477c1b311dd47de22190c0a3eb236c35351f38c0a1edc351517ba2f640328f8c029012947563cc91d4a3df19548f6c51323d7184c36151e9807e02aa8f3c26521ad479615080c0a3c709948c251e18a2612228efc0d30542145c06051dd91c60ca28edc14d040d476601f91d7836602aa8eac7c30fa9474e01f901ca3a3136412b51cf8a2a017485651cd84fa095a8e5c86d0f1d472628a805d0185471e3fa9184a38b05342be518f8c2a08b28c2c02f012d45f604b8001203945361098328a23f0a2480650b7836622f400380aaa147190414486a8a13f12ac24550898c26122a83dc51500ba02f281dc03f0fe6401c80e502f89d6470a7f7c1a51fcf161c4774fe58a2e2332488c21311192426014918e920f04a481d490380a240ba480c08d20f52076048881c91f3023485147dd80621f72478c75d1fdd23be017907e91db13e48c248eb89f245f20e6c73503992396287909e91b3145c8a648d58ca6236245ec091211122ee3aa8fe48c1b1d54306460b8eaa182a22ec44908b91186224846088c71124231445b8892116a22fc44908bd0dde17f837686df0bfc1b747638ea21d8a3b0c7510ec1158e3ab85628f771d4c3dd447f889611fa1bac2ff06e90596048816482bb02440ae41638122058a0b0c09102c111de225847688fb112c23e447b889611ea0afc09102bd02be04780ae86230bf418840ab811e02aa23cc44b08f122d61f48fe6812b023404a4099811a026204dc08d013521be28b911e90c7144c85b482990de20a242ec86f10b920de4378836905b23e441647df90c61f7a40fc863103d2026431880890ab240c42a400f9206003a444c8b51111084e4728212916f239445e488791ca221a456c90911d51f6e48487da915324244834893921222ea41cc9111071218645688608bb723c42ed487f91e221fa428c90110a11f6648087d89123240446a488f920222a2386c8ef0e192236476870c8bb722dc2ed44cb9122132a42ac88f0995214e44984ca90a32234265432990aa0ca2416c853065120ae4288328842720ac1094829905a084a3edc8290425003e3ed800e8fbf1f7c00747d98fb2003a806c505011e40328e1c03708dd123e228848e890f11442434fe988a23fa23e1c7590f851516229854488db113c2364105861604127f8c75b1fe118763ad861c9fdb1cfc7f6448d88a21232244c4510911179e22a85e688d7113c2354471889e11c2237c44f08dd15b63ae856ca2e3145c8b84ff7889e3fda8e0c5470b4546fe06991bd80ba145480c507f811a060407d907f013546ee00f825102e946e643987e8a36f184439551b58df61f528d9c58f210d46c628984e0a2db16348b651af848a0202843c4eb210d46b62f08024a357133426b85a2a3530a641a348db915a236a8d3c1370af146962fb85ff0e55468e28b82a10d85433628b90cca3430434037519381be13cc8c9517981ca047e2619178815b012c047844b0fd2200443e806f00e202ac0568479023e0fdc10e918ea33f1dec12d519d811e1fa4400806f015604dc0d28206a33710b48ccc29f05f1465e2aa8576a32b037c279819d232709ac0525185811a46128c4c0d92311436e27990daa3231904354518fa19601bc1ac884ca31b1e1c2f48676a07f13ac06f903ea3171e1c2c085a0a08b411411a518989e606748c3c035014145fe249803122fe148a8c2c02923091fc643187f0a30b45fc8be518389d6)) (q (ReplayFast.packedGroup 6 0x57c23c941b8b6a1482a0ccf930306502477454178f9a1d642c7858d08764eac221858b09be136ca0b856d067204cc096916d042e096ca0a8024a82f1694221844109be135c36182a5277215bc124863aa82b027413e54138eb6082421d858f0b1a4eac9ff9405280d504607d9408a81f03eca06c1832811502e803900ca813490494d5407a1be440c184916ca80b1aec35887cca7ff082426f84d70b2a1e943e387cb0d7e4ffc2bc540383062ccaa00d00d117a342a114cced201a372209ac4db003e006c00a813504514ffe3ad858b27f20ce49fec60f22d94fee7a3929b1e194fe62b68481890215fa9c5c58d0b1e134426d84d705564e2c466922d21e2437c00a90dc919b08249d588cca7ef039c47251318a1e44c29fac64109fa21429f9c6d30a49489e01f92270fe5172e0d2855d0b954fc613286cf0ce54fbe01a80d9010516ae221814d0b554fb63fb887508ba151c2d24839907220ba9f5c04b08f516ae072820e8b4b169426885aaa7d313a406580a0a5f305ec97c53e782fa099404c53cf8fea401c9e78094a7cb1dec1c153e38106021411292e8a5ff00d497f53e18a2214ba9efc1a104ea029285cd0b901354f7621b82f6a7b7012c23c53d984e64f5e327825aa7ab10ec10753d3a12214929e8c029007e474c05590cb00de0fdc08e82b5043a24229e7c00101554f3626984d106f605d49e5c01f04b54f260228478a78f426422e480b80620252263c13b02f603ec08a880b200e401426353c5802200642c7819709c205d412980a6a41b00d49069120a0b30d4c82c53c386f605d297fc4f525fd4f0628b91208d1f1cc43af46878d0e134c3474229804a42ec1148346a0b308ec82c84228ef304740ee81428eef1ddc3bc84e0a77f07e405981cea77b0fe43dd53bb835a04e40f553b9895e015c92e53b7892614829dac44f09d613829d9c4f3033a168a9d8c44909321f729d7c7350ec14eb63b8908aa7570ff48a353a980ba145405f53a78ece1eea831d0630ec14e961f7841ea7470fb420f51c389c6470a9d0c3d7062d0e0e0b38382a73f0fb49cec3570ec24e6e832841ea7331b4c475539789fe148c9ad901ca72b1924345539381c602929c8c6ef09ce14b299fc08f0366161c99f80aaa71f037c05253758fee1fd443a937508bd4e3615580f4a7170a5432a8517219e477c270801b03764e1a9c4c89711d54e1e91690dea6a34d444755385881e1f0a9c1c5a30b5616043c3938190a2232c3395375808a1fa443e806f00e211ec966c3592599212e41a884a8bdf08d49ba85eea4d71b9493553798de24de29bfc4df0d114df60c9937b8b1e168a9bcc44326ef1ea43eb5375912620c2964d2c904114dce26f85a2a6e3016481b536f8ec2419420e51578056455a9b6c54f0aae4a429b5d3570a414a8e0ce92a2a6d3163c0ba5367829e051c1a353658f0e169a9b1d2270fcd4d862fe9234a6bf1ea42d384df0d094d769138896a6b72024450535990a2225a9abc7f111414d5602292ab80524aaa9a9c7a90b414d4643f889aa69f227c291534d805219c49a5d001012d4d268488096a47f03ec91f5347a00e20f29a2c509035e02ba88ac45122294d0e4389007264d4d0600c8086a67f202444a533da106117a99dc1310af94a0e3a48314a3eb19549414853a3ea214a99cc1a503d14cde2658162a66b1dec8a353338bfa3fde25b8ff6a66312dc2f48ff6a4bf13d492f532d81924cb2997c22f05e94cb61358295014602fc269932b8036095a994c85711fd4c9e025850501554c962b48488a64721641b85321845e4c7e2618088a63b0d040e752598976496298dd0e30816448288ac51322294c6614480aea62f136412d5315895a240e28a80570916240c24452f3806a4bca812c50b20494c4e279819701414c461a88760a61f06940af516b818a014401a916aa61b065c2c7930b89c24c262d385a30e861ddc395530789564972982c7e306214c0e2a3845ca60322a43c652ff81b609e405152fd8bf2180439551e58192479297dc6a711b6201a263c03f098d4be6015803f22ae1fa43f38819200e131a97bc555094211b297ac26b014d4bce06d826b01454bc601c84ef0aaa12dc23652ef8a0e1a9a976c5c50d262142975c60f22b5404e3209012a5bf014496f5169848245a2974c15102920d1a973c4c300a2020c0428151029209048a78347038a02ea92dc0cf052a496a8d4c0bd235202fa972c459142d4b8e04a87f3200a4b8607d92daa29f0a8c8a751a9881646a296fc0cf20314b763f487f523e121164228310903b06a42c3881c8e1b217438652db83524b662c3815ea5af1e1c2d052ab830e4aaa96ac29504ad4b4e280847aa5a30abc87352cf80b2016c1a3516f838a45ba955d2ab01294b3610f904511754b2e80392baa247448c0f5527b88a249ea964c1a501554b1e95981eb258b209440252c38bfa11aa960c061068d4afe3f990072567142495944c7834e131c05552bda55a200295dc04b0a0a4aca95cc04b0a0a069c0be92b78156402404a52b58c0a18e2959c1af01554ac601f806ea55f4a5404a52ad8fea429a955c7f70fd6455a954c25704b6089420282b0a54b13d495252a7806a036405052a584e6029a951c4f501be09e4052479d8f3a1cac94886112543085c2f3529f8f52169a94ed2932019022e072808aa537) (q (ReplayFast.packedGroup 6 0x233422d8c2d17022efc12d825f0b32165c0ce817902b230b413f8e791ff632946184ffb8b1e50446538c309fd3504473f4e7982b217a473c85f50bfa45b466f9173179539e60ac8e790a1217a413f80990fe6401c802901d007a3fa492e84911796163c2fa85fd1a0e45b27f4c58f280230c273cc27f185d30c62fa916c985f4a6ca04880100064952616c75d0af1307e01f804b1be12f8673894111d012f2e01892ae977f137c097819f033a23345c0825b08b60a5c13e4b9f8c2612ac31d4b8b825a00925c0c309042e45b222dc45b280d233626f858f0b1a04bc0cf819d0b320c1c8aa914727561f4c19f82a90dba1ba48b6821723990946155924d0036437c18386e11ff504be2c6858f09ae04bc155845b04a24e2c46687a902b248b45ad940684a304bc09a858b0b1e136c21d87ad04de083c10485a5019a02c40df8b810e96156c1ef8105007609440124b818f5a169413782ab08b6501c1288b4f8b16163c26d8555020a00ec012445b89be135c3ad87590d9104d6155858b0b1e137c26b825704b2006c10b80bf1ff207f491687ad07ca16943a5904b0fa104be2c78135213604bc5a7812f0b1e04d484d84df09a2096c12c9413002a0c2410b827f052e0aa45c081d10dc20d14189916d0f4a4e5485781fd08b629fc53a810b1545116e22d8b6306ea2e1e1338f8296c73e2c595c2611f29116e750843186ea3a72097c45b0b1e04d40978b6316561e9421890c096c7163c09a845b025e426c26880151686437c0e882a5052e0ce41a28249254e01ec107843b04fa1ea40ac85f516b645b2097d09b09b648b420383b504a209a40e8820f068204bc095824900f6009222dc1350b1e136c22d8b8716c6101c128922903a12d8e5c3845b026a2d8c595c58f09b62cac0e88345025e04aca03824b004910c62c784d109b607f421d8431088602840e88345025e04ac012824b04fa501c5ad8158970f116c09a858f09be2e04916825b04b20c2410b82a903a20d145b24b818b1e136c21d87ad07ca0f842d283050e96101c0e88345025e04ac895916c88b7163c09a909b09be005422d825b169f48b421d87ad07ca169430cc74b0631116e00a81350b1e116c1348297270d116e30c81350b1e00545a181d10262116c21d87ad041e2d3c37387d6969f509c078445b88b62d3c09a858f002a2d0c0e883450672137c91690df0d764a845b2d16d16c71e942ab85a48c33116c5a781350b1e00545a181d1068a0ce426f809d04de083c91687c721be1694a0292a11659116e5a7825f026a163c00a8b4303a204c41a283392136160426f84d109ae17a45ad916d0c32177437085f70bea1b0c13f8297049a2d7413e9189013a239410784110f8e169431d85470922116a5aec43b0f5a0c641ef4b5b8f4a1d1c2d24b4f826a163c00a8b4303a20d1419c84df09ae1b8435f87cd0f4a4ff25a1c40b080e437a59ac3eb0572087482c4b2d8aae45b2595c33f0816501a592c4ff015d186630c8fe8826b4ffc2d2855702692c8e27f8522961700cc22e48df8a4600cc9e347939e5603eca0f437584ca098c74a415989be134436e8684826b4ffc104858f0b1a10ec9d584430882081c26881d3026a1b749ca82732842501c152942927ee092426f84d10dba1a142d2913108ca124428d8315272a097c32d85470b1e1a44a028b0b02b20dd436a88e111be23dc4548793162a2ee45e1876b07321cbc3c64b158e6a4c423c9cbe317822f3439d83ab0ed61e320accb2d166a2cac58a8b2516460eac0ac8792966b042c1ac8c2f185a2e7c60f86d50eaa087c1f9811d05fe4772596c35b0ec623ec47e88e311661b545968b430ba230da596c5d117512c2e32d8b5b16162ccc5968b4f16692d6e5b18b3b16ca2d3e36a8b4f168323dc4704b0b8cb62c2c36a88e111be239c47b88a911662d6c5a785d116812d6e5ae8b8707261dac39d878c969f0d6c3b0872f0e6a2d7a585c3f305fe196c1ba8b4f16162d6c5c0875106b604749d7821f26512d0e0ac879307320e4461847939e6a509473c437597c22e2c5a18bbf17961dac39d839902b21e4c1ba942b90b22412750ce771cce03ec750542981e21b74a1084d109be1a142c585f5277245b419c856d284f130c2be54258062421422e542389f2148aa10c4df09ae50763ad87590d7d04d63708134a833012c01f8e3ca82f00fc038541389be1344053801504b550360c280989f5b017c24541358412504c9ff858f0b1a10ec9d584310882081c26f84d70f9a1b0c3ac827f054a505c09a8fad04b51f7622487dc9d4350347504fb19e623ec4a068ef69f5b097c3e687590b4a082421d84430882081c26b827d2312038404e82491f5a3fa424390bf0e4e18d42328602a7f71b4c9cb4fad89be420c8b68fad0bcd420e26d833900c642ea7d6c5a5041210447d684910af93eb62f485470b1e16042aa845b9f5a03ec22d4faf8da64d3a7d6cfad08b73ebc7a38f411da2420c22d4faf9e463ebc3698f1aa107420c8064fafa69e3cb47078ec7008a4e5a7d6d3fb28323ebc7d6934f859a4424420934ea7f7507422d8871200e4fec8068eeaa83b3f2ca068f069f5f50643698fada83a3ebca10900d100221cc22d81831f5950860c18eee9f5f060c7d7541da83e116c7c3941d009601146ff541fa8123bc2a0ec4f910e221d4802887b1136) (ReplayFast.packedGroup 6 0x41660c681871ed53fee0c2879288e300e42384fe9a6d601ba7d8c8f10ae93ebe022849500dd3bbe021905a9d4308d473cd0610ec139be12f934899b30b7412b4c2fa1260252616c655181f11448d84c03807e13fc8f487ff17dd2f860be880a96df017428a848896d7144c90d4b4f85d618f2590cb6916d611645b74b1f894211aa552c4990a4129d637e863c91cb12ac31e46e789fa1b4429146dd8b1e4eca2ccc50527b5119e27f852088b7063404a443189d611aa154c4f3033a0292125c7330ec1058e27981a1014d0566556851d155104d601f936300e104be0b1843082471e943eb411b833e0f8204ec12f0f5a1e94125809d0b321ea408d858d0b1e137c13e8135024605645c08345067e50840e886e704160534078424b8b1e137c26b82970dd2116c8aa86c482b32c7c12b41238f4a1eb42c6858f09be1f2c9d594211702096a04ec12f0f5a16342c7809d27564554876409d825e1e94233811b08b60a9404e875b0d761ac461687d4813b163c08d812f0f4a116c15582a90dba1664a09824b08ce137c26b81590dc21afc3e3820b013a048c5f046dd824a07422cbc02d24222fba0acc6e1284104be233811b0b1a163c2688aa50b2e303c097861902b22c8436e82050142005486f82a5028e42fc3ac91128dbb2a942cb812f0b1e1634607861902b22c84857855708b5056621d8c02825f04bc21d90c0825f303c5528b4f08ce046c2c6858f1642239436e815928421d1ca038b81025e29d401d812291cb046c8fb858f0b1a2c84472846721e20a943709421185b051c85f4c0f829e046a601c26f07c92d3e2aa8b4f154b16940ce8aa4969f119c3d28b4e8247136c093812300492f860a78a74969f137c3708251284245b258fc297055209f48a3825a954b233408d858d0b1e16948fb8b21040223963eb90af0dba43c2233c11b029a239438b830708b60a5c18484df04b6134426b84670942155497b88cd002200e413e848b0f525012233c8e50e2e0c1c22d82ab052e0c2426f825b066e0ce42c5856d00c6420c01c8acd04fa2d3c0ac84670ae9239638b87270236134455286e1163e239410287d717271ea43014b1f954a17a408d8b930612137c183825b0e2e116c155827f026e163c2c08be11806337c019849908be21e43f88bef007a4c1c58f4c0389fe00fc80e88030fd6354c5f7c499005a01ba5f0c25f1b5e33a4687802d036603ec83f9409198a060c1378f9297271c5c18484df060e096c22d82ab04fe046c2c78581029a2e4a5dfc031012d2e4e12f8c6718da23bc07d8c63281209bc0c18c80954b1c5c183845b052e0cdc195811b154a05341244b8f89fe40725aec4fb0d652bde27f8aab807e427480e4aa5954a12445584aa58b1e134408d830909be0c1c12d871708b60a5c0ac8aab05560ce419a81d1029a358c12f827f09b6135c552803d21762b3413e9415033a082c2088af70b4a1f2c3e386bf0c262c7c64e8faf18f92c7e01f804519c92c5e66a803f18ed2bde2ca8573280a18e2566c71706560c1c0cf8b5c954b134408d830909be0c1c12d871708b60a5c0ac8aab055609fc5528ab18dc218f2555c6e711ca081407087d70f5a09f2552c58f026e2a945558d62954b31f466c8cfd154a01bc3ff929a955704dc5558aa500de1f9c3f59007113612ac11486d32212148a555cc9d27f6319a552c02d1aa529d615282a9068d23360cf884f8f5a16921efc7ad07bd09462fb825082b31ea40ac42518c1e4a820b1c26516c504be15282a90289046e268812f0b32046c373916111c9046e2c7858d025e067c0ce8599163e058c1598af7025e067c2c7858d0552451c0bc825102c62aac13280990ff621041598b1f119a1cb438b870f033a166413e82a504fe0acc5df90af280a104410190bf181e2ac41638a8d154a29d455a811b043e0d6417f83f3109d2aae097819f04a2058c1598b1f033a16642cb86e10fae080c220827d16c60c4c5558a75021e2a8a128c16305662c7c26b858f0b1a04bc0cf819d04a216640bc8acd17c209fc57bcb2121e12b360b18b1f09ae163c2c6812f033e067412885990b2e0acc0bc86e10fae2c84101844121e209fc56686d306262bda566cfe91cdd1e4e80290070a1242da3a6c7a711391ace3fa88990a45058e0b18b1f119a163c2c6812f033e06742cc85970e9a47dc59090f1215e11041894163963e135c2c7858d025e067c0ce82510b3205e48fb8b2121e209fc75081631f263bd47978fc304ce30ba0b1c58f09ae1634097819f033a09442cc88cd23ee2c7c59090f104fe3a8404690af04061d242f4859702f2160401780950fe6401c0b186b315ee1e4c27f91d3203a001c0058fb110a2198413e8b168f2747dc59090f1215e080c13f8ea10bd205e47778ef704ce17fc3c9827d27622c5a0b1c02f012a1fd444c87f3200a1fec46887cd0d962e3c7778ec71dee099c07d926302c613ec33b83930a4a16ec5664b8f89fe45cc2914b21a2aa4eac3e84b1f919a04bc2cc85fb02b12bde5648a7d021e2bda58cc6dd27292c5e39687170e1e074c3a48bbf041a4eac87882a5217e046c5c78b19162e2fbc1ae8b1e96332c641a7810f18062c7e831814296332c8458f8b1906a21d841c9876b07e64c8c4794b8f971e2e4c0878b0c977f07dc1c190af21e1233626b84df0b1e04bc0cf82510b2e)))) (q (q (ReplayFast.packedGroup 6 0x54ae2499422aa53193c3425527834a1edc2e45153832606ec8a99040aa4b1e1c960526d8b2649b2a91c181012954863da84f12233066488c523384b648cc12b551f8fea2264a00c5cf2801149e22e90990a4d547600f816ea9d313c4a74551b8dda4922a8cc4d109be1a32a8bd3d3012954562a785a8aa271d740988346aa231d6c31a550f830e2f2aa86c6f12491542e4488896aa13144496f533f8062124ca7e9422a433142499f517d896e4862474c4ff22f9076e0ed88e8a78b13cc9e245978932165a477c58711dd4e7e397939ea1471b3c85153db8a0a4f6aa45c7372915116e019845aa81b1cc43b044c78056131a9dfc26728192e1e1328b869657099459545db88164efa226c44d0bb520a6180882884270c0410947db86021f6a0e6c2fd039952061a89480a1f7031c87d53eb8a0a4faa128c65704a14836062920ca7bf13cc9ef539389d24e4a9d6c3f52759479628b91e4a8cf0f24a33512b807244aa238c4ef08e14a8632b92a08c330d8c30c53a18e8a4e82a83c4d90d155416138864f0de25192a81c27129bb193c27887b529b9059680181648e9b1d342925501a9fa148aa32c4f128c94d7e278935ea9ff163c60754fda132117aa7dc26d29f313c4a7bc6f129eb193c94554f3898618f2a78c4f10f5253be2c781930b4d53b62869352a9d70ffc15854e98c9e1ed434654e78d9e1a9aa72c6f306491a5634a901ca9c70a5c17b54e1852e4cb2807d00f0d7d10b60de842d04154abe9c392af1015537e2248900a9bb1bb434547df89fe11240478303060200fc24c802d0a461f7c45054db8de61a2aa6cc4f3014d428601c90a0a9af17a49bd51c3896a470aa6ac58d25f9534e0228beea9a313e424b9322a99f13949f054cd8b1e06642d454cb84d20de41498254a993139499454c7a5d2021a836c051019a41b2a62c1c122d1405601b84bb2029530ea4c94c18e9a4b82a5fc02304ad3ffe1398ffea97b05c426b80bca977031c13982a8a973141c429502789ce409aa5bd303235552d625e9452a33b00fc8ce54b387ee087408e8908a96313c42d152498c9e4922a57c05d260d526627d9498a7d300fc95950ff88a643fa89ec1970b1e13a428880cb27d202940098017227a05d2970c17b25c152b606490cca95701148ab54a989fa1b34291532f84fe4cba816c6550dca40b2805c6eb2015529e2c78193210d52962fe937aa94713b425985fd08dd4b0e27684a1258552863278256a93f0384154549d8bfa10c297bc4eb25ed48b6438887910ea401c3f8889b203a01c415d8522a16f13cc85b416d82da48b2a4dc4e904d64e4aa4cc5cf0a414f6e24a93daa92f00e42aa912aa58f142405546c780a2033c86646c1835e4b1a35ec6c709b21b0235bc6b70d7a1382a4ac76b0f1d522639b9488a9271d2c18b549184461a64839548f8e6252361ad8760a9170ea418854898cda1dac1cb878ca90f04c40e848e9823a0d5447493a2a90b216482454838e5e1d82a40c735062151fe3a28314a8fb2164845547b824a071aa3cc1811da151de27f9227a44e47c2a3ac847062151ce3b094718f1e51be45488f4a86b142ca1a539d8e5e4e72a36c79b0fa151ae3d685a6a5bb00a401f92dd00e151a61b09054905b17a45e54049808e012441651fb8a0a47eaa33c74b20bd51963da868a927324e401250fb8376063c87d80a10032133405e53e388164f8a7ffc0dd1ffd518e11582b0a8c30da41a3545f815e4d1c16650d5a1aa0b329e0c2ab278105760d3817d015e20043fa8819012a000c0ae545d85960d4c1664fcb9f96098475b545b84de058aa2cc197014d515e29f856ca787163c9e150c98b1e06648644eef80823bbaa2ac05d0049514e06a93e0a8a34824144944ca89f060c921d24323b314248ec544da68e0b2aa25c26f0149512624b9156a88f173c29354458f321caaa14c045092e50a2a21c341049150a6a1488eaa8830d8c18952ada55a2262364c6550d9150fe12380888b8b017444f85c511b613243515435a86a4072a1ec057010950ee1bf8254a6b3134c12d451fa6b2147a8e8c26b23a106ae02381ab01554d8e9b1806ea873069409b8208a86f10440f65435900e236c35454338a064c8aa18c057091550be12a801f02e950b627f803f0a4650a69ab8070a83f125c475935722e93ffe01a8ffea1a310dc868541589e6065c8c341b9820206e40b8540786c20c4aa02c05d24b9171628a889f112e236c44785c90b8a06942ae80c3091e09fc30286aaa80313ec29253ff89f6148a9bfc4d126fd215e17f83f310ad4ff610f93fb8baa18329fbc4fd0d9a1492996c37b04b14a2627e8522a3f7012c803887b251240728e8c0c9052a47ec0518011002a474405f51fb852a133426991fb26594ebe27a827b01494eae20c82d0a72b00b424c845ca7170144062931ba2424c6c9f15387806211729bdc4b726d7155421852018baa19149009072a6a71394296467b89e2137c33d85a8a6531434252852ea647011423d531184ca025a960d16d0b414abe0bc91c0a54f13948375229817a083402c805b217d486e9b3820ca3ef1be419251dd81d60c928e6d07d012946c62789352a2e72d0c0e7514780be4b02895c4ef08d943b601780952122508a85bc19726f5427603e836902a5424e3c987f2a10714342b6507f8aba469a831c6cb0d65) (q (ReplayFast.packedGroup 6 0x8b4aa7874d0892332465c8cc30da613e4a968899112e21cc2e28ccd0c82542c65486c92ade2c2a364c4f919721b4c656952d113e210444c908d0eb632ec13193ab0ce208bcacb45c58a2e1d643ad82ab0d9108b611685c515d64f0490684c322d5483606284f724194b9e3678fa8a41b1124a0a9574a2d7358c98d4aeb845a3a6a2e2c22d1d8237540628035262a3f746ea93c11fc6140cabb422d8e9a171411695a515d645ac0a881492782550c9068d1b229d483601a80c500a211249069121017605e426a81a521764b9c7ae8f150c8248fe048923ea47b03ec91e55a988020f34222556b873e07329c5c10100492bae01a80c500a2130c041814915d6351c9c584f70a2e4b9cab5959f8d9a3e32ab5c449223b3e3478d94470c8255aa575d11d006a031402886d32b3e24cc27b84cd2176028c8b4825f15d5569e1b083d30625569611685c50e9a56947bc84f91eca34ec01a80c500a2130c88e80832636090497484cd0a2e028c7c0825f0da22baaad2cf8b0e9a08b401a80c500a2130c88e80832b3e24cc12084f7099a145c85d92e90146097c9738aeb0da2530c7a74aeb845e148c577889f0c5a189c4208aeb15e22bb4165868f0baa09fc11188f301762304207860b0d422bd2ad1c4c32635568627e84f91fc1567e01a80c500a24c6c49990ba845b08b474e559d80a245220f7c415036207b408681ee845b08b474955978bd250fe2618638845b3a14acb84f90da654b444f8897108208b413f91411d2a0aac74f8641054e0a8c658844909864ba4a1f86412192542c73a543f816650fcacf422d8e9a565c27c86d32a5a568474f8641112e1124261822d0b9e542c73a90c904fa0dd45fc422d89f254b444c88731d3e190444b887b113e236c02884491616151cad1959f042a0904ace822cab47130c0a8857eab3f32c4acf916f012239d2ad0d59709f21b4ca9688990caa32c440c84c325a24b8473a559f996245bca9b8e74ab3b181423d84770d4600142de93f4ab371904a855599824a0d1aacbc5c51d3145061319140a98f130ca63416b825605aaacac1a92b15564e019845eab23492c12e530b8312443a2e2c05108a21714062803521764c522e2ce93095e4c2c2e2558f8262072aac6d14f239147f60d291fcab1705fc8875589912e5002ac2d5852392100420787d0ab0b10341ff87d08e9b1d34ac2954f2b0f561c64d84951b8d561e24c84931925553e28a954eab0b1d346b3875d0eb61244028848d0926357aac1c4951f4156060bd920ea5a3145c15590e700a255c40e281c304fa45a41bd825d002a0854968557f9c86387cab9c6cd28011d363a68d630932124c63b8d5b2617014422890bb006a32c23a6d30b0e9a55ccabe53818c821b3c9c0557d88ae3e8424a904eaaf7151c85b50f9a1f219daabcc01909e6065c82080b1014154d6a9a87990f4a41a485b545989e65162ab9c74d092255cc98d84f70a2e55de9738fa7089255d67d48f2312063d628c7c215231d55ce3a68e9aaae3014428b82ab0caa3fe412b81c3038a005410a916925a34b44043556f8a8e213aab6c2410c2a18ea427c199109d55a69fa88968e9b124c24c930b0e9a38caa60c1970b1e16a23a6d30b2ad2031401a84912636145c27b849308924b9c3a68fbf1f823d8479689038c82504a3a6c49312063de47f08f470b9e1b443a692e09207124c36994c10c823d5c2248903280255aea858896a9833dec7a494c128014b9e01a80c525cd55a6249930b1d31558e0c481f0a5a30544974916f25a14c2e9858e9b2ac63e9aab3c81925c1205e09d92e102f603ec40b55658352161c2e355638a2a124402e848b0c221224a0284510aca3ea49868f590a0e19042248f23282702442c38895103e4b8287cd56305a10656137837b032a4f34a0990f9014d558e846883ea61b13cc9865561832e55762c78172aa6b13cc0cb8b2caa170244a9a530b8a2a124402e848b0c0a501424c955d2a1638b424c84911c6e501402e85150912122c3088e390c0a15742b28e1d0c8213f4369851508a2173ca00889f112e236c44786a704fe47240d285c70b02161c9858e0caabf101c0e5550b81ee37dc6f58df51bce4ea436784fd0c82542a985c4f3032e4c2aaaec51509224c6c2e28e92aa1709fca8545c58a2a4c6c74e955d0c821b4c27e85152636017424586170c221814244855d1d0a173c2b29401113e225c2e288db111e1edc353827f21ce06942e385810b0e39d48b781510afe155c395865907021e643c2555d8a2a4c6ca028e9eaab70dec0e5416b880e05ac0e5531b80a2031401a931aa9ff13cca7f550b8d4e542ca005559965a168c3d9916c965b169c59685a4aaaf062c0f65555853a030420082f687cb10dc1f2555389a2137c345555180b646a2aa7c75b0eba0174247554d837605ca33dc4f10d0e19ec3465079813641e422e554b81a60a740e080baaa9313f427c8e58aa8f00c4aa2d3490a4549f6327927caa8713f427c8f7aaa831d6c247553f84ee5192942c4f12509172e28a827f0d36017424485cb239154f6278868509be1682a83c4cd2a0d54ee28193c8a9fb53f4a4c5539a5c2385aa9bc4fb2a6b161c4284113826e08bc03940078276455c0038112aa67161c0d48160aa63193c14a8258aa5f0c2c1838174920733dc248849312063c82a96c4930a45) (ReplayFast.packedGroup 6 0x48f28d3c0fb266d44962b6857ca1e3031c856509f97fa38da777c0c721ba372e00890ac97fb00d456bc4c320d908b60208ad704592b668b4814501112b5e24c849309223a6428a805d091215a4aa78de9019a05348708089038232c48b44539832646ac8a9422d9d2608b40208e9d15b213ec00c8b1b00ba00f4369802d0a46226444b889b10e621ec3f5939508be01c439e8231196632bc74c8e752792024429c858715ae1b4c3208dca95b313ec36984490a46226444b908d10e64e542a38ad91d3e1904a858e750376064c86485a506ea42ca56cc6d30a46225c44c8873272a151c6578cb308921a44a578e9915b2542c73a82ab17f9372e2248523112e542c6af8e7c9b3f4d9c2bf4d5f8a46225c44c8873272a151c44d8bff8fd621ec6e54bfd8376064c8d580c297f7145484f4bf990e621ec9ca93c90a8e2fa62ae85789723163c0dc4b69a2aa43c2584c137161108b61168de8963706ec8c04b09895615fa422c7ad0fad205e39087c2845b01040a68e9d0da60334116827d06ea130c2d4808917fa2fe458d834f048e0904316857d17fe2fec3ae87310ec223f465887e1214a1de45c8422d845a01023a6c2410986544c2be45a9898602245f48247062508b60a680cd033e4f52020c74d045a01042d48f89102e3d6240dd4af1f41205e71a802d102e3e4c20c813b0312353c791819710361fa4439957b08b9206e09d9157007a01147d08515095612245b48b090ad20d9c0a94817870a35846b28817032a3c8a40bc13b005a205c970817b0a96206c6a787eb101e106c20a9157000e3bbc4224d4f8352449497041158312045256bc44910f62144900847a8fdf190428188508fdb190428188548b5301042d48ec30a0e01043a6822d0fda21e43f88df31d1a2b5c8ab47ed8e9a01041168df3005a3b0422e85471d1a3a9c2d48ec30c821b3c224813b15ae455c3f787e70fda210443d950b104a39fc4278f93083206246a781e903e23aec2da953a95af3a346f9813b1d4e03dc01e80451d761454255848914f215a40a9836706c62b5c5628af108320732496c09110a916a6020822d01ee16a42808d5e8b5301041168df301ee1d342d487e710f624b46afd1cf1d7524b699185170c0a1954155921c8b531d34020822d1be616a48ab8e8c8b5300f402293071d750106116874d125a13ec0208d5f1b3e38b47a88449293222644398f8d0d9a4474abd939483df13cc0cb858f014e07bc2d44d9f8082367ca578f5109f61a44a4c8f87208b00b444c887308be226c3f5889710f6011499194d300e2050645d821f028241126cfc0411c59357e0208d5f1eca367c7df94990a2a01742288fc709fa225c44784ab0912122c2e7855d0aca1844ab28f311b0e362c9864d9f80823d945738e409abf01047b28e411abe52bc7df4d5fa932011427c802d1132225c44d887310f61fac22f932300e217a4302822f241932ee02284f9005a226444b889b10e621ec3f5939508be4c8c9348070808332ec6af80410892469c7ae84fd0c821b9c44b8d9f1eae017428a8d1b1a3e12ac245950b0c2254d478a4d9f9eba1b9c44c8873272a225c2a3889b0fd621ec6cf953aa34f469ca578f56a34f1b4c016939909f250a444c8897045e21cc43d845f264617a4302920c9abf3d6c020ccbb00821d74aa78d6b1abe4e6444c889b10e61fac9ca94d30a8e469a906c6e10c6945ae28b82ab10de549c06140418082526286cc4fb2b3507be12f90b2808345ac44b8899211a2064439889f1082236c44d87eb1142209c0208cbb272a151c36984490276455c03980051a9e145402e86d309e612ac983848b0c0a07bc27e864127ea1a9c2c082b525ae19ca0f7cf9725c206547934041997645ac016889910e6117c2f593950e7a2284413889b0fd6206484686d30276455c2a494d300e601040218d591aba08cc2e792e103de3c844158195115a3e44322878921b145ae65d949922d6145402e8451113220646b484ab0912122c2b2861125c24c34792516b91361fac09d94d31f4533266648fa2a0ff1b4c13193aa9bc31e1c2d24dcba792367e83f94d29ae31574ab24d4f883245040c491fd03d11a76022869c95b3011456c4ccd8f4a1682664c4f9008a4c8c038823118c132ee70e94990066226440c887308ba151c97090b71c1932b63208672820f041c3ec4c618baa499c305492d925a3a4a573c0450a7b14f4a4c4ad989f200b444c8897113621cc43d87eb272a117c99193c900e21cf410f8539240124b67428e9d045a1d346f48ad91d3e1b9c44d87eb125a1454a558e98925b1d3474e822d1bd22b6474f86e711361fac07b892d15cd2bae20c8aa695cf3a7c373889f11b6226c3f584fd0c821b4c05f827f0d4e1814a55909f1d312b7ea478add918e23ea56cc22d0e9a37a436980f70a2e0aac9d480bf1d3200f434e492d807a455a3a7c0912a6d1b2625585cf15d11a76475853d91361fac8ab422d845a359c116874d0d92352c68f853d0b8a1a7427e8d708d3b1b4c01a8523113e210434e827f2282516c6a7469d818a0cfc1a28051017650540e5453d806a0314aa784491b9613e42e28de10da21b9c44b945b1bc2318469f87590e9e0cfc199875b0eba367c222841915b224b45708ae315ce2b5c56f862b0c621a743038add153e2144398948f0a7a1dbc3f288f28d93))) (q (ReplayFast.packedGroup 6 0x1042d48ac51f16149c291889910e64e1c2a388cd170d3326a578f86976f23b499f9423176e226c6649386982f4d24a114bff8062025ca1287f30fee151c5ff4bb790e221e443d87f129a245d496694d2958b16a411680410062024c07b8bb7182e2b143668f6709f6173ca7e8669212d2b1627d8041045a16a404980f7176e305c6e580310a46551c44c889f04ce1fd443988db012a4e1c22f86630cda04449d4827f2a9e145402e8bfb09561814308848915e62b143538565060a1e6c7d94dcb8062372c87585231132226c3fa88730fd602549c38595214e3d826e5c08d2a92387c71e8cbb830e45fa60bcf651c824d543648fbe976f473c7168f5126aa3e1a53cc4f926e916a6020803116ba16a2355c19f0b4916a6020822d14f216a435586d1295e3eaa355c041045a29e42d4954f0a2a01745db852716c63eac27e86e7113e225c46d888f17f612ac3028611091215742b28c170d561a8c13f84c9239206942e64c179ad21edc21d946c976f52bc2d4c5a92b42487471b8dcb1f4516a60188691197638dc5db87f30fee21ec3f588750b524e1a5dbc6cb0a2e025c15b82c305822d8c155865508761b0c60b8629176d32ee71b8cbb1f45439e21d88449b97148c44c8873270e00c43fa8095113633263f5859494f30104116809301ee29e48e78fab21ce3d6a53cca792b4248746e58fa294f338dc53c825f215a0aac32a932a94f31a440188097284a1fcc3fb887b0fd621d42d4c45f0e7a33222cac10d29a5149e27d9546845b1654293822d029a0334020844909f616a4261906d01120054120824714f2469e046825f170e3e346a58d470c82429487084d904b60db41bd8f1b0b0e06048d34a79829a03342618089048e41b40098a79034a07040dd874d223b3f9c67e4eef82f2081a53cc031011a11247c686412302081c78d81792a6e493a2d4d29904591656293822d0082361c6c5814d019a024c22484c320da022453c80130482091c85291811e62081c0c0819f12022d8c13e810f0b51149e116814d019a014402080310a4e1b4c13293110ff61fd442088990a4613dc05f827f26420b2a293c22d029a033402885270a2a553c2568489091641ec9d480890ad20704155862715de1b446ef91688a4f08b494c921d008208b494c95a1029a0334018852311321fd44398095270e130c0868a78845b0104018822d1dde1654a57959f0a4d43c62f4863c8a4f01041168eef00621654a5784491f1a3d4427e85cf223a425c293956f170d3bbe020803116ba3bbc90e804127fe22643fa90a71eb53bbea57822d808208b477790f1241e3d847e092d18d9a13f49568522a41f483c96886cd0cd2543c7b352d189f202348bf81871ea1483e01880970fea2264acf9422a1e343c47c350fb849e025a878c4f9012643c4261920f04be43ea907d0970b9e3d4287dcd4b1a8e55c478d50f1a1e23d44018808d089205f404a8bcb0fe61974a9b50f189f202348bf817d1ea13bbe01885959eca061c2ca422d808200c41168b5d8da62d74988422d808208b47778f791fc2439e95686e69ddf08b4ad08041243a372e046917f030e3d6a116c22d0082024c2e282ab0caa130c79292d117fb0c1c18490de845b145c020803101260aac873822d1ef205f42cac095049f1fd444c9498845b055411686cb10de103c26181cb02924cea116c4f9011a45fc0be8f5a808308b47c480410b2a427c1168f2317fa01048788595045a3bbc0488491241e031c22490dd055213cc00880172afa145424593a90c0a09fc12784e10b023ea432086cf29712ff60208595018e372c5fe509fa13e43ea934c64124cf141ca8550f1845a01042ca90f117fa427c79150f18b2a2ff401380411dde031c11690f11f120aa412f819d09e63ea404884490c821b3c283950b270621c498150f18022010487885949ddf08b47d34bfd808243742ca48538322137c0b945959d3608b60208449045a2ff424c84930b2a031c86e8011006a427c71e8e411c1e2feca5793a9012213ec2c386051c8609fc366864110a5165677784930932124406390dd0022005c01a909f09f616543698e330a2a4ea4245860504fe112415484f3049e13842c08e390c82214c0488e0c8b2b126477784fb018e124c24884491cbe386472b8c9d193e1b44048858717f6185c308851520f64ea42448605214a06fc13f8565029e214c31f84f3033a2cb4270859527f148f632086a6a41f00d483650b3a95e395a5fec041045a42cc5fe50eb89fa13e47e050b3818e3bbc90790b321ba427c87586411f1943ae7c686cd09f6112415484f3033a097c78d80912a164e0c4388547272942ce9078eef0da6437484f84fb0a462264846881910e64e542a380c721d61904154819d04be42cc2d250eb818e3c9c154819d01f6161c13791ab1f2e43ac0c1930ea41f3e2c77790dd0022427c907921d8da23eaa907c4fb0a46226440c8873272a151c06382a909e606748d5826f0b4602f42c081a51f2a3c940c1920ea13f004400980c70376063ca5e4cbb997623aa5fec041045a427c716804117fa08b284fceef213e462427d90dd002e009c00880130da6031c15484f3033a2c6c12f921d09ae46ac2d385470f0e117443b88d10ce6190471c521d818e0aa413784f3089243ac05f81a5049e13842c08e390c82383471780910306) (q (ReplayFast.packedGroup 6 0x1fac4158231284a1fcc224821326221fdc3f580450fe621ec3fd88d1011a19043f793f1286614ec3b48755020e0c04488421380821254a128031008a21ec0468449020e1f6c461860b25a5016e1b5822b035a361c020803126221fec46882651cba112472a85030c82404c2f585ed0bd21b3c3dc88db10823ecc248805b04fe0b2c353822f2569016e98887fb193232543f9808d0fde140c32088d127e21da43c385810d9e325c64d88db1736006402c805b163642fc70b87d101f616243db888d0d46084c01e87d8842708841094b9b9736133477785a69f67099401893110ff6234422487f30c824fc43c394250a8e1694777c19324ce385a3dcc041035a08ac71a957d1eb217369aa8fa086d7361c3dc8041045609942e6803126221fdc3f585170126171415586551dde006c02c805b21be095c183827d06f20ed41dd834726ce0dac117882b1f413bbe06181a503763f9c7914b9b818606ec2e58e16905712548ba4107820e01ba3dcc041035a024c07b90ad008200c46c3822b26221fdc3f5803d0b9a560c018806f02763d622e6c22b035a38d22e5c5012a1506b60d6814d019a08ac0208d87098641b404480132532172c0e081bf2165172e132814d019a00c42248eef01361fcc58d882a835b08ac0d68f588837404c46987fd262106b60d684ad0a2a014424584890ad2553c1158041295e185c6c385cd02a2358c20d85ca8b9b00c498887f710ea12b428a80510916185ca578605091215a4aa78d630f7247248a78349048e17323dcc03126221fcc22487b9048e45bc415cfa924d23c8a3dcc03126221fdc43a85cb22de0d242e6c5cd00624c443fc88250ff6236c3f9808d089217a42f685eb0c7a3ea46b08d650d961904283818710a21a8c35386470b0616bc3dc8283115a4eec41545cb88923ea42839574883745bcac641b182fa47342e541ad835a08ac7ac41ad8082361c132822b00624c443fd88d1036256740d6822da0263ea20d6d10700624c443fc88250ff6236c46887f304ca024c04684490bda17ac7d48fa11ac2359432086cf0fde191c9f885830fca22b44798905030e06b43c7875f070a09f45cd41b1808200c46c393110ff220943fb88750fe640143fd88d104ca08ac0d2822d026e106c7d984632026151c0c392e103d206c47a64fb3808208ac6c3822d0836441c01893110ff220940d281370ff623443f9808d089217b42f58fa91f4235846b286410fde191c0c393f10b061f940f4890508321e3a20dc03126221fe44128187034a04dc0f4841108323e4c3d690c0845b130c7d941b1883208b20d6c1b1035a17042d886a9050620ac20d813d03e142ce6b18d6722d142262c395808c8f191c2c288509b0f08ac7d346ad8b1e05da2e6d15908c5172e0be92da845b213c7c9422b845a12642e6822b1c59149e32086cd011a025c3fd87f30fea236c9fa88990d4613262d785248457173411684910082112402890b321121454aa78489091615a4264906d019a05348708015275202240d281c1037608ac29384fb048e45a48d3911c8a4f361c8b444c9808208b424885cd2166422422480310992149c3fa88990ff6236c3f984fb0a2a01442458605011a172c7b386cd241d172e020822d0b9a42cc22480310922422426485270fea22642e793f71f19149e7a88031012e025428a80510916185caa7817d1a8e2e1c2938f1a89931454028848b0c0a12242ae808d1f8e3d9427e85cf030e02543fd87f30ff21fd446d888f104a2264a0086cb0b964bb426486ad0f6e1704a1b87d4a16752bc844c22d09263e1c2e6c22d092612642e686d10da642248598e5ea11348f411684910b9a1b4436990891f554b363a08602a11314540289088a47b08b424985cd0da63e8a7d9d4270afe332609894568b9b0104116849309321244018808d19923ecc91e805d0a2a122c30292cd26221fec3f987f511b6226496b84fb0a4a173413f921d1c711736447851500ba122c30284890aba11248e481a5037617342d793f51c7117362e684c90b0e1a8c70d520f8c824fd490793f6a5af1454248805d21114b3624884931f66126471b523d808208b4248849319923ecc875c4991c653ece0188051019a0534044822f1f661454aa7848920f64ea42b481c104fe43ac1329033a0664c42875cd6922d13ece117814d019a01440188fa304ca4c443fd8841059609fc05d81c1048e356c3a64cc9808208b424c84910062024c66493110ff61fd446d889921d603dc7d9805d0a2a122c9d494af0c0a09fc90e94011c55487627e923ca1d701040188cc926221fd444c87fb11b61fcc1168491011a11240288fb30a2a122c30290eb09f6149490e94af1eb9487632093f5241f16bc3514fb3845a124c7ab804100623ecc66450eb80623ecea8f9310999301047ad8ac5a55a50022d4c5cf1eb5149e2c7805103320dec864817522de07140098247298d08b6020822d0b522b147c585270d961b347168cc921d6099c8738fb2a1d700c49d88097284a17a43fb85470fd6044c25590eb17fe3f02089c57f022618f2664c031011a112427d8cc90cd2198422f94af10e221d47c3887b10a2226c9e485ad1549332601880970d9a4dd46644dcb8d9a00c404684490fba025ca1290970bda17ac32e87f310a221ec29d85850b5a22b423c84771186013c305452789f6) (ReplayFast.packedGroup 6 0x76423341d589fe226444b889b0fea401c3f591f123d207549584e0785f6024c09180ef1c0e00c404b87f51132048ca4c8ed29c0f097c9a586fb08720bda65dc6fb05e90bee091827f24620bec65d8e071caa389c6e0c50500964af480e4cbbaade048c76d93551e150bee9188093024603bc01882fb2aee381465d86cd052e382a65dc4f9024637ec0468cba85f748c413f8093024603bc15980311b820bec352809714f20a5c78742fb8df609fc6e0825f26963b9c14b84391dda52e417d5231a46255f471a48e5845e2392abed2312ae355bc77452318df6024c09180ef006255c49188dfcaaef1bec918ce1d24621a9414b8e38a46309fc1338e2f052e10e471c86cd15c22c8c990889903ae48c2ab8c093024603bc13f8dc10df6335466b84ab15de1ae43668eecaadf00fc09192ab1eb1547e09281529b8300c427f8dc12076025a091c1232a3e1beca5984430faa1f5c3ba80d323aa492c9c2955daa96030400d84d904b955260dd8176aa8721ec9e45527860e0c2412e54b98d9a52e2a8fc2950245543e3c38c9a9d430d6c75054bd91b6227ca5454b9845e507aa59d0cf00360a842e2926b060e437a976d2ed0ced0a461348290a9571424428546d852e09a4179543d84d245daa1bc6030c714f5600d80150105132e0468587099622f29e3c05709194f063d087b322da1cac2a785652356151400c8488a777184495050d1829a0394868429185220bc29d5c4e50b4d4e0e0c68f92a6c700fc9b153758eb21af29a5c2671dc54d26046933daad252a299dd0070fd64f4299bc7e910024f42995c305060e0f6a990c4ff16464d6c057531b84d20bc2987c4ab15dd4c3686b915d25614a5e2f49296a6071d643ea52ef89fe5512484c50b007e1fcc3fb90070fd602ac80e890900dd4bb6018934aa593083c092820a88fb1bfc8ee4123a2f211f409192c88d731bec28986130d723eb42cf8feaa5931bec96491dd1c694b2625e8e34956338cc2538e34824711f437d8443024612442498ab12592099c4228e2ea59300c404b87fb11a21f5c3c38e39256b19043668672a4db190436686709b9737143eb4ab18df6110c22b8ab10486196c22b90c10faa1d643e08e330c26497431991470e821c9c3014ab18df6110c32d8ab12181048e23e803124da4b2427f81232569241e2a388cc8247090c37d84430246241c12f82671c5e067c3d6831907c9241e63b84ff0fba50942f485471b9615fc2ba89070c65372e2558dcaa59311f46fe526d88fa00c46fe84ff24da4ad671c86cd0d4a148c13388991c5e21cc98188cca4db1bec221926d09fe40b46e5c0312a8a31d463c8dcb1c6549b612f829705e5493e0c6809a8d731bec35c523d8e56153c2b28574a41f49b40bb520d8bd2118a903c547239f4f1c29151a7895e50f26e2c4810e8218f2558c4810e822ac22b5c5b1015511f683c86fb088611f4133856b093237122b5c47d04ce41e437d84430ad6371489fc03f04be00c46e0827f05e608bca1680710cd248426e2c8451f25370601f803109fe4e5c8e98669267915ae23e82670df6110c4228ee288fb1bec221812320f2196c0188457012e1fdc3f5847d09221264774803f0ad643043ea84810f8208bc11f824300da04dc2bf857d0b3a08246b195128d73184c31d459f853e1f0435e456b807e124401880970fee1fac37d84430246196c22b87d50fae1dd4240822f00da04dc2bf859d270a0822240c63d0c761774301447d8062025c3fb87eb0fe621ec80386fb0886048c83c87dd284a17a42b5803f00de01c409b822f2a2211f490690c10faa181430786130f321ae49f58d5b21fe3e848b690e909fe167c964447d8fee1fac018803f00de01c42a390790df60acc1178137007e1fcc43d85790c6a1574302847d090200fc3fa88990fee1fac3f990071b8213fca5480ab23a635b46e794b29b8300fc3fb87eb0fe6401c6e08dc51fbe142c05591d3121304741fb828b121115ae3ee85e90062025c3fb87eb0df6110c09190790566469c89f86911dd2335466b8a791dce144c309920d045e0b6403886c30d7a00f488887c1091e15ac7f54a79806229e28e6c775081a1f0a8d3c031012e1fdc3f586fb088644fc903822f10563b9c816c5130c2640b289fc031012e1fd444c90791dd252a477651278fea447643992aea0f31bec834c0eb22713f9626a84cf0a653ece2ab90689ddf13948984d8780ba122264dc0310b42169c2a3817920f12e6e3a987550d4529c637c863c92231be4089488d89ca449a3edc25d220644fa3dcd3b91f191a9636684fd2a8916268aa8fe486d7499c3f9422b8302499c92741ada7723e8202dc50126e901061158f89008200c46c393110ff6236c42088d104ca06b402d805d06d6190436793f10f0e1ee413f82cd08222fec30285890d491ee602e91c9275207f45fd86050a0e1a8c2c4c7b70fa10dae1158fa9295e016a109c1932ab906b602d81ad04560104018809301ee4ea413f8fa726221fec46d82130c821b3c02e8bfb0c0a4bba109c041006208ac0d6805b012603dc7d393110ff220949d4907b0816069428a805d04260dac7bf84ab091215a40e5813b030e07a420c8f930332213c2b88a7086d701040d6805b012603dc8e7421380ba42b472e405b84563e846c3804104ca016c24a87dd0bd617b401893110fee))))) (q (q (q (ReplayFast.packedGroup 6 0xde401886cb0dca4f0404a87f30fee1fd480387eb11322c8c6eb8dd31cb63f8c28593d0a783067c12f843726560de49e093c39bb2060408d8f4aa7831b2c0cf825f086e4cac1bc80311646226444d88730fd611740c0810d2562327c08d8e18a2530de4775411b8b1e067c08d47a1920e240208dc37b023605d43d087b3003e040c894825a9dff33bc67680311132226c3fa88730fd6116c04a845d1dfe05e408685470d56534c5f78f0d007a46ac255848b0c224f02767d19f2465381e2868e0697ff13e45ff42e583523b3a16dc2e505b6095a233c031012e1fd444c87f310f6401c5798466884f00c404b87f710ea117c2f48245084d175e803887b15e5086e10d85d70bdd4d2610a825c822712ac089429ba83a0a6a997c17910594c862578488a5bf2f2c2f494f2a5a33c4ca7952cb83b2078c9b152bd89563c32930c7970e5548c637884f124f943ee59186cb21f546be95884ff287202aa8d0c7b509e21a3287dd417265e474a877c64f2a7d3c4e36586e525123c4a808d00723a532ee3da867a95e716642da932685370d1c14d82f908061b123eec5e920210de61bc87dd0bd22bca5b9ccd5201a356a579d0fb000d0a6e14d8b7286f3001c122825f06f2033c14a8cba86f3048c1bc8267000e091432d845721de3e4c07486fd09822bca877c2671ea643bc9a54379800e0de43ee911d8bd243ee12290118df653ca213d2ef07731b2ca794379800e0ee402880cf04be048c96f829509b202ec996825704b200541bc81cb024a46ba178c293084e0bc2628c75b0c750ee600383b901d2196c22b86fd09820914579cdc515de19ac57948458872211261dc1a504fe02ba5b9c29f068d0ee680880071876001c122825f024643bc0c38bcb0cda19a426183b91f5243ec5b98f2303322a0a1dcc6e528da195414b8c51077209625b9d0ef0892061c4808547179619a433190a70fe6358c6b3825f0246023428588510b0243ec7918199279a0deca668b7302ea1ecc16f801f02061f6a87dc50b0d2211240aa9574a1df061c8774c3b9dd2061c8538bcb0fea19a444c92891875404612f81231eb23b4c877817903023c542c790c906f606940ba801f22ee09547ae827f202143be018809517961fd4334889916450bd6372829705e94046366932098773ba4776942318334ee47734ab183324f0a53cc50d14f1093e0c68e20800f001c12783d781ae14da127c24f07ae0c3c60c8dfd061e00c404d87f3000e4b2c28d8e3315623096286888c98330c3c09190ee849f0c3c12743d7861e001c091803104be099c70e8c7918ea38bc6fe86fd21de02545e587fb0fe619a433688db200e43ec25e8b7318a20f1412c86551c72142c0d58b7318a230641eb83d105160a346128c3b1fda0d2c80850fb8a3609fc14b8e390c82142c353900d203a18147198ab1007a143424550ef830e3872869cfeb0c7914de25e91f687631e1c1d8430f800e0c3c29b4911852e437a29bc031012e1fdc3f594250a8e1f742f484bd12210c3e003825f061e144406b82950a6e006c12b84d30a631bf425e85309c0f129c296430f8dfa0c3c703803f2555381e9558045097a53b47734a71897a29c253cc4a726a520c643985cd821a1172187c25f0246346c68f86fd061e3b4c06b8511052a0bd4aaa80bf00b23faa187c1230dfa347468c82b30062139425e9353226213dc26b8f5d266e242488e42fb812e1fd444c87f3200e13fc98691e903ba119a0b0c29721dd016e0c3809a800f058471a8a790062173404b87f70fd6058417d8295000e08bc11f824322ea434c8e48fa0800f058401885cd012e0bec15980071f52016c40d400794f2058415980310b9a025c3fb87eb1ac235947038f93101e1fcc3ee85eb0bda1124320818b011a141c42886470b0622b4418813b2556001c0398043061e08d2703c2fb052a09a470345cd94f2058417d90fb045e08fc121829521a647242e650d39ace358c04681a522de3c8c0be858721a543ee17d816104ce3e4c12f82951c0d411643d87f29c0f1bec7034f0b8df618d253cc16102463d62262c295239105860b08031098a43ea0b0c161049d14ee81b91d4849f048c70e416182c200c404b824f0a7600c40b0809705661a9453c81231ead2ede37d863c898b00c485387f70fea21d444c845f0cd24ffa0b0c2fb052a099c17d82b30a763c2c96884c51f4a05847c844c589f201148228a79176e2a948f8866903c6165a0b0c25f0caa45dca70825900363c841b68ff902fa06945e591f10cd21fcc3fa90051132058426285229e17099c12f812305663d5c7a98f0b14f23d748f8865529c2060478a4f0b808a00c436694a911da2264930889a9c0f10e4179453b85f614ec41dc24f214d14ee23980a902460acc018808d0892346468e902d1eba13f49a494a91132227c44b889b0fea21cc46d87eb23e2117c22e85ed0bd614ec8d080431076191c456483b8d9a13f432088c310764fec90e86a307f20a3a17dc2fb1c6a55c417dc2fb1c0e3c2c09184ff212e44fe2e78e1c9e17048c018826704be38747178f0b1c72195481694e11c664ae47064f0b8d9a4ab459142fb806202342248e0709fe00fc17d93b121ae4bbc84b87f30ffa1974803856b11290bee70382fb0126048c077826704be13fc09180310df644fc17a8439045e3d4c96e813503aa) (q (ReplayFast.packedGroup 6 0x50e62498378a86f22dc2f8542f8bd218141178f0aa5a3151c8954007a3a2001a61dc10318753dae7b587f697ff00a4037915d23092b9e37a93fa8b2b226444d87f510e61fac8f885952729001e06792d1000e3d6471a928d1d35001e0678493000e37a45738e84800f033c5ff8493000e50bc9468e36a85f124c378928d18ee31ec0c38bcb0bd24fea5ffc493019e001c70e8f5b0de2124c3d48bff04be086aa11c6fb108914f602284930a794fee3d484f12a7a4db434253d38d9621129e6c5e92a794f0e25b8636a783125c957c045255d4ede2aa86f50f5246c4a9e93558b165352968d2d1266f12dc34880cf0aaa4cda455c1a925c2161c45553378df615fc2ba812902a60cb41b391d4a65f0db4457532b8b9e1a4a98dc6fb0fad4c363fd88d129ae49b296fc4b729394b460678e311f363d5474b92bd892e4d52957c6cd22ae4d5c94451f38f9a47cc319528d892a4d52939c26d29ed496e13694f4a463151c8d7c58f236144a6302822f0c7543c625e94cea02b1bec8784b2186b608d214cc58f03322c82147c7450635016e017805a819f033c14c828f1aad207e40f92e0819f033c028901485330a6402891292353113c01b90baa2530a3c6a9511d837602f426b8176915f09b4a9846938b0e06a40be808d0a0e06c404a800d0fe61fd44479537113217243499400903f559440f88aea2031364266928c9b3b4ba40414299a2f2367437d80cf00a2405412284c3011205440a491a909b2196c14c4f1984ce3e3a6cec0cf00a24054147925b1f391b1e0178e96885f2034936428f9b3a10bc14786c723a23a7a217d1792a1247441478e9b085e3c640678051208f09148234f19851e009c74286cd288e2264439911d08bd10be92d828f1d390a6678c92e9053210bc05d4ca99952329c1a35059852a49ca455c8191156172280bc50728253dae43a84629e7351040444f1980a2033c14e80bb08020be2724c4bf299d34fe14a931a96af34ec69f83468cf700c43fa8873012a117c22e81790cf52d4e82a83dc8fa71ea43e94b3f824a072a147c4c3051d20e63da9118851f45e414a84571b3a0de40678051017e136405d8245011205240a890170d8e019415980a924b6549c6eb825d1c920c4c82c924b080e0d1c0e5821902ce2d5c5bb8b53167e0d341fc828f107208ea789d2e9045e0222788c7ad22313bfe0ac8ab29c931d6c387871b286d375e13482569b3b0a54067849124b645e422b8051017e02ec26c86fb085d366e9e98096885f09140448149202e0be4217825d29e6072c0b38b5b090134f60c681811c2134e601f91569877153c2a24b4b852650ea0abc157001d2cd622f845d0cf717a42a3867a9507064c0dc47dd89f24eda1dcc2170c3904261dc8031012e1fdc43a845f0bd248c408444278f5254f2127c187049d0ee6084825f29f1086e27886872aa64cbc2d3410982122404084821b048a0de454183b9084e3df40c387dd17950ee61bc8fa70212086c5418b35048a0de40188b4b0fee1fd443a889908be2c8c2f483b89697429c22d8f6a966b042410d8a83048a2d2c96f821b09fe097c1bc8179030e060478c8c3b166a21c261dc58f04be30ec3f993cd255d30ee27f825f166b401c59a4b4b89fe097c1bc80310d962c8c44c88970fea401c853809502f2060478c8b358b1e432461d8b2186f650ba541d1790211086e1bc821b1e22240637e88e581d2440210dc37922f23b740c38245214e1fd45e588990bd24b42084c3790212239410d8e29214e1fcc3fa90071132526472d86fd14f24aec72b421b821223941bc803108920234159803f1506240498690d7284a1fcc3fb87eb10ea01c422f83590e7a086a480c6fd007e0de4018844905664aac69c8d3d097a4d4c48084f7006205e48d794b695070de41598d9b007e0de4018844905664aac7be890109fe00fc9558d3d1a7200c48d78181031a117478c8f6b021a4fec9b148e586f2382476e92ab008a429c78687f51132526478887a18dfa29e2084d07902121e841bc8031089202341598097284a1fcc3fb87eb10ea117c39e8a8311ca396a541c031012e1fdc43a845f0bd250942a381d306f20acc2338d9b1cae12ac6ce8a83032623bc70c4a8396962a0c17382d505c62c845a98b35167d36760bc818d0b4a1eb47244d9b8062025ca1287f710ea117c39e87eb0fe6112404688e5a61a00fc6cd94168437086c08347a182120de47048f111dfe3c4c01880970fee1fac43a845f0bd21e84a69807311ca3c323d0d4250a8e04dc2bf8bff2579042689483790062112415987a10212396c7c9818d12032f2c6ce890082130de40188449056604245e589011c6e367604a87f70fd61fcc39e808d007e4b749588d9b9bae041a084c37902120634724410989fe097c1bc80310302063479c8d9b1b3a163c8d7810908b946be4399336821300fc0bc8031089202342a3810d0212168c9588aab09a61fa413f800f0422095a6e9c44323a91e862248dd30f41375e09f821a9ba7067c12f843726560de49e18dd3033e097c21b932b06f2375c27f819f086e097c1bc8031030246bc22e810d27824d8c68a93fb834a43228d7c03f10e221e480387f1235d4f0601f8437265600c4224808d021a0424958936315561fa40d2827f001e08241798211028e532c7f54dd7993e046c0c08e189ba7) (ReplayFast.packedGroup 6 0xacc19a832b088a146c1398d4d1a36354c6b48419093201043698cd5162e2b849cb86e1051235ba617c6830c0530ae1ce8bb895cb03fc159851b01ea2b3e1ed80ff05664bc428d80411aa51a7624b869c95870cdc19a8309060e095412d8655056122765618acf07262b9240ed34722810f6e184830727b103fe40e80ff1a3622741ed471d889e00e485d43db99aa0f6c38e90a6984722649e788968e3b308c1ed817d2125075604984ff0a360194014849701de075438e8521259647c2611ccf7183b0cd419c81cf161f0c1c18586ac961b1c5c30143db961a0f6c56384f3161e1f9c60e92f318d93076563803f0276455c5f78491292e341a587cac709fe401c0d78b0e962313cc9794b0fa64e47a46858b0718d92c361ed833506720c1c1858ca70b1e073c0bb4b07806a2b6a1edc335067205540e38cb109e60f6c58392f319392c1e97c84c7092212642a3912b1b6d0f6e27983db034e2c1c979832b0672054c60e8a72960f05ec0d3832b0672036c0a980db060e0c14583809f184631dc09d8b11161a0e3c5874c2381b60c241838c81243e095409d8da105be1b345894b07960e307609d8c7687b70c24183830527be068413a83db05ba09525fac89727ed2446184830712212db60578affa00e562244ec777103920560d78ca482df0cd419c83070616073c0b7477786120c1c13693d68e3b00a427f87f30fee1fd480387eb113243ea234c33506720c1c18581cf11de1ab467a40ff903a03fc23491d1195511a60678c7308d2349c24c830906f21dda234d1d1019e31cc6558469007a0174697849709f2205487691f10d961fcc3fb887b0fd612dc23d9129219511a6655844f019e31cc195830906720c2c0128153102a47c43f987f710f61fac38e8d2f09f2125c47694d1279245d436586050aba08bc25b93c308d215da38ec0cf0a2a12845b7871d09151dde82c8d3a8e3b1c9c394871d06721dda40ac17903022fac67a47d3a00219d23b9c5c9190e125c6d345c9893220520d8c4f124f503fe40e851b066a0ce444e81cb01fe03248f2907b036206a468b80071a1506c683d8bf5019e0cac19c8153027629ca07fc3350672072c2e784fb019e146c184830b184603fc0d88bf5183a114402e8027004906c6184830715fd03fe28d8309060e03f45b6851b0e460cd483d91b523920a8416e87c319960c3c3e98cc681fb161c0d485cf09f600a434981b102fa003407f80fd23e21fcc3fc87f5200a223ca858825113254ccab285c90ee607b4a4c83e90f76125c453c913114e158a611c0cf194e31b409d818715c6124424b84991a16341c28a805d09161554a0292df0c0a345c6c38d12983b173c650869318c52fd60678ca1000e323a44ec89d10392fc615085170c921b7c3614b6d9982001c6658aff8542437a44ec0cf06560ce4183830b0b1e2fac0a9817702f2065c0cc81a5113a124457f81790b9e00bc04a87f9104a07ac0f6813b08223204615859d0afd2bfe24880cf0a36318c24b8499198232f4a02855519964b7c1878cc6913b173c27d8ae318c604ec0f58825113a5262571c02f185d2b6e184830b08a2484a563c19717d5242e02891a8903b348440e890b0b9e2b1a568c73b29292b1e19a832b088a0e141828ac7039a2bfa485cd21103a2b6c4858d73060e0c142e78ad1158e2b8c3b5873b239622d2571c7ad1601242e6b98307060a2b3c56187ad15ca1dac39d878f121623dc58a8ae295b7348440e8b6d0b9e2b6a5b6cd21103a173c183830515a20e1c5634b5995a22b1c1c38ada903b2d6469085cf103a06845f58cfd02f62db25f5c58f2a5d2db66908335067233f40e581a9166120766908b590a3632dc5b684f11072207467e4b599a42173c5ac4b6d81e603dc5b0c041210235da5accd73066a0cac2228307060a535c5ac8c2318660e441c78b6d18722fd25acc307060a2d6460e839d07362d8461c8bf096b30c141c3838b07122fac5ac8c39813e09f2615c307060a310ca768c39070e30aaa76c307060a0e341cf8c1c98870c1c1828c2318660e4c62154d79ae60cd41958445060e0c14a6b8c2318660e4c3d48c42a9af0c1c18294d7183a0e7c3d48c38a9af0c141c3838d0f5230aaa6ac16d239153362fd9284a997400493651f382fa47caa5cd4b71e310016002800b27e94cde24c8378a5b710448ea51fd904207aa8f9d00524ce003496d51b5a0f60b7c8e44d878d9a4fdc44f88a1104e236c0f591fd24392b163a4872a861f4cdc18748f99fd6458a3bbc44f09d64dec2aa85ff27f2054c195916d0e561ddc2d0430f9b0e0c3c47c80cf1bd123e63668ac4861f361c36684fd0c82001c8da830f1d66429c0c387fb0fea234446d88990a46124437d88451f92099c47c86730bd21e1c8f9430f819e12641878e98a36b52e474b813b00ba145436684fd0c82429c0c387fb0ff21fd446d88251132148c248848b0c0a4874351827f0f6e47240d281e9082246d2a5cc02d09321b3427e8523113221cc44d87eb027601cc117845f0bd212ac5db4d87800e3e840678e351b0e3a6aa5bc295293b09a414c4d87819e00ec228805d21763e6c02e8515019e112418784911b0e122c30b805d0a2a553c3488569293a141c8b79574a93b0cb437d853aa8db159461d516fa2de0d1c14e80c2a88f1b2c29d543b80521a92618c5fb1861))) (q (ReplayFast.packedGroup 6 0x54be302822f2a1312dc31d54f9a1861e1c98dc443263553de99b8040a9eb12ac35c544b8a2e512a9b8d0cd22e24dc2a76c2730c9e028c270801502da096a7f4c4f9092e3fa2a70d013211e447aa51c03929454fc632093f0a4af0a2492b50b5882242d2a6bc50f20dd52d6286906ea8ab0de42488324a89b12cc19251f589c647d2a25d0ad0caa0aac00d801d09c203049f6c16d21bd4f6627294b4a633142c98c5143a28620129ebc4b1292d4a9e28892a6a79f0374a0a53c380be040424481312081129e28684a711194d4613494e0a3ef039c26091f6956f09947d14aaf95662adc3338aae96c72e1c5b153478c8248629a1d2631f394c26202825aa597102c15852c78816544a944c88911f93dae0188f6b0135498e1328f84a47300c491c8462a4bb513480e5215834a4d0a909c451032e163ca3684e1278a4c242f1848aa3eb12c42974e4981a239228f6c26f214141f6017926320fa548a8c1c0c72305208e0c38823214d47960629414a38f474402041078056041a8dac17902761b028d4c04101e145d630292a0a25709ec0b149098fe6401c9048908a23b0684a2550fb8922525a872c0a3002a48ca58cc27b0f562c62870c6d109fa1492865c029013542f6067810890970c444258238a1273e141308f8e824f049409380bc9fdf192c2f34ddf817e102c05e4dbd8ee20dc26d0c4f10f522c6217dc18504c2026a0eac029092e075412f82fa9b1f037c9ef41058a8604b40824d2f832e464a550c26b271d2a7e01f92c6953b2a8454f82bd153932de02d8dae98674d44a684b1799aa016c1148123122230cc1848307061613fc5918899112e1fd48038d53162e4e5c055827f034a549c12a84df04be09a40bb80991a9a061467b4b17807a46a458b4c3384521b346b74adb80ba1454245415f9032057a114cc330452354a2e4c4ff23a508a66b487771ad208a42e48c7706560cdc12486cb196e12ac56d86d10c76184c6b74adb89561b2c016849915b618f265bcc77005a1264195833704921b2c3938cb70c3a363c31a8adb8bd2117c43c87fd15b634ba6c7c6d11add361e3da86aa996f192463b802d09321b2c27887a90d0a17a422f88790ffa2b6c65b4d7d913e4a22639c16f18cd2b6e67a80968b9308a40198d6918662b6c63985c907b63204658825f2a8a305c27e8dcc9997066c9d74c7387b6332c6394cfd89321b9c9ad9208999700ec56b4adb845235a46198adb196f0f6c6584adb8062024c3248cf50076025c3f990070db62b6caa284910ee61264a02925d23da319c01e921495b713fc27c8d5b19aa2b5e184830b08a25152114cd6915ae0044013822915b52dce04b87f710ea551422f85e90d9650942a3842695b733541ed8c732772329c665827f1b4108a61ed805b019a2bb41148cb119ea025c3fd884100b60334576872906722b6c0a684c3011208bc89294af2752345c13f86d105952b6e67a805b0e520ce456d8491029a2dcc28a912495b7016ca12854715b62dce7f790e095b7135c8d8422980b603343938723066e0cd465b8cfd19ea3f9c0d284c321c241ec28b8d7d1b1e1f0c30e84930452305a56bcd6907b6016c5b98ad700b6329467a8adb19ca124c6c34c73866e0cd46394b739ad2329c0548d6907b6332c56d827f16e536860548b739a9a32c45b9900908b5361ea128d778a8e48126b9d17900b534ee067804097d7064c5f54d2f87b632da690c4ed1a41349e3f987f710f61fac23c806f096e157409b857c9a4317f4251846e99a309fc665c64f2a4d2ff613f8bfc98e7193c1589526986752946b44aed860e0c2c88e4469867215b2114caed0d2e2bd207fc25f052a095202dcc731ad203fc1598c730a36016c02082291216354a114c0ff045209942348acfa38e2262234c0ff0da64ffc56780ff0566146c07b822904ca1b4c02d849108d2114402e93a90a2a122c85d827f0c0a009c04b87fb11b648740b78d6e88d303fc369846901fe4e6463b4469a80234ba114cacf196105be184830723e9016e56780ff06120c1c02d827f02de329414490df199505be63980ff04523344676826508d222643fa809927ce05e40b78cce88d303fc639822919da1b4ca008cd08453016c13f80ff06120c1c619405b98e62b3c07f82b31586097c2348cc71a7633b427f8d210da2377c11488010fea016a114cced0452474c9dc8c9c96db226444b87f5200e23a2234cd2719a22db407f82b31586097c2344d2781fe0acc561825f0da62db466a8d2189fe348447480af0ff61fd44208899059a077c2924d219002201c80387f51082225c04c82cd03ca14925b6c0ff0da62b3c6558ca509fe20545b64d1b8f861f32689c5171ff243940604bcb80622f2c04b817927d9342e27685fd0d0933d612f8c8098e731cc653c27119030c2418393d698e703fc15986ed066a0cac222937698871bb43eb4ae593ee0e1c5054acf87b62b3c58392f101fe0acc6218d271b6e369c36984f915ca337c56181af009609bc0558d95100e21048a08309060e09fc14490df1b792b96693803505660cd41958051018a42f485d80a304de2b92621c0ff0566146c0208cd501fe2b3c5838d5b0926012c18483071ad21b4c9cb827f18670a2486f8d6e95cb11146ca8419125d2b3e572826f159d2b965728acf81fe0acc5678ac295cb03fc9788ae518ee) (q (ReplayFast.packedGroup 6 0x2ce41c38b3a977b37540bc819d17790f7e5a285b70dc21bb46ed8dd50c821b2c69a84191f260f7c0bc81a1177b331401790b887bf3e4c2088307060a0f7a5a2c5b708221e1c37087718e460cd43e187d08b6f16dc3b88307060a2d145dd8bc717aa2ed658a88f511522b425a2c307060a1f245a28bb917822f145c4c76b0e5e2e225a2c3070e762d145e68be50ed62e26a15878e968b1cec58a88f511522b445e887670f1d1dc67c98307060a2e2421d87c90f9634d45f38bcf17862ed45f1877107ea0f3458a8b4511e605eca3e4b899f261eb45eb45b78dda37543708b891bb62e344ce8bd713361f145e98bd90b5e16dc9c04b8d870a0cd41958307060a1f243e5844517ce2f3c5e18bdd07222d140fb85bb17192e261c2833506560c1c182878b2bde1f2422281d3177a0e4c1d58bd117922cec0fb85bb17112ef65de8bc10e131c243af55ef860e0c145dd8393178d57b61838305071a0e7c5dc55eba62200c46a955e989ca12fc29755e59a76242c6d74b8fa00e2e3a56acc87197a36bc6d384970052305a565cacb070e2b526f0cd3b121632f25b5c7fb210a23442a38de10ced11be431801109462dac269865308da11bc29f91a48f2b1264016803f09fe19a4291939726ae50b444b821d06b2401caf28794abcf4e5c9ab9429112e08741ac9007046a5796055882f07ef0fdc08e905aabc712649ab4597807e165aaf0c20502a5577e37e9138a04f1bdca839026abbb061c9b950858062421423155db899e169aaecc78521fd520e22784cf0d16180a833d48306b6419aaebc66b28df51bc1d355d58e661d7a9b1c4ff09324d8aae9c0f71a7603caae8c49506f1228e3478709916217422a6c8fb11ea22dc45185f10e121532ae7c06502a54d5e27f9356ab9b01047dc4ffd9ffa18f2ae5c03502c53ff67fe8632879751041e483cb0c321692854c035215101de07980770185132e28484caaaa30d0caa855478932551a1f9c941124e0aec490437387e60dcaae4c3992929259e4b38024a77b014405d50618d364ef278bc35b0f2939e67c98e45092e3f225bfc01f04b92bee2c785a095f313d43424a9b80fa18e2549caf915f62a6c2d98a9295f716d42dd8afa83f707ec20081ca96f7062c0c28f1696f3133c26d85a296070874590835b0e6639e257ccb0315f2170c54a4b378eb21f32356c6ad03452cc6590872f20c21d7a597cb2f16622de42e18b7e966316ec2da8b7a965f2cc459785b3166d571eae28fbb0d9a3edaae2c6d30d9e3f627e5cfcb04c60994756542ba85636f2965c22501664b2aa91c369213a01f4a2152d189224b42571d52315c5570e0a6931eab83161c83e55bf8afa15b429f857eaa87126409d802d2a8547f60d3879323f956f62498c20ab77144483755b980964afe95f90a6809311240244ae3892e2b8aadbc58f253d56d62a385e9084d56ce26b906ea56700c4949d2932565565e2849596ab63151c2bc52e98b1e4ba294ac02d252a435a93cc04b0a0a49e2ad7c0d70a22409a90fc015243d518601a80c5014545c60d79318824f145c0289171010602146ef812728c1506e27f887110ea401c43d889b264e506c2cc513b852e44eaa79c6ed29e556b63768688a9b7139ca6d55ab844a0ac2814c517205156a63d485a4a6e7532c04c530189a64dca930c735162a4c0447a46898d124a443d185fb0d0d1a26344868b0bf617d493047838f0648ca98ac7110e3e180a974c4510a1a1382963c33b065a0922893d32726b61f72801c0c526293fa60be8fe88dc71b8c53c46938b9e00c43494bf5a7ea2fd27f4c7930fe62f82610c04b2b49244e42c8dbc900b22f480191d8885f10bc9fb47a7808a3fa23b6c06f224e1fa2024c1a709fe03ec0bd85cf25c21e4ca0988ab28121e9c410876d07f21a7c40281eb277a4acc09e804912252d9e27f8033012a2d9c5714c0d8dde51925b3c5d70fe52d7e00f817696ab0224042805525d11e5610e82b504691e4638f87210ada0d0430e442186c251fa1d6c225258d0e9e3c887010f290c76212831d08410e561ca838f07520e9c5b34395872a2d541d68c20872b0e5c1ca8b5e98131444296411582760452602c3810fb52e768328b14972b2e546028b970b8630325cacc09172a16cc5ce4c098b6a16ec60455a5a9324d6c95954ed89ea53b2ad0c03904e64a9481a819d01e9567e57f92b2ab3b03148c351238352448a94fc4f1253d2b461c98ad0a62b2b5c98a559b83a6001a178c26905e1463e25e857e8b97112c2e542a5854a463aa98c1f72b514f1600e93c4a147142c851546d819654c26dec3f51b792c6627a8b189877162c61d45918b2251b25fdc05d17f555e60089578a6a319549a8548386b6520a2edc1250bb534d602d8d349bab08a46ea40ad8a0a02b2900c5ed2401565e0d7813b26c556360d79476ab1306ec069907aab0300e497b557da47615fa693cd2723e155de24c949895e7200443e8af2a6bb13fc01f935d1549550e27f81af26c549e636286bf04fe181493c51ef84fe47baa91c4970a02161ca91907d0fe616d4aa1557581c614da891d2e10b9e05ec09d9122a4e31104938521d8d9a48723f7c44b0fdd119e2498466aae300c42498c16a99b53349fd5199a06e4662ab7c4c30c7555562fa94ccaa7f09cc346553da4ca48d2a98c0c900814d5e29193572561) (ReplayFast.packedGroup 6 0x17a420d4bc5a1be375c8aa4bc3a7c602f25e0c08f29552ef6397947283af075c9d1407780ee03da5ddc1e523964e925dcc35703ca4e6c1254bb3881648aa5d8c40b2b310c4639d839f06212ebe0f3841e97170f1ca204b5783fe548a099c13317152c3e1e2933495b306849d74ad7802605c2254c50d095214b2042c08500aa014c56c4085810602141208144933709544cd499d8bd24212184c495021109561848d47133a0952548c495264526766a3806720d2351c1eb84bd133a0c246a38337066a0cac19c8ad70a1a073c3bb8dc919da2d5c24a81af02122a440718cc695af019c879499d86121c746a3877719391c9e252848a861326746a3830901c62b5a184c727133a019c1848307262e43ca56bc067227126be17387d68e4f03fc39387170cb6180c6a389af05c629c44ce4ad58c82142c44a49af933a351c0339455196126766b18d4700b6048c658805b232a351a38ecd4706120c1c38e826b15a91c766a3877713361c746ea899d02462c3a4cec71d198a35cc6a3499b81fe354a38ecd4700ce2392185c0e9201503fe84080fe84ab1ddc6ea40ff81fe351c033881504aa019c27184b30e520ce42969083232d0956195833902a503fe6a389af06120c1c07f8d470e3a2b5c4d782550452016c63b80970ff6236c4cd8d5b092e0c2c3528cf71ade06ec8ef499b80b6034c114805d0a2a4ea425190cd091609fc6b785cb8c0a4872185c05b012e1fcc1848307052a09748df863f0b96356a12ac71d01260c241838c9700521ddc488829504aa37546ed825f012e266c4ce87f30616343c1848307052a46fc12e8dc30c7e172a4d7cb0f17d626ba58bd009153d26be6a38b0f0e3a2ebc4d7818119ed26be6a3871d15ae02543f98acd162e2ec40498229135e08a497b937b002217a443193731a2e20146784b179a8e1c7458b8c77092e356a5d8cc670f2631b25d7cce91a1e325c402871c971b067c8434b0f80b6358a56bc02918ed2056075944c861706ec8ff83070616552238ecb8d0e3a33142588b8d0e3a33142718067066e0cd41958339175e329456b80e901d6318c65581cf27d220545878801195220648444baf81ae408256bcb8d0e3a331403383248e3b474456b871d09de0cdc19c92f300c52b5e01c8b0715ae40fc80d8c9719d234d45638d0f098f4be496884c6973b4bdc5c7c011260d2e3602d8067066a24446e94b8982f2421a5b0c4a918492d1602592b2967b00fc5c74b3b89ce44c259cc51121e52bb625985fd0c6d019e37d8d4700ce097c6408aed0df6019c12f8b3904c632c46a68ac30df201046b18d5300b6066c8504b398df23752576c06704ca33d46b44ad5a6b24bca4d7ccb104ce35323b3c7672569267606480d313370c3c69a490b819240d242dd03b21ad1d9e4688d7c80cf1bec03343dfa1ae400480940678df2019a1edc2890a164972033c3db07be36043708ddb00ce08bc3658ce90512142c92e82cb000200fc025883f192e370c3fa8b07012e33121edc3df00ce08bc365833706560f6c12445b7a30a457441543db9b02579466882cb107e1fd48c283db19890fd6015849928590f7e19b806706561b84313862d0c62092419b833507be08a46b7864109fa016c2db87671a8e32c41fa82288ecf196c5b0804100a2033456d8de12bd6369c57687f30896542c68345b7a312016a1efc90b09720ac4269952680cf1b846a38d6300ce35bc02d83df019a570a002c4fd1196224400243df84520f7c65883f5a30a1fec3f988db19aa0fc627e8005a00e0a248519025015e170400243df80b60364ae140678dc2358c6a383df0d960fc463b8d6f00ce0fd447540678452019ca5483f5912e401c9048cd480cf08a424c806719aa40941448801100e423446d926d256a487439b93fd0baa230c44985f087e31b846b182290cb6351c36580411ade0fd41f88c7719624c348f343f580b6460c6a943f18452190427e865b0082321c01580a900b61d9c56a91e70d4a145402e87fb0fea124446d889915b64fdc30286a3243a16bc2dd827f20fa49bc68343df87be360402d83f1159a3e0a1f8c3df070a0fd44ce8d810452196c4cd805a87bf1b8436583df07e2216c2db499d860e0c145d88baf070e0e4c5c68bb290b735bc0bc822900b6190442d819d1961266e0ce827c90b708a404c87fb11a2210433995ed05a11d9e6528041197916de6a68acd00b50fc611486e107ea0fc43208d6e87eb0c1c1828bc9167a2e341fa839307322ce21fac307060a2ee41d58b3a87e30c1c18285b707e22f1c5dc87c90f962f445e68bcf0ece1cd4a388b1487e316dc11486cb135e216c4cd8b8907e20fd4164883f211a19cc5da8bd50f922f924cdc6cb0f0e1f2c3e28673133a266c5a28bd8971316dc4d7885b171241245eb4b898f9236f48248be690b7216c42e88f7121a2c545ea87cb15a22f8a4d7c30517761f243e58bc517822e245e145b780b6074c18383050b6e2ee41f48bc106ae26b620f877190d223dc3b145b780b6074c11486cb069616dc1f4841f10d2219447b8859162a1dc43c387c50ce626b44d78be5168b232ca9b93ac8ee341245f145b78dc21044183805b03a61dc41a587c517390f7e37086cb1bb61bb46ea86410b6e2d141ef8bbd17922b347c94b9d97a22f345ce93a497930c1c1828bc9071630aa5e4c307060a)))) (q (q (ReplayFast.packedGroup 6 0x12e402086ae9a13133426b946a8d5f1abc7ca8d058f5a10ec0a684c30afa41ac3e8840f290d1abe01786d304ca4c44ab887fb0fe6236c79093b91d8a0fc479344b996ba14d40c381811e2a00bc0c6817909724c443f99007029a130c840857d0afe3cd429f87ad087641ac3578c6f826215b225cc2291f2a345425c8f408d5f0534256906b041e06940668ecb26323d0c28987d728621abc3e84c6da62242449f94b5d83023c6a25cc4eb006e12ec25c846d0bee17fc2a9916d0f36169a325d5c3037f06fca624535830e060478a818d02f214d432590811e69192e0bc818d0302061c78a85350f6a42041388d090cb608a427885a724ca546229ac65b045200bc3258f8316ba124424985351e5926762a3899c8c97192c682865b045213c40a684c324ca31b479b93bb0f522cb2636c02f09f2124c8ac9425239e097c36892351e4d192e32d822909e200bc3da84c316ba169c24984d709b614d46868d028a6b13c43da85a709ae121c67f40d587ca061c0c08f15005e05e4272864b0a6a3ca46368d3d18de34d47f780d5262237e43fd87f311b6409c70d850f0ca23bbc248852b094a47ec70a50278c821b3c14488d30a161a9c2f491749fdf13949948e15097a514c8828df90a1e4c4492b8e1a9e53039c0a684bf23b639241078401290e15f229ac64b09ca061c0c08f1507ca06340bc899b1e52039c7f78f831a02053425f8d3501124f5429a83250c4e18b42f34fef824642048688f349e53383c07581231e52384a78ed0070c82214400590248c97061c0c08f1523ee13940c083e502f231b469e8c6f1c321ed469a86ef24ca192c3424c0d89ae4eaa1f2c18703023c546068f1d07c93ca684384d723e93c769ec8ec487cb0f940c08f22981b0f940c08c0d1e4535ce27887b51a6a169c22a84d71a0534d659695590a9e1e6a235c46b19f31d742ba4c0d82f206340c0802f030e303478a4cf78c9e09c4a324c0d9e3a33dc78f8c0d1e3603ac13481231e4a1ed48134c0d89ca303479284bd19f130363278271181933e601f93110fe6401c89890251e4d33de67c8cf71a0d121e3ae875b090d345e9aa95189a0709c4327902b209246823cad311201240921f2c181005e06340bc83e51a6a340c7ca8d731e6a126468b93371d921e547944d03830206341f281791a063414737d2650dda4d7a69acd731e6a39bc7ca86cb1a06341469a929e9cdf4cdc3698f289a6b499469a8e6f26fd35ce6818d051a0f421c2c5858d08d50f960c381811e2a0f942aa88cc99f71b4c114446ba34a4dea21ec4eb0b1616348d2846b0ab633ea1f2c18703023c54017817907ca10f42488499092e341c6848f2b1e7a33fc7a093110ff61fcc46d90070f5a1b4c27d843b21823d0c3e892090c821edc76586a30c0a2fea67dc4d709be45b43088cfb0bcd33fe27887b524ca2cb42d3861109ae3fbc67dc01b091510f60c381811e2a00bc0bc843d1e3e2d763da84f10d56169c2a384df1bb61b2c27d91ce95ef226412f867a8f2b0994977443d87ca146c0328093030200bc0c38f15087a03c40bc8b5d15ee33fc67d8f2b1e623b1c27f919d10e61e5422f4af7805e06041328f411da233c49ca810d26ae0adc57b4b5d8a360194049843d01e2025c3fa8d731d8910f628d80411e562d747a043e5830e060478a802f02f20acc4cd82690f5a10dc3eb83e52a0a1b2c21e86e51e3e0de47a784fd240e1aaa21ec4370932125c6848f3d0d56155c21e86190632426c104506986620cb40e750498b16135caaa502189ba133c13d90210d1540f626784d520dd40ee3cb87a321fd40863cf87b121fd406e9639166a01709cc32785170556528412c801b0046030c0b68cd09bc3031c6654ddf834232ea6edc0310f6a5194342825f252d229e10e82bb16412296251855308611c1e11186a120e515ae44c889710aa401c2b547038802073a380c21d057208d22b1c56311e61d843808703114e1eea2b1c90f114a1eec38385629b931d446e4905b1baf23cc3b14dc984621dc42114dbd87d64e726d3c0d3163606ec00c80ba9afb138c2354d7389fe4672263c4c7232a3d4a263c4f3098e35f478e44c7a3a23b8c6c08f931ae6036c717826b098d36060cb949a9ae7474477191951ea6360478e9415032e4c4c717903d0026009c09d8d731f1d36068ca8f5309e635f66be92f31c5d35f68e88d691dc5131e2638f8f027600ac6b48f1d032e51649c980131f2635ce82081a526c535a60bd9242898f00e448594591dc6131c78e4d5b8dca0914072919b0109234e13290131196234c80387fd204a00049884d4d84da44048154d3589f6126429186cb1a671ea410d825f284a56d45e54d178a3653dc7ca4cf1807e13fc01684992459334e767868a99a3193c27a84e086e71dac1b94cc786ca32ae112824882cb06cc8ec858702c932a692091d882bf057c4004ca584ae096410b837d2475321e1328f5b04c2097ca6e8f529903334caa78d328397377c0e54c77805a4844a0b4c67865a0ac230dc0610c36122a615c273294130963738c6129a12f9e63092d297cb03b429b4be389ce52d25eec4e720dd2f6627a82730c9e2f5e376928a97ab2dbc56d84510a2a18442b286ed29992f4e27a827328c12f4601f94170ffe40925e7c6cf28a12f3626080dd09d2407a5e4c4e329ad2f1e28891368837) (q (ReplayFast.packedGroup 6 0x4d0e4a0845508a224ec31986670c3a1a4436b5339a64225144a1872f0ebe23d445488fb11c623cc46082db12820acc3178629127624f433394910dae249c3488cc705a62494a44924b12550b6e26e802305b54cd622a84510646087410f92fb124e24f44a38ff10d224e9a990c94512421bec4a1872f05661f3497d8ea0a61b4c543e152fb88aa114410e821f124e3fcc49e52f988aa113c39687370e5e180c52d52e5824a1c0a522c5b514894b4e34c8a64a5a31a5c4ef52cf873e0e344f452cb87d20e3420e52c5932e0e7c4cf4115805604520eac1d303a945fe046917ea3f3100c8fc4faf805a3eba6cdc64d1b35377e0cf946a8e0309ec6ef435386a61c02576c6ef15d94a5e018845ea23b13cc88e47278a1a1c9a1b9c39906e5497616c92ca9a1b13b49b044b5896a343230dc5130c3531f638e8c7ca4af005492f40ad805202b2909c4a52425242601489088e9b091c3a6422b805e08aa91ac58b2a294806320920083ab02a40ea411b97d6046a8b1cc5122c545fe27c917e861f074c18746478a0e191a6a7c17b1a9d48b656395348fdb112c3f6522b808203d2908c4dd0046481e1738256926b24ec4998459126947d68fa8a34a3ff06cc78a51fb8046005c00e802112da080c49c51f989ba136c19f83fd2bb126164c58459130947d622c8a469473296422c8a38a39727c40888a34a35b035475681831cf546863a48602a337255c51c810f13ed465e33389c6a2f71374a5f431f899e005c18f5175a6863a5a8b3ca590cda29a28aec4dd004609c412d510f89ba136c229833f08060ff43c29070863f029c10180a2847b115422886b11fe108de11e831f046d414e00b801d20a543061148daea1730ff412e505f8eb21dd487f431186960c42819d0931d2d2ca65918b29112d375e014849721ae1fd40564dc980d6394a4b5c97108ea25aa6d3c6d12a892aae0148aaa9a47089c30e4cc7927a1a5c4a34cab818604dc99c4c55898603da629c3c504b5313e4f5839313fd0e5e9728a1287130e5c1c4838d13a10e5e4de8397143d0e3e62789bd071e27aa627c389070e26e2626cc4d13760ea45074c4d871e0e4c4e84c47899e005c05183cd01412b7e56f88ba987b467c87f4c35858226f2613c231046600b4678845f009613fc36993990fbe30cc9cb88970eaa22ec1429007119247e48f44c258da254b211ac3f7105e08d260dc4930a0a00c422e9425239e21c415b940a96cf124c5b34c018e7a08c443d889918492b8e06a8ae297b7053426193ee810308bc09b8080974b40249044b7f943e27ec1c38a0e96ef25944ff8399143d2d7e02b93209653401c8bd4b1f89d6155458f41b18b1e06c257ac64f06f609c45af825a90db140402581af01564b148874735a23e4d6c37345458022004c2b2854509ae1222385c455235914d65bf8174884b0a546d343db8d9e09941ed8289000240ca1eacde906f238da1dfc357281a419488043a187fe0b741b1c20521f90c9e20886cb058a2a72190c00525690bfe029938a85af0f2482f423985ae331a0ebc66b0586109443683a68287521447940698286300439a8c2700d20d8c3e8874507aa0c520a1c06918a61cd46138c4711fe415c61e8c4d06ae1f440a18363060a4e845bb81e503ae107c18e8ba507d60fa415f8c1b186a2f6c57a8535077e07e4691414387460e8462a93a116ed01a66298c4711fe415c61e8c4d06ae0c845ed8c4f00d2300415f870b1fea2e92034cc4f06422f6c6268c3d1652079c6298735184e311c47f905711fa1f8447d883506ae01a421183eb07d242e2034c3570566104c0348c1b15ea093461a82ff07162ddc04f82391b92050a11cc327023a08e45d28065016607d40764c4f86422f6c6268c3d1652079c6298c4711fe415c1ab841f063a0fac1f482bf2182306a190c735184e0d846268c3d1652079c6298c4711fe415c47e87e106ae0c841c283150e9615fa190c41f063a0c841f582b30286306c0328caa988f30f45abc3570ec51cd66298b1518a630f46268b570e6a0d5ca3a88f496af0d5c1c2839b073a0e7c1c38c0116ee315461a824d27ca306c5d28b1511fe415c7fa82b305722bd45ed8b571652043c2ce8c468e170e8c62a8389074230d45bb85b982ce101c587442187aa1082034c2b518020ae461e83c706be4a0c6278c4d056601a42228dd707962ca2034d48f11fa1f8447d88b711e60ae461e82bb0e622bd410e835b0ea2074c101820503fa2ddc5948ba507ee228c3bc870b0b7201a408691cf0be1375e3a8835907fa0ffc2008c3518362e9417f821d07ee375a89cc20121f944de1b282e1088944061f5841ca1a30d7c1e38444a18330d41268c00a17330d41268c1aa123087c11d50898aaa1692359c6b3013141f610181fd165d409e96780c2909703548138e8a8e7f1cfc425502782f639ea7f7c75504460fda42bc11d10ad07ee09281fa9e6f4824144850b25f53ca63ff94169b371bb43cb86849a2b0a94a634d0f8ed649825a3c393168d343601b915e9a0b2c3c12e4bb18eba15f25aec4d709a214ba357d049205114d61128bb0897309c434543e580624c420c0c4ff1b3503560c083e51c1a03540c381811e2a06340bc84b91f2614d46888d0f1ae6420479f80411a0912e625c8535830e06048bc8f14897303540c381811e2a06340bc853516ba) (ReplayFast.packedGroup 6 0x20c26d8023002e007401081fd0406260c4b3817106e645545004fe588a61144198856c989f28c44978a2f0e5e1f245168403070a10ec7f289512672313c47a89bf115219ac1d34fe5926e133c26d85710b4124de518892f145e1f2451684d5099e14b4201875901061154228893714523fcc4eb857d040a25044d082bb043a095483380651e2e03dc07a90fd2042010278bd211010524de49787c909aa133c2968403126e25042be4c4f8046005c00e802121a20f344f689478216259a4a0c08305d61374267807d040a43f407a80f7008209ec34549378c0a24bc3e4863a925f2894519892b146628942dd8c6f130524ae2d98a22925328bc4d089bf1e2e275c11e8638924f1a04051491f94762476517845914b50ece18287450e55020e1d9892f01061ea4041891d08aa114c3d28799189e24a4493838712560c1c2dc904b0e56247c4a3875d126d249e04187a50f5a113c493491d8106136c267844f123a168c3a187ad0f52313c494839d124f249c6ca8f9500ce09547f289411b3b1b4c7c94c53873626ea627c0830f321e943d6845508a60c14395833328fd2cc63a2905f0fa929ae33489f2928b167458a87610e6627ba49bc5c3126d250e22a844f0cfe180a49dc24d13b924e61ec8c529267098c7ad49278046008400b801d1272020c82f893a924b0ccc19f844492431d0c82f46a1a39625b21d9c0830046005c00e80210f8e24ca1ccc39925a629aa1ccc69b0d42297a041c08312422cc41cc89451b3a249c627892f057e249412689430e5e0eca627c3990046005c00e8021189d36760118017003a008415c892f189f1f24499c947126624e25c5c49517152cc64a280831242250c1ad8c4f0ec524ee4a389338b76247c2d98c6f126d0fce26e84cf25061a121ccc399010624844a287cd12864bec5984399810624844a28d9d010624cc1af84dd09b6133c4a083f3058224941e392830d0a24ec1268f9512560e6448e94670b4136766ce89450e76020c49989211282250c494948d058223d449288a923420ed4568892aa343020c49089431b3a251449491a112820b0449283f3049a24ac3b592610da63f947c951a19b3a020c4908941058224941f98929128a0e4c126892aa273010477c4d9d810624844a2894312522c54627c8f3121e4cd45984c478d9a3aaa5c5c4931c7d2dfe96289b296832f6c5bf4ac594ba27cc1cf8a16926724844a082c5125d12e625c866714b607344f944b993ee073453343ad939a0ea44fb41d7937207344e740838106196c26d84cf08aa113c0eb8603047f1d1c2d041d7928a0eb449d80828147115422791a081070eb426e84cf01461a140eb808306c24a0a041c933099e0eb426e80a30d1609344a2873b01060eca0ebc3ad09ba133c25c80a282bb115422983051589028e5c5838516820eb44a28083126609fc11f84dd099e113c011801708a2311c0518941125e2494161825b06f63efc7dc8ea91f863cc41b6804109f23bdc4a1815d06ae075a623cb8b070a020c4a28933049a24bc495876b06e2217448692f90f192e2e5c58f9501062514499823f099e005c1b08bdb049a028c9b089bd073e26e25c5cb411baa2e2a5edd2cf189d2e2e00e8933044a08fc12483ad01064d6400b87cf081a130c6ce43b3a64224ba041c933047e08e44a283ad09ba133c00b801d07661a14345862f1286020c5c5892917b60e141da92610ed624aa5edc3ff002e007404184db22724a7a1d9c36504720ffc00e83b3188e2f6c22243b3876609f41c283c7076a24a4495876b24c2250a1d9c4dd0046249412d9361076624a49af8942a6c32d8c74e535f875251bc58a53598eb21f3a5a0c3ad1fc924ee49d8667128124f602095c71f7124ce1d687cd075a24cc2018b41128924ce1d68945003a008c00b8021124e250449c8943127a1cbc4a084dd09aa1a4436186290c461d7c499893b11f6147433388e30da924f63978455089e1f0c3888d23127a1a643af88f311f6230447194911276180c317865b12664d0e28e86d49a4711542288d22968324bc4938941057a0fac26e84d512861cbc1ab93590d86089c31486230ec22d049a1535986ae1cbc925892b071a4dba9aac4dd004642e299cc35d0ec10d561ae835514391cee39d872f13f12f0e5e180be9dfb0894a754935943a0dc450643ad8c5a24d41b287c9075a251a383c44f08a23bec2498efc875b189c0338023002e0074010893d128624ec49c868f11e6230438385bb124e16cc48f83ad126d24d611f84cf002e1be437686e1126a028c49284dd089e008c8ba804125510dc63b583e9071a0dc2990c94312560d5c3b083e9071a050a8cbc357084621a447b87610e5e1cc452e4c6f88a611446374935925e2514376823f126a250a8b3c44f08a23e247c384931f0924d697c862d0c62189c26e8017003a0d5cab5876111f622dc49e893b125217541b085f1126a1d2c30c831501060eec12482252691331e52e8a1714b655ac4f942db85a627448cb89cc85a7459c335866914b908fe99082b308aa113c4a282db128208fc4a1872f0ebe23ec47f88e320ae4ce49a18cc70cb619ac30189250e920b841698929125e249c1a5839f2201331e99082b3128a0b6c11f89430e5e1d7c47d88e326724d0c311893d1282137422a86d70d22331c34c892705a610343e187112905))) (q (ReplayFast.packedGroup 6 0x52243a59495137a0e145bb831d062e07d44a7940713020d543bc88570462267a11fca1708b2284c22a845320961d2c4f58351291652044f5838507561bb404189bd12ca027c159827c838f1cbc3c382b30eb2020c22a84530ebe23d442388a904961e04825815d0e8e27ac509811112ca52041c283a906a626f2035c06709b6133c22a8453038e28740358323143e1cbc3af88f51152092c11f904a86a71a0461c424b943e1cbc4ff824b292a249c1c4424b93d62b444ff406b838e285410e8a1d00ce020c22a8453142e11643988a131242287c370868f11ea23f445487e104961d2c1a9904b13fe52244de9495070a2ddca4981f52b4e253c4c0899f00d60d543bc424b80ce116450989210d1e23d4423824a86a7019c4908a1f143a1cc422a84530e96412c4ff9489137a525418ec08300420e145bb9493013e1ab4176cc6f0af9092e50f924b047727ac5ed9480838f087422a84530476074c3e281c714a2294c1ab872f0496291c3b0845911ea23fc51a884720ae4b2c502904b0e9627c41cf948b220224ec4e2424b94a21f14529872f06ae019c3ac808305da1d8451a88ff20ae4b2c5028781081205744f8839f021e107488086a112a60fb44ee89890166059ca3d41c78476074c3ac808308aa077c0f3824b131e256420781250df61bb437c80412ba648b40e3424b8476079c0ef81d306ae1d8c47f9057105e092c18e840f0df61bb437c8041039e04942be431d86ae1f144c892cb12fe1b84925424b98de15c44a4423b80ce087411d8a5106ae092c1768a350e661d8447f905706390c8e3a0905e863b0c7421187c507d60fa452989dd140a0e8c12689c485db29441ab845508a624843a38a5320961cbc502876120ca4b2a125ca5106ae019c52384590e6228d449091970ec20c8c1f683eb11e626244ee88c118de08f451f9043149108ee3e2823b06ae0d541a58a6d12b227e41258a0d0ed60e3418e886711521ce430c8a3a84971d6422a84530f02412c0ae874b123d08ee3e2823b063a3fd4211838507d60fa412589e512f627541d287810706257a125c7c50476108c1f48ff5010642bc925897f18de176c2be423b843a21a446288f710661d8c11d821d14b61154228824b14c2189c7f989b106a6278a125c2ed092a4ff412542eda122092e4d8808305da1be48b3423b90d223dc3b1886b116620cc30f8a610c5a26c410f823b0932174210eca25043a28441df8745145e0d5c12587530f8a28c434d87710046005c00e802125960c747fa8a01070a0e944c187810706259a34dca31142228bc1ab808309ba008c00b801d0042074c0f281df12ce260c20781250ec623fc82b92cb14021e042dcc1670706071c1e080b304ad092e5088a25145e0d5c0118017003a00843e8824b03ca077c0f38967130625449d085b913da251450090651169092e51983ef144a28bc1ab806708aa114c211886911ee092c510869b12561d743cd86fb1f051a6e382869a8e8b08741df87451422289451783570f8a28c43a9882f0ec623cc47f885920ae244c487898327460e141cf949313d9243e10e8a11077e1d1451787c514621d4c1ab876311e62164092808303f2243a489c08303a6077c4c18125121f42744d082bf057226fc4eb824d06e22802417c45308a23ec23a9c57f14221f14518845508a61d4c1cf838d13da28043a5904a8ea728945178a110f8a28c43978951267223fc82b88fb106a079c1ab808308aa114c9cf8dbd083e260c4eb83e9215e280492e904b049a1d1c49447459422289451983ef145e1f441ab87450ea625440f389ac8ea728945198753144215c4495475386ae0fbc0118017003a00841258bb911e623fc4b39057274a077c4c185b9122628023a2ca3300ce114c228869b0e0a2de49d089ed070e28042dc898311e2170c5114705870a008c00b801d00421674a498967073a27b234dc4550046005c229801d004215fc3a18bb10e561dec500838b0b3a259a1dfc21d0faa0efc10e87d6877f1a6c10e8a11144a28b451783570046005c00e802120be1d043a28a2713da2c5447a88ff108e415c7f689bf06e6280412689d7057a0efc7fa839d130616e44b3469b843a28445178305060e27b45008373870e073210ec3730f8e0dcc3e5892f06e6020c2678023002e007426a80210a5a313c10e830506560cd44f68363088a25441018946843b0dcc5198a2d145e137426a821d0ea6275c362869b05760adc4d089bf1a46108451489ed04462c5447988c1121e182c38290608ea70dcc49784d5099e14b45128c4f105e0d943a94c4f8106133c00b83d1079e1eac21d88a7814e574a417c373144a1354267852d125e020c22a801708a60074627421d86e628cc5128a2d09aa133c296892f0106115400b8453003a0874453882f189f314481d879b00820e843a98087088203d2453c45508a21a4434b8ff1145120be1b284dd08aa114c26a87530f3650746c8475387fe020c22281fd0b76260a10ec373146628b426a8753125e137422a844f08a6275c362869b1b22363481d879b043a348c9668632843b28bc516808308a226848b1821d06b60cbc19d844506c6229c0fe8951105e0fdc4c1492f925e020a49bc2dd240d0dce0418373125f0b7478b4373926e28c44978a2f0e5e100c0418c4f06c6254499c88f310b20dcc7f2844486e7) (q (ReplayFast.packedGroup 6 0x14741aa407780d601dc161815d0f8e286a0aec07706460c1c03582c314161d643ba815d13ee0dcc18642c380d60c3403b832304aa1d643ba815d0e82133c22a844f09aa0c4416282c30a5a33ec1b88c2f13710dc610e8451066a0ce41838dc3092a325c0e6838721662662188c311043a01ac03b8323060e1d643ba815d099e114c26a845113d627fc2968a150a3a3ec41aac59d0f5a25941c88f9286231f1c03b430d80ee01ac10e8323060e28343ac877502ba27e45338741099e115422784d50f8e14b45288a1d0a3a0e1c7c987ab0c0508f6533866b139d08ee7f98256838f0b6412b4077838e01ac10e84db099e135429687d700ee29a4529851d04760ef43eb843b08721354267852d0106137400b868b2ba6029c1db823c8477100c04184dd08aa008c2298f9304763134825874704ae28f41d0810f12b508ee18e812581060b9c1b18017003a0d5203bc06b0fae100c26a84cf0a5a071c10e8083002e007403b8a51149e049411d82e706c6254c18683ab12da47ec188430d84be17a404184511f26043c249831d210a027c757423b949e1374267868b138a19ac1d48f94824b0e1418e83cd076e2714502866b1a1d01de0e3806b0fae1354267852d00ee299c1a8876311ea22a4092843908760e9c04184dd099e005c34595d3014e0edc5688a0a824b01ac03b8a67038e0d443b188fd0fc21f5c186823b024a0eb40e64125843a1264035840301060b9c1b189570ef226340fe84451fca15f203bc06b0fae100c26a84cf0a5a071c10e8083002e007428e812506e23e4c1d58393075225d450689cf0406027c3c0824d05ce44dc07b838300ee021a1b8c7d709b6133c21c843b06e20ef61e685a686e3020c26e84cf002e1a2c0b195d2824b087428e806b0fae1354267852d0106137400b823b087210ec1b883b5076e04921b8c1c700d6087458a88f50a3a08ec45487d706e20e9e1e6831c86e30e141d38ad10cd626ea11ec7d709ba008c18e83cd04b508ee03587d708061354267852d038e020c00b801d1f260eac1c983a904760b9c1b1823d06aa258a11ec45508a6412c3a3857e8477020c26e84550046114c626904b0e8e095c4e081d78742043c4a541c780d6087426e84cf09aa075c11d84030a5a071c4fb873b13e227e428e875f11ea23f445488b3047a0dc434589b90cd63e9a1b8c083002e00741738363129a092c4b0835584060c4604f9137010e03da125c1e30ba108f611e83cd076a2584ae489e8847b10ec21c838513ee020c26e84cf002e1a2c4dc95d30cd6029c3c683b70ed627a20e3c4d500d6133c11d852d0106137400b81c706be4a0a11dc06b0fad075e035875913f605743c081d722ba028a0ebc1d725060d8431d41e789ba1154a4141d78eb205743de845508a218741979282838f10e421d83c70792049634588a680d71f2410e823b038e04941cf838d074a075c1d1806b070a1f140f392cf13720ef43c08409049a23cc4e988c105722dfc31389f5044608f4839862d158908f634887c283cf114c228823d03ce1d2c125423d8eb2113c11f815c83cf0874229845123ea0e243c08383130a079c22c85b511e229020f3c9c1049a276415c95a71345075e3ac845508a625844b18781209605743a58316824b0efc11d81e70e76071c22a845306e2075c52889f906960f045068781209610243a3823d024a0c44434423d838e1f1404183ed07d6263c4f190af047a497431c412581061374011841f06aa074c0ef8959131e04942dc431190920c421e0c3110fc62434a4a41d78476079c39d81c706ae1d841b8823b03ce1cec033875908aa114c47a88a903ae1d1c39587650f1d075e47a81c70476079c45488470e761f143c783a7292a1d9466383110cda27a40eb83c1049a0e0c4e9897d13e2077c6de43bd96ae27e21b8c4cf09b61f142d0423f8dda4c520f3c23b043a019c0e381e7077e08fc8fa83d314760d5c397876111e623fc42c905706e20e243c083bc87a7087448e873306ae1d8447988f511fe2164454905706e21ce41c48765077b0ef41c1898503be4e8a1c4ca0308b2281a11fc75908aa114c3a5904b0e561d9411f8a5b0e6e1e3c1c4890486ab0d545d743bf8f8a0c7626d95da862f25a422c896e83cf1f1426d84cf0b4e071c3ac815d0f021d2411d806b063a079c18b946907a626c415f89ce83cf28341f48a5112b20d540f3841f10ca0e2642c8934863b1d640ae8765047f0d5c5de423b838e1f14035875914da294c1ab876311e623d447f8859108e415c11d831d0712283c1f4841f03be2644207948113f605743b2823e87131f143ac878102ba0d4e0e689fa863b1f14159875901060e1418e8a0f0f0205744fd839b073a27441a98976863b0e1c1c4892713f508ee10e80670f8a29b452983570ec623fc82b88f5108e23cc42c875908aa114c2288a5d08b228f411d89fb0e96412c3958a0f0eca1efc11f83850497524c18a8331224908fe1f4908b083e05540e981df03ce264459f895a84771f147f689d129020bf446083570106007426a838508320e741c38977141e1e04126838313ca264406182b91366189c53182231fde41cc4ad828903fe3b4a0e3c067043a071c50f892106460e5a0e3ca15043a28743a8806b01061e1c39781c7142e11643478a1311ea23f447f884711521f8411f89ff0476) (ReplayFast.packedGroup 6 0x79e1d581e700d6020c3e482ef0dda15bc1d981fd0705079e053808309ba133c011806b0796080c0f38685079233641d941e7875601ac04183cb0406029c0f382e7013e0f4604184cf09aa41bc62a41e78e8e079a1e5c4db014e576a1e4c08305ce0f061e68c388767020c26784d520de0eca1dfc02319b10ef604184dd099e0bbc173868a8757029c1c4c4db099e16821a7c3312265029e05384bd00d50bf650c838b1411029e053834f0faa0e2426e802312720e2404184dd00461bb417e83550756027c0c78ece869f0e241e8808304060ef41598925077e0d3c1c7903a877f020c1c48203077a0acc1d9806a877b0e241e88083040601ac12a892f124a40ec1d943ad93ee29ac4dc4389814e020c26e8023075a1f5449b87a9071201ac04183b3898648aa1d6c7a907120bf41d5c0830df648aa1c7c32b04aa0acc222438981060e2406c80df018e2de4053806b08a215bc2a384910f321ea41c78033075a11741d58d7f2836336a1d6c4511b8e33ac22e921507050eae228845d10ea226c1d58cf119ce4e6467743ab88a2324ca0d8c6a871f11547d9922d06720cd40e8838287130bf404183890f52110c8d44389814e1f543d4835581061bec8d4431f943a0afc4d842f385e60a5c7f840a78f8a0e241aa87590eea0b0c0358083099e005c1d5807f075a0ecc1598041235203d496380a7031e07fc18f8b0f0b3a466c1c78d9d1f290ece1d6801707121d643ba82c300d60eac041807f06aa133c1d980411f0646a407a92c7014e063c18f8b0f071d0ece04184dd0046071a1c7c38f13fe314c4f443ad80d60eac041807f07120d543ac845508a60eb415982550f350eb604184cf002e01048d480f50336029a1d5c38906aa0e9c3e284dd08aa008c228823b0c690e9e22a844f25990e6e4f589970572274a1c4c3550eb21dd40418389013e0bf48d482b304aa0e5e3d290fe87131e941c4437381060dcc07a43898f8e0d54035808309b6133c22a84530042412c82f817506720cd412a85a3056615cc02084c324560744104437384d603ba1aac7590cb6092c81d42fd898601aa125c2291ac507361a081d080d70bf40e686fb00d61d044a1406b899e135483782fd0dda01ac12583730106133c00b801d2ba648ac0438389072e0ff41b183b506a90e5e03587d08713020c035824b2ba61374011825b0106027c18e437385fa18b40e642c5858a30d21a7c33f066a40ea17ec1cd00d6115422787cd0e822e4a11ec23d14d9089e144821d80624a720e6c1cd0df213540e684cf0a590736417806b043a11542298451039a1d0c17e82270faa019cac39444844f0bf40e680830f9618f4319836505d6089c12442fd85fa086404142fd85fa20bc0e683118e861154229944485fb020c033863d00fa0ce42298451224908663ad8a9b1761073617e806b105e020c22a84510f9a1f4417786ed0dc201041b9831100ca0d3c2b8807d0c724b9430e8219079607341cb83891482170c4c5439793e216ec4be4389871226942dd897887130d3439f41cd94de07344fe438386e22954522899286e30dc44c485b3130d0dc62dd85c3147d0d3e03587d10f9a0dcc1a7806b0fa2020c3e682ef0dc21bb4020837309ba008c77e90b906e10dce04184db099e05721b8c06b0fa2020c3e682ef0dda0d9426d95d3088a0684aed4355876e029a1a7c017003a021c5db8310862f020c1b1855723f10bf603582fd0f9a020c3e882ef06220e1426e8023062e0e8485c8362862f1f3404187d105de005c229801d08a2021c1b28445067a4492188c08301ee03d4376946c85fb01ac125c08309b6133c3e8815d8406169a03bc63d1a4618ca035c07700d6057426784d50a5a0d543eb8403128215fa03bc07709ba01ac267815d0d0a1d6410e845508a61354228852d0fae0c44201831700820d541b289410c663ff47f98d230d221ef4395872d0e96092c186857d00ca04c41a78a51149e27c44ee898912a61d443af82fd06a223cc47d83f711c61b5436b849305023c321a7c37114ce27e44c7895926860d3c3bc881111c10dc63af88fb11fa238c3f0934312ae26341ae877884971d640ae806b06221154229835500ee18cc69187bd0e561cb43eb840309aa133c2968941043a0b6c1b88a5914b6255452393390a3a23f4459824b12de0f34092437186e201dc035815d05b61d64188845508a60d543198d230f7a1cac3a587d708061354267852d0cce12e44fb8385075604944b9437180ee01ac0ae82db0eb20c4422a845306aa18cc69187bd0e561d2c3eb840309aa133c296894114da256c4fd81cd02160e14092897686ab01dc035863c862f01ac0ae87d700ee2d3c041430d861a12542498e5a861b395c24c8fdc82bb05743ba807700d61d6410e84cf08aa114c26a84510a5a0c341a5831112421e6c51c891f23ea2c5428e88ff1f26415c1c3839b073a0e2418b8383130a3fd415e85b511e2270c12689da8623135403584cf0a5a01dc10e844f08a6114419c863d0ada0c4402d91c50ee50c4610e808308a2370c24a8c9700fa15f2186c15d0eb21dd4161807700d6087422a845113e627dc22c89ef1242095415e86331fe6274a0aec7590eea0b0c0ae87c713d50b0e22a84530765057603b821d02ba24843e3839682bb08740358077099e135418387c70a5a28544ff8a1b072e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49628d801d004201dc0358455089e111c27d85cf03ba0c5c09286fb0dda0d347ce93f30c82225c3a7922d00d6113c2288f3d092e384a0eec1dd00410496035844f08a21b847ea84971ca50076228806b089e3e6403b80210df201ac00e86e1089e1bb47ce86fb0d96020c00b81251f6e3f6417680c51e0a45c4144880710824504a2d8f9285db01ac2278077004200743768f9d0df21b840928fd90df63edc22891070d963ad4132808d0c8201ac2278dad1b620194223849f110a222447e90a70ff61fcc46888db0c8e1fbc9f890130b061cdc34788ad0baa1a8c2d78a50824b01dc3659401112e401c95d8125073201dc365806b089e1bb47ce940111321fd444b86e100ce429c03584cf08aa113c223845305da32fc75c879b223219043a78e7a8733136c267809305da0e0e0d0946a824b01dc365808300d6113c3768f9d28022284413889f108222643fa85cf0df611541b18125018a3bc46709595245a3b2a092c0770dda1bec09243638316099c04c4125870a01ac22780771f3a019c3658cbf1d4607ec7e584192282271450a827f26aa0492176c06b0106113c75680c50e0d007603b86f9004200740eec5cf1449007603b806b089e36cc37d8fb7004201dc0338083144a07ec00e807d284e254463781dd130500765178a25004201dc00b8453003a114404389a102920d6c2b687630aea288c479859d0b6621645188a330f92244c508417785722872061c641000a19c2010c0c302ee01dc033806b0106113c37c86fb0dda1b847db8f9d1fb20d8c75a8021019a414c1768f0486c701ac2278db3062b06740fd402180d6113c72786411f6e020c22380211d6a03c48f387f324ce2c6c79f42ed845e0f6a0bbc0c300ee01ac22786ed1f3a05dc03b8067010600841768193230207ec0fc8bb085db1bec18882ed00d6113c3708f42862301ac22786e11f750bb603584db099e377c03386cb0106113c22886e11faa3f346df8263030607ec0ce8eb911da23bc72980cd1e1107ee26d84cf0b4e0c445bc41778a3605dc03b806708a60084228918103f61d742b6814705da0c442bf42ed88a611442b6814706621d7426d84cf1bbe1a4403b8067010611542d08b2d0aae067410183150fa2492c3a98b410c8201ac041844f088e114473c8f351d5a0394931822a83f701dc0338083099e11541c187590f8a15f40ff8b2c82ef020c0fc82ec818701dc035844f0dda1b8437c8f9d0186113c03584511ede3dc47ba85030c8231bc0bb84971c4634ac03b806701061374011857d0aea176c18881fb2b221f420bbc0770d96111c48b85231446226442a85ad1449030e227806b09aa007403b86cb0df63d7c3708f750df23dc43768f9d0c820d8c76980c304fe11447b78503088e05dc48c90e11312226444f885511b617048c84177889e01ac26a801d00ee1b2c37d8f5f0dc23dd437c8f710dda3e7432083631da6030c13f8d2b00ce137426d845508a611441cc8177070623c42b68fb30f321e141be834f0fa105de227806b08a23dbc7ba850309b6111c01087b724961aa40bb88d7125a3c521ccc4db004216bc2c385b113263c54925817686c7113c03584511ede140c223808f00960a2481294351002401c42a889709910d4603584dd099e113c2298f711ebe1b4c3688f731eea40ec34283eb20e105d69258174869b01ac22784511c763edc24b8fb4862f01ac2278451075636aa16bc39913c20e6496889e680ef20bc0358077145a0b5c39687430e8e1d2c5188a2f144e27b41a887610cce23ec45b85f285af01dc516831705de0d3416b90fe862f133c26a852c85af1e6403b8a3109b6576c22a8453145e1f5c3e682d7209627b45da8a0080ef133c26a83b30a5a01ac2278077062e32dc829841e862f18f43a38451069a137426d845508a643fc1d0916306820cbc19d91d506c60c44aed87cd209607ec18b83cd29050c5e041820500420c5c06d86ac83f7020c10284cf03f64b9488c80cf062d0d8eaf0808280ef133c26a83b30a5a0d3404184dd08a601f420f80770d1240ec17187d70d0a443c1028363204203da03bc4cf09aa0ecc296808300fa107c1a6845507ee01dc7d983a18106115422984d50f7a0e841e943f788aa113c3a38602874323543cd83a10fa90ece2ab84cf09aa14b41d9841f0afa0d34188834d099e1354296841f21fe11443eb83f70f22107431d441f80d6113c22887731b5d107604182eb06ca114c22894430ad90ece26784d50a5a0d34035808309b61154227801708a600740108087284e091c1228557083a180c32d90c121fe40ec34495db07661f5c3e69531013e0f343c086ac883b0d34229845100ee0fdc2b6833906210fde229845107a611a487f43ed93ee042c4b943eb89ba13543de86230d7d0f4e3de91128767020c8b0831c8757322c24b8db2869b0eac227845100d636ac3ac875b0eba020c98187cd176216743d6820512d636640c48d2a86970d2c1a6899e875728b403584dd089e13543ad8759283a28a451983558d2e36fa177c06b089e36bc67d899a80d701ac17741e7874a2eea035c06b0755073601695e2814f225ca95406b814e079c37d808300d614ac37680410dc215cc1d984c30fa20d5404184dd09b6008c010924b04b6097404f840d056208240ba81cc879700b48e743c984fa48ca177c0a70fae) (q (ReplayFast.packedGroup 6 0x5dea68904521ad028e05180c980d6113c2288f988147113c1128021002e01ac051889710f6534471840a3804213e4227801d044a1244035808309ba1354a5485230da60bbc051809f01923eec0bb81c724f21b141558ef0838f136c26787c70b4d05de3eb87d512422de2064c08301be03241b940a385a601ac041844f09aa3ae475182d505ce23541cb87d6809b008404181c7003a130c026808301ee05dc21d827c809b0c7c051806b089e11440268f98809f00fcad2404d802e020c112804d009e071e1738177860a2cc43eb404f889e024c182806b010638eca68887f1136013c0e380f4809f0074248806b0106113c06394991ebd013627c8017003a12440358083089e0acc3698a6714b2297c61985230ea21a3c3148c85112e23cc4d5887b06b64fac23d8e03009e0134063905b1c460f9c20a90d11435044603584cf089e135483790c0802f005c37680170222007404184dd099e07ec345809f0fae0ef40bb41fb8f52005a0bbc20307a1005e00b831e8223005c035844f022236dc6dd81fa82231ea418e407f83ba0c8c3ea4017802e196c1d380170cb6115422786030e8e0e2200bc605022205dc00b86cb0c6a1b2c16d865b003a020c03f82e3258e09f411c80e1226e1f5a11cc6cb05b6020c171801d00fe01ac26e844f09aa571c11c86c2802f01ac00b82ec838f01ac2278d7b062a3a8a00bc06b089e0074041852b08a208941a686e1058618c40bb8111002e0d2c1a9878b0f12071c11e82d91132225c7da831110f613e41ab41c780d60074041852b00ce133c22a844f1b663f645968641062a064c0e342d988a2044400e80830a5644240bb86310696005c161806b0dc208941a683530f121e2c227823d1132225c3fa887b05b20d5c72991e71d710d5e84680170eaa0074248806b089e111c320926d0baa17c445c8893118223d43af891b1362294442a93fd0b0616b43f2953b19090b6600e863102ee0b621a9c01d092201ac041844f1f063e4c7e68e45047a50ec44f88971d5a236c06383f11df50d3600e80830a560894161863102ee0b6407b434b80d629b452e834d13650b6600b806b0106136c26785a7013e273c4e3834d13290896261801c82ef08940bb82c3802e181404186fb069627320bbc1110c0a01ac26e844f09aa0b640bb8d951f9a1b8435f87a520bd05de81e82d9044a1e1c00b8605003a124422882c306a618c43e287cb062205dc884934f0a46105c2098899113e423442086730cee0b2c32288bb1182231c4798915281a1eec537435380d60bb65338a590baa1cc4176875e858701ac26e844f09aa36cc7ec86e10d7e1ef436189cd0f8e09341618ae514350b661128787002e00740358083089e0b642958f9b003a12443b342d9844a005c3028a6714b227342ea86350e6201ac21089f705da2c52112c06b099e113c26a86cb044a1a4434c82d906a341bcae342d98c0a020c16c834b85c618d216cc0170c0a020c4db82d90c69089630286cb002e01ac041844f0c6a40f411295c705c60b644e789c7136e1a3c56e9490844b00743658605069618d481e808300fe0b4c26e845309aa114435f86c3201e248411282d906a60d449b385790ada0cc412443538106074c9c6434b899e13541a541118f5a04421a5d06f05dd0b4e03584dd089e1354a0e8dbe82ef0b4c0bb89b085a70b4c50b8adf133d0b4e11182b906ae269ca068add20e508f600e849100d6113c22894a90a4613e47ea4111870a181400e808309ba008c08882db0c6a0b8c03f823d06c20eec124822504b908f625c835314d9044637d801d0c62020c29586cb070a005c248806b09ba113c011845102223e647cd8f850dc213e42918f9f1132181c846926d256a095c12e8737076a0eec2f8839b117e0d2c9824111802e09fc08841c7803a020c295806b089e111c75a822b1e7d044600e80830a561b2c3aa849100d6113c2288f991aa23e6c7c286e109f23e7c29186070c12226444f8897211a210446d887b24da4ad4166945d23221cdc1f785f11172416c026856108f1005e035808309ba113c011801704be044411e81c7063e0b4c12b82df22ea058c1d4c06b089e0e867c2839984c63e3a18fc06b089e3e7211cc2390fad0afe22287d6838f044412f823d0c0a01ac22782bf0c6a3e7418f808304be137401181c707310d568cf82c2863f098c18bc06b08aa113c2298d531f1e355c3cd42bf8222007431887cb0df60c5c1cc831f057e0d5450b439980d6113c7c2435580d60d36398948f0baa0bb218bc11100d6269c4d8899f0e6217541ab876105db50dc47d423d89ba133c9224111822208f40358797089e114c67a8d5720e108f612f801d09ba133c315868a822301dc088821f00d6115422783a70c06028c396823d291a23ec41a82ed1642098c7ce42ed847a0c5c176423d84be01ac227823d1f390c5e82e948d2bae27ea176ca6720ba27da0eec455089e2c32088c077003a18bc0ee83a708aa113c4d589b3136219ac1768f950c06028c3a3899713464984088876b12ba26641db87d685db0e9c4d983a90146265a0eec01d00ee18bc26e84cf04be1a2c67a89ab0c0a01ac26e844f09aa0c8c81d86bf06aa26d2092c06b0f56113c6ca8d99207501de315801d803a01dc37c802180d6113c7cd401d803a00840e980770106146c09286fb01ed) (ReplayFast.packedGroup 6 0x13fc16f43078ab617fc23842c38586036c16a42c385863d42169cb2d16ca1e647d985a285870b0c28d80f5006a516c169430385124e5a169c2c30a3603d484082d31ead0bce18d94410aae15fa169c0170586146c07a803500b60bcc17c82d31ea624cc1818d2b1ee61b4c18381970b1e51648dd82ff22e6005c01a819728b2163c8dd82ff2ac241041bf801922d23452183cf15039206cc3708b99013e500a181c2f305f20b4c249804b011e13e42258f5b1a3234743699397283654ac1408897200e21ec99393eb0b3216fc2af85b50a3e4804ac942f385e60be2180c28928210bf6365928a85e70bcc2498f5485f30b0c76942f58d9654020b9c04b09fe148c9cb889704fe401c43d932727d60694302817102e61af4081904a85e71cd47ae42ef881641dc15842ed8f06096a16fd11f26b63092161d1d105850b7628b823885b72c6480542c3a5e2146c161865b00823d52161c2c305b600e492f8f5a85b7146c16a8bd31a763dca16ac06f1c390b163769252858701bc0628e1c84eb0a8428b80c1219a006c5a180590dca3fac9b882f88477193c6694211802e192427a90290db6412492941e584ea487c0b141778eb64dd20abc6490de2145c5f8941d058504d6a0d845e80df0b1411d806f05663d5c02284f9092e112c032851b1a323474742808d005205dc0778ed3015a375c3fa825f23e207947ae8d0d1eb6099c89d82f522ee3d4c1bd822f04223c540ab813483cb0b147428f571a3a346403782b302ee3b4c014823b008a13e424b922f1eb61b34af394a882ef0b14742823b00de3d5c0f28f5d02ee3d6c3728045092e12dc2aa88450afe3d4c09b826717fd05de5f88d0d0c0a097c0bb42c5a5e208ea11ac7bd22f9088e6198223092e50a49ab8359046908ee7aa823b00de3d5c24b805b1a3e3a1499b81091eb6079437882c51eb908ee11d806f1eae011424b8f5b1eaa00b416a91d11da6112ca0d845f08ba19742a39219216e3c5216ac4f9005a125c6199429285e540211dc06f002e347c27a827900b62b9c3d495ad209208ea037cf5105aa1b4c0378f5a85ab3d5c16a82db1d090b5624b802905a90b6e7ab92f11eaa13e424b8d5e85a709cc6d0406f9ea200ac7ab806f05b60b743d482d285bb125c16a8e8485b7196c02284971eaa3a140928c870fe61fd493a942518024a52169c6cb05a61924685406f9eae4ccc24b802b00de1b2c36887a90056016c68f8f551eba192457c85e90bea117c11e8cf11da501be24b84f911d6225c43d93c9008a226c3f5806f026e15747aa95b1239d0b66a8091cf0e7a318216bc6d30da23e0216acc87182d0b4e7ae86d11ea10b165f882c38c1e08f600b86490a2e13c4357915a8477153c2d04239802e13bc12890e90b1a162c8b691a50ab611c2112cc871b4d07ee2bf81190af9079628d80071ead077635d91cc83af03349de41c786020c0c3ec4191870a48ca0a1c0171a9904966438bbe82331d1c886411784de40d2088cb8b1f7a126471e40c98c821b3c79b40038232000c08b40a3a6b645c2041c1870b9e545a03fc58f296101de5698a8707222b22035c60301fe13ac8d2916d0aa6168a011c05d2752145413f85cb091d00861bd81912a3a097200ec0ed2991005e00b801d1886008200bc01d0042005c0928023143201ac182830713ea0e1c504406b802e008c52480210f4640ec82f875d14ca16cc52140238042196c035401d8042196c00e802300d71d6c0354023803a1f1c01087cb0cb6020c01182dd05ae0444169903a804700743e3801714ca00843d5865b004601ae088903a8047020c3ae892503fa0dc200ec02109ba133c03587c90d0a008c010865b002e007422a84530bf618848258a6114c627d4504876b07264982035c0210dda1f32011c35f09ba133c34583c707e5008600e80210c4a01ac2278021003a020c29586cb002e1244228802313920ba403b8fb51f6e13e461985231c76225c43d93eb08f63bc400080c5182e3a8a03bc01700ee008426d84cf00fe169c041802313920ba41e0407f802e298403b8a630e5e008401189c9003a18c44d48a190572277c1268a09071a0fa40a1948c80ef008400b80231392298400e863113520d6c035862b0f8a1f2c52b8a6514921cc4a4788ff20ae01dc4b8859d0a9a28da03bca1907de07949d2842305fa0ae412689de804701ac2278f9d00ce020c26e84550046114c12f807714ae19b412b8d5714c60b7c3cd83a88043005c00e802100fe18bc3148a5f1392295c334831e80ff008400b801d00d6020c26e84cf089e1354051862103ba297c4e4831f0cd6298c19186bf22f601fc16e835080ff00840518017003a18844e48a5f063e19ac03f8a628147008400e849100d6137422a844f09aa114431a80a305b63f4c064917b1fe249e41558f068193137422a802308a208ea051c06b089e3e740109511004613741aa80212a22008c03584dd089e354c61e8021062e0e141d6863508aa11443a180a305e6008404184dd077d028e0358083089e3e141d489cd132a270415d82c503ae26da026c3cf0889008681e825f002e0074248806b0106113c228804d004208940518fd31ca25344022887d11021fd43f8880921ae3adc04f802b22ae01c40378f7301be031c1f68fb91e0e0aec80640a3889e0894010825f002e01ac05180c91c62))) (q (ReplayFast.packedGroup 6 0xacc28d84c91c323d0401580411da20b7c6788f4f0c0e1172264c19d089e176c78f444f889e115c26485f1a306462415984b8889f0acc28d85f1089e17c47ce91890be6162c77546078a8e02749d945f3806603ec70483112836060c22e89071f2917c6a5d819d0be23b942edc4f304e64a9400a85e70d9654ac84c85da8be313cc139819d254a00542f386cb0c9e2ca22f3c64f28ca08ea2edd2a5002a009c139864f166a107476742218056011407d809108964e643698899112e30cc00785d90442112c41488c924d2182a2ebd1d11c01066e0cd91ec8b970aeca0b45b98c9e3b3a2c5c0fb005a0c44a0d81b3272a04349b1431180960c42053c02d008a112ca0d91d92432117c803865d014d15e68c4857388e607ba2b0c7a9166e39ba2a6c2730c9e495c669452bab3a51840bc825f0a55088e0168045092e13e429193970446225c2eb91268a7b146c020893d11d638ea295c8a1104e227c420851701011386613802d28590eb628b835282830e6c0f783f702820eb226ec481093f1c542ab8fb0875b3a5c2758555210212dc23680270b9e0eb211ec517047911662708e9c828311642e7865b09261a440a08c211cc905063ee889b0fd6225c43d889910e6146c69d80411bd20acc0a0445980b6116211ec6490db6507411e445987a63a721fbc1ef0736127c22c84dd0d9a3a5c84083f689bb13e475c8555210212dc6fb8497008a51243f3887b24064f2222cd5bd0cb6146c74f84591cc9127e0f78e9d093e137228fcc3105f1108e37684228a3b529475144dd873607bc26e45038bd213be376846889bb146c74f8e65000e3a4c74e84dd09c3529474b44dd9d3a13e42498c251132206443992e1161648c473a41ef824e07ba1d9c58f06a50eae0f58e30824f0eac1cd83b3024d136e06d91868767012c05483b30a364bc42e781af2b4a567c24b904f0da63e1406d941503922a521d5c39b0756049a229d1231e55114688b9594888f130c1228dc487570ecc02d92f11dca355c28b85cf2b4638c401583aa8767124c61084930d22173ca4c8899112e226c40c887310f61fac22882b30282114c01a80cf01b6111c98983b288a737f4a5692e12af23832228c4930cb6146c02092e1161655ec76243b39d8a173ca4c88a1104e09aca2d8ee12b2a3b8a093c39b024e56f422892f10096173c95d8801100620643f592e12892133c229858f282a036c7dc838307663e52228c05b07a71b6c3d48b3707a5108e9fd8c3123610f4e9fd91130bea30c43de8fb32361049e093839a878f448c765412780b64bc409384c91dca355c1084127a5e213cc02d851b092614f41e3803507da130c89586490db64bfc0938ee31dc210640c485cf293200cc44c88a129fa206442f8873104e17a4223845d03e21a1412f810f07610f1e71b8dfd18f608421dbc2df0c8213e436684932952227c46d8b9b005a1f7c1df41ef88a207bc1cd842307a613cc1db92f11ca60f1c97984da88470e6c21186410cb613e4225851b25e23b949e08e3123ca504c1f844dba5e23eea211d2f11f3d07be228839b09263084249865b0a36136c366864129522264846881910e6137422c8dfd161600d42a381ef0845137624992ae89b7196c28d91c71dd911465ec84510991135613795ca899f4bc47a044c9a5e23e72228c39b2b7a11421c1c4f3070512e628d95a0893f02a402d851b08f71ea43768b370a321f5c23487cd0806205c1ad44698f522cdc9fd4459800e0102228cbd90a36114222ad2f11f71114e9788e5088a33bac7d592f1000e113e0208f9c888f13cc01a946128b2108e9708ec488431ea427982790dea554c3458b3726da168220fc49309f21f743d38899112e04dc5fc441d8f6a09ec89581a1004e2cd220acf9f000e3b92209c6d3188d0fde34e8de883d73b940678f84810300d406280512242438c13f81a5059602040f543f3832a3b8a1f8cec51a763c7a1f7c05117850fb67758d3b1f390f1e02583c687d70a840bb43e98eaa1d5c23b43d380960f46366959e879f41d499343c78da6567a1e0d11f051220720a0c493008a00b43d394d100e2050422f43bf809652a43668897272e401c1119326877b004c9a043bb805a53f21dbc497008a56921dac2ab04ad0ece0c4886c875b37a41d5c13b0f4d049e28b941d006a031409343a98bd213d4327827324890e9e2f482730d964dfc9238370873701bc7ab439783063c521c8c37d04b50bfe8b68352802f005c17f4389802e340a1b9c017176504ce00b813286e3005c6684361802e53b21adc0172aa90d5e00b928486ab005c35b4353802e43a21a6c01721750be600b902a8587005c2704025802e0092037c06f0586420470e42c385f20b0c1a682f905863d541a982651ea10d4e32d851b008255c423386d31da90d46901847e869b50e47aa434b8da65512191c4c315dd0be67ad950305f1086e10d825f2ae250945e586cb0a8e4f3210dc67b113254ac365821a85870b0c742431d84e253a217ccf55063a0b0c03783231c3a3d4c067818d05f10c8ea7d8e8e863f091498f431d9eaa13e416184931d0a00bc7a88f5b190e2dca181d4071e7108f600b86db0c9213c4814823d20921c4c3078b810bcd0be65b38ed285ab1b4418142c39eae13cc16182d5230e05e4a0a8f1505f20c5e025831581f60c4692091d685bf) (q (ReplayFast.packedGroup 6 0x40cca9080d487931b446ab8d53001e13e424b802911da369c0bc8d732065079e7cf84f90a36112c239865b24c60f2432081e71c62130c2f98ee520da004c58d822b07e1089611081590c3a18a436884f9210252940178e37092e011447692ab044a18aea5380d48c5311cc132862507364dec2f495dc8c4b4deca5385e901aa4dca310d0811bf9079e32082650da2023427c804b223e0a24a708801100e50d45b687f5211a1fb442093f301324ad43b782cd28ba1cdc0f3461d8c3a52947d5461d8792420471c43ff8c9e0b121a5d14f03ad0ab615381c103ad08860078e9708e605048408459294e08820acc2ad069605647c284f908e63b941ff839b00b608f42cc8f9c8c3300bc63643ffa53238c46a983c9047a3e72157c41104fe0ffc78982c6855b0d2c0ac8473294a420415786191c820ab495e839a8c3312dc275855508da0044840800f0a3611cc2f8839b01ee42b495e8dfe8be3351c25b84eb0aaa11b4013937b0bee17fc2f494a519f245b48438179033e02545b187fb11a2431c2f842af896e13ac2aa846d004e00449bd85f70bfe17a484094a5001e146c30c82ad01ee42b477542ad845212dc275855508da00449bd85f70bfe529467c916d210e3bac28b924d055a0abc6cf4619a622099436983c90ff6234467c86770f0e1684639916c876b006c13e83b48c13173c1cd45f38736166601785cf18d90f2627c84970052049a1a5c34b08e605040ac800f09d61554a52937b096e33e42ff85f70b320f2411482ff1ce11666275800f1a8e0bfc73343c9a94e420411042ff8a2e0bfa0acc159079216622edd2bf0735166611490810bb511567d9857e879311540ac90811f0a012c00784730da6567c1cd814d098642041e493110fe6401c8eb809d0afe15f478f854f150615b222ac159001e420474b43c9a1021b1a0acc3c908aa3e146a3851b001e02a4078804b08e652949bd84b70bfe17dc2cc853d1b16125c8b692ab0736529c84380d5033e43b49b0827d02b117c62aa84eb19f245b484385a1033e1e1c13e81590ced16666a3804b08e638b46a48d4b1a8a375c24b916d170e4aac5c6839a88ab115411485990bb70f4c7ce44558b321b4c22a8e308b3313ac2aa94a526f612dc2f485ff0bee11b401385990bb3012c2398e37092e4aac402839b294e3c922ccc04b09f2099436993110ff61fcc67c88d1200e19dc80e878717fa4b021e4c00f08e605042cc8d471d46147465c84eb0aaa4dec25b94a70bfe17dc236916d002a421c2d0819f0f3219541e44599801e3a5ca5294a7001e3a74110c00f1bd2088473a457984fa3bfa22ac029092e13e4a0f88eb2a8a225c15a940a87ef567c1cd434b801e3a5a093c2650695003e0498473024e003a1e5c4f302e7487c97a4127812611cc0ce8140801f05048c9809308e6003c8c4814080e34b847a0400f801e125c87d904c801f049c007807108e611541cd909f1dc1049e0b99189024e024c23983f682e7049c038809308e605cc1fb851b08e6427c2bc41738bb6049c038809308e60f2c84f83f6824f11cc0b99189024d05ce038847302e6427c09341738bb605cc1e5c00f00e2065c2c784f323823bac36984f91bfa0f2c77245798b1e14641b8400f801e05ce038813f832e56da007c5790bb601c40cb858f09e6003c09f81731f7104fe09f8e5100e2065c2c784f302e7168c2a3941b161504fe03881970b1e13cc2d185471f3a33c4585400f8bb6003c03881970b1e13cc2d1854728362c2c7c2400f809601c40cb858f09f21b4c16a8523112e401c05581a502e203e40078e390da604fa007c4f900961b4c2918897200e02ac43d859902424fac44d87eb11324e5c14082850896003a09fc071032e163c27c804b0a46225c80380ab034a05c400994d904be21ec9f586051132423427985a30b4e155c3c386770bd24a843708172801f1d54047802b2562071c007813f0bb245322edc071032e46ca2a9c5a70aa651122b9c14d2b7d14f62fe8e408973098c71741efab4a0e6a038c4b903de01c478d44b989e6024c2398141033a2a82188c2291cdd07bea6184f308e60e6c0ce8aa125e20c44239839b231207bc04880710972161c32d851b089614f499e91388a7b196c2258ef11f7655a429e44cf8ca23eca25cc473073613cc2678071062211cc1cd84f31dc2031ca254311a5e207bc03884b900560c442b98d791aea0efc7dd4573862212e40f78071076e3e32188c473073613cc18884cf813a377a188c0fb00e23e0c0c18310897311cc1cd918900e238b20f7c1ef08ab074c2b941ef88e60e6c0f7903f08ae01c422a9183207e462425c41ef88e60e6c11480710a3607bc2278f83099e13240ce80711bc2336c73744cf81f6462403884cf1c82162c7dc44cfa8b60054137819d231201c42ed864f1c76096c1b68164889f363c9518f9483df11cc1cd819d09e607bc55080710a36113c264d5cd1ded113e0ce80710bb609cc77882a9818e0aa20f7c183062d01c623981ef25e2113c26484cf008a13e4369852311361fac32d82b30a363c7c020802d1d8a01c416a8c26899f13248c48e0c8993113c110809109f2113c3698523112e196c8c482b30a36112c2648dfd21ba031c0208011215a161c9fa8e52899313e43698523112e401c02591d6889f113c2648457099e17c4264c44f2312) (ReplayFast.packedGroup 6 0x103613d9464876f13c413992a5002a179a118c231001e0eda1c7c335071d0ede6d083d304e633121d5c1af23fd0bde017924e847b1b6c26b942105ed08c611883b7001e192436d823d04be09841d5423d801e08f4017929d17fa0f4a1e7d1d71e450efe2788685133a168217bc6db09e219241a986c318624baa11ecce907a508c61189299001e0bdc7ac823d2b723ba21dbc23100ca31f41e943aba8ca3e4a118c00f1f12003c71a83ab092a0114278800f0c92196c34886db1bb63e4c1308bbf0b6e4a54a1287f304621cf443d8be68757003ca528f9a85ef196c12542238f0e1f5a0f7d169298d075e017929283ab19347d9415f8da6099435941598f3216820abc4c30ae505063278271265904d68408ea2815b1eb484440a782be4c9a007c1d702ae003c056849702b2399465a8473028204d40538e9d03aa162c73a40a7826a003c05682f71d3e1b940eb8157092e00b40ac8e652836117c2f493950a8e023c6578cb3196a0acc2398141133613e422580a7044639d432e81930b1e06e422187d5083e1f047f58af31e1621540f785b1079d0bde00780ad02b239940ab81d708e6050409a83b726f23a720ebc00f015a075c74f800f015a11cc0a081350566266c65a926b1cca3a5c0ab8cb526f6529c2ff85f71cea03ec8b68b891951075e00780ad08e6050409a81d701a6399400780ad195e32cc0ab8497026a0acc22c802b077d075e00780ad02ae125c239814108963a5c25b94a708b224c473a85872679075637882b3133613c40c9926524f9056e2c682c282b304d437d8135056611cc05681411336110c981926b03ad055e23980ad028204d400791791bd102fe13680be815b02b40ab928d08e60e6c09a80ad092604240ab82b32872056440580d302b5056624984f90fe61fdc43d87eb10ea4c8c41594d3270e4a5c10f83590baa1cf42f74157826a02b42498109287242f415982550a3638dc0ac800702ae38e20adc179008a00c424980d50376454c2c78207099a04dc3b64159826a02b4249810902b2202c21280d482b302b42498135021250e485e87f30fee1fd443a8899270e1f74a95854701a614e406a815901f61b2c43d900509f24b640d285b523be11e401e815a82b34de470c40ad815a4af409a80ad02b256e427581d300b6146c310908126f6566c63d85ff0bee0bfc71c415983a6016c27c851b02b2125c0ea84151dca055c7ce80290b9e03f484a94b91e3d056615995b9075502b605682f708e60e6c09a82b31336056420694a521021762206c40d04ce13ac840937b18f611da206d081294e23bc70642f7815a04d4239839b0566266c20682f702b213ac63d842726f6099c23bc5f71c5e119e0cf8d34881b103417b842702b3125c0ac4427a94a38da206c2f7084e10340acc02902b1109e24b840d98f637f493586251c710bde03280cf0c4102b609a847307360bdc2138f9d0de2103412f8d551aa2355c159899b22f238c424b8029015a1fd404a817924ca4922213c40d04be355c09a8f19086e046c78f804b026a112c8eb921922f2401c33093891c6110366aa8d51026a0acc6eb91791c610bde6ab82b3133611cc1cd8ee524d63e7c1d5840d04be0bdc7ce86f1017d0bde12f80d305ee3c62206c49728764de47ce427784ee4f7217bc437052a34fc17b822f0d96507a191c5c524d502fe06988af20b20a5400d82f7017e02ec21b950703762e0a16fc51f24910a668778efa84431ad49da421b8dca0acc4cd8245006e31446ad41d781a6110c3ea91d5081a103c204955c82b7552c6e94159808a13e49bd8555096e17fc2fb8cf922da421c0bc8d26826b075c110821b02b200c40eb851b1f160104770846702b6124c334813482b72e1c12f8b670096023424984f908964cfca9593970cc6226444b827f10aa401c14c932702b63c6a10dc1590926086a0ebc1590926003c0eb842705be37a401683231d3e1b6c23b8e6519e24e54ada845e88ef32c411e4323801e0b7c6f4802d1962124c27c86d10a06540216fc00f08e6050416f8e9f19620f4a16fc00f0da20b7c73280cd09261bb4191442783ae0564249800f0a363a7402086d31cca0b7c21384e11bd1109e0078e9d0da611cc0a0849309f20534261915911bd0f2611483d285b317a43768426855f162443741ef8c0a185423b936717d1075e0f781d709f205642498031024e0b6423382af04be0adc160900d1002200c43987eb252e20ac2f4951b1c6d0b6627c8159092600c4093851b043608920f7c159092607bc10dc7a9043507be27c84930062049c22b851b08e60fb4025846718362cac2a388cd03dd0abe24984f92a56225c803887b201a4fac14082d883af13e40ac84930062049c36882df184a369c12f826103ae0abc27c84930062473c2a3933f0bd245fc0bc8cbb0b2a38ba157c51b044b010477541d789f2056424980310da2473c8bf84731aee061c1cd415982b2075c110c00f1d25079ea908f8283af079c0ac847303ae0e6c95e8e2c83af079c0ac8e2d0052075ca538159001e13e49bd94a50be214f45718f3083cf42040ebcf8502b308840ac82251f3e003c0f38f9d079238c42f98f9f0da2003c27c84730ff61fcc3fa8841200e226488f85251dca18242618d571aa6053406695c3048e09048528e6f03ae08340cf9033055d17ce3639185012a)))) (q (q (ReplayFast.packedGroup 6 0x401c43d87f1153e40349129417036e06d4140860b04660ca236ac45f0bd24a8235fc6bf1c691b1635f91a90d120ed60e990e704fa0ed45568ab50e5a1c2235fd1891d361b149dc92e723121a248c490e70d7d1b168c48e9b00823ba401891890d12025c3f986c3a1ce053490294271f26153c7fd856d1e46064c5c846bf84fa302c0e992051822151c45190848d7738a41cd8cfd0be23e02051c0a321c11ade2a381128d6b154c9dc8f088d67126498746a99dc63d4c3548f96826715fc099857c8c93112432492088d6305eca0446a988921aa2357c4491eb23ea4354c64922e1100e3eb84030f9904ce29f81328b8331b40148e308b2b17042ca46959c9e3c149f48f7083231aa434a81910d57003c7d146a98d2a3754183c4a3060d11ae2aa84eb02b211aa1aec05706b91a9e3ea91d5081e082234ec26121ad1a56978869488cb0674850825f09221194291880d08e11a5e1d581c9152d11c6238918d0b49170685185c126311a5684081910d2a1b4c07b86970d391a862c784eb18591a761cd869b8b9e2bf234bc4a100b60c1e27583068d2b064434a84b70da613ac873855526f609f41ba857f19f215d42fb8ab303fe23c439482d28d2b064425084eb25ee439c2aa8159163e00442a2827d06ea15fc67c91a510c63bfc102833523a907763eb81dd0fa91a3e09d8d4e832306447d345d1a25a4aa2116cc0b173216ec60a421f83922ea20c8d2f10322420474d8e3523ce1fec46892f7163e00442f488630d1208b20c8c689096e087c27594a70aaa4dec23685ff002a06441dac1d321ce09f418d8aad156a2a8c2e888b11629064687381590afe3e4c13e81ff260206421b4c045096e15fc2ba81370aba01b4a97847e843f420407b821e86ab19541aa83b521590d5632a90ad0556236400d80591a26556c86f421f896e13ac2aa85750afe23c4094854102a60cb41b38369057247541aa87d483df087c30b81ee86bb15a40f740038ec62c54aea835d00050ede00f83b68693316c3478763162a31641a4905518511a261328e9a8d0f094c12694d5058517c62558613173e18cc11785e90be11a0685f822384464ad2336c4ab028e15a42be466987b608bc144826511a617a431b8605243a235c46e87f5101223a2331c38309ae0d7a328c2892439154e01a9002885709f41af8d0907f71eb41e6c3cd0fad0d7e255848716be50c42b286170c221e6c3eb842b086a0d7a183d37b0aaa4bdc2fb85ff02b233e42a2872a84a344b49da421f8aca2b6c308954f0f365612023c2650d9e1904144850b11a60f6c81290a3223e4c64a2e86a7043e4ff402383fb065108e60ce830709d6094411c809d0aa646aa1a9c513013a0d4a325d3190c9320242a1463989422dba31ac02d09325402318c2730c5f065c2c784f12152029485580f5208202d41b8462daa9e3742206c4f1081a1ed40d0827b09b248d41ad86868977483c00f84ba8c53062c8f8462581e62bf2310c64b20f5187624c90968c37196c11485ef833e17ba304cb1721ad0b7e13682de8b87142c803869517810f8662f8ba90b86315a125c4ab047a092a193c1111f6d0b6e16d8afc85732a7415c832707c10ae657082b9157d179e25683d287272b4c582839315910eee24c83ba8b8b13c42f342758b8a09d22b7c4fd1b4d12ee390856e876f004c1db441f9996107a0acc58d02b1086e25d821a8be713c45eb41198eba0462176c4df05d917c624c8c7688ab0cdc22a459f8dd2167a1c8c659072101be239806e8bdf12ac67f456b8a1215aa293c4fb0a4d176627887ae8b2b023c78e458baa4e32922c4c50d242515be38c8c048a9b1d549004389994e0e2221ec4a30879150e0478ad488ab0d04aa843e185762ae21e9c14d08a90f261cd8f76876f150c099c1330ad90e7e02b84ad20a10b961d582e51db50e561d58ed703523b2a1afc057047a12b412542db955a0adc55e42798a26186c243824ba28e4c941a34211840603da0dec1bd042108f63ae954084772274565838d073e2b02118c39516a22d1c5a44211aa26451c8f041b18c9206c410886db0819084611883c90496371c6e183d303621b6c1088273047a0edc11d424b836209e4324851307a60b6c125429f87c60f841af905484970f4c0d882790c9253fc27a927b053e092a1e7c03f0a12505c3ff901c85f7448c79e42db84f6058c2068ad90f6a004400a82db01ea30ac358848b091e15bc355424b8b1a13d413982ed21ca005407a819d254906c61e9823107923e8474d8e350a2600a40d8829f1dd200fc12587b5079e03546b3809b10163e6c2a682f884970f4c1e48e35053e3ba401f824b1d363e241188fa103623c8c0148f9305f60f3e3f99007079d0a7e1e482311035092e1e48d6704623e8432d824b0dbe47ac14f84968ae7063492a454d84be33d468b453d80ba4ea493780f68a73435c93a95450fe60aec59e44f988860822270c01508d9125e983805f1fd62e7a23cd2e11e7d072e0e580bc87a74ee41e9447782fe173c3c988212b150f4e1e482311b860f4a22ccee304c23b821e4c65b07910e461388390884f378c0848e02883f13d41398415031e029220ac4f50a990a5e2f4846084f309e46d04231847a08c20a2c58f0285022e0a2808a847b244414b823d02850ede0cb84f12a7908ee2788273076e08ec0ce80f524ad) (q (ReplayFast.packedGroup 6 0x3aca123c6d3051e09f41cc8065048e0aee605839905763bec4778f3485770e64369800f09f646b40af8b4d03ea080c0ff8b9917ee2c7420b87791026221c24d42478da60a3c13e839905ca2e640fe86d3073209f45fb800f048e4ee47e4424783260c0c5a641b5a772571a057cffb0fe64efa051c02503223e6a012c025044a010401280af036a0b5c91580a305760dcc1d586d105b6003c7148e571c32397c2e782472985028e05782d7245606d40208025001e0b6c7148e571bea173c0d780a31cbe091c0d784fb29320bbe0c38c22848f184c28984911f5a091c54a42db893200fcad286ba85af06d401280af05ae0b6c36884f3001e0bbc1a98faa85df395c7f08cf10c0e4e5216dce3709f600b424c8523239e225c2a39007216e476479242d7836a009405791a9001e3e8c8739361025b09f42558efe815f00940c883ed032206d40128dd5015e010409682db2772041433181971f2a0eac17786d105ae11dc7a742ef832e0eac0e485a917510b6e6ea80412ba64ee4257842b1dfe4d847ad87ad06be173c0d784cd05b62a5488c82ee825b06d401286aa80f3130c03c84dc8217173c05140af807a46240078ebd156e00c404b87f3029a439c0ab94271f2a04c40968ffb23023d1a01ed3b9095e0534902866d1762155c240824122d242fc201859d0d4d009601e8025036a1b4c02080af2456003c77384ab15fa2bbc2e784991bf502be0858191008206d4012803d001e3b9c369819d09e602ba01ec10b036a1b4c012803d06e7010491582bb0d2d00f60c881b502160094020803c86934764793403d833a13cc369803d015f02bc12bc4ab036e05ac963866d21ce0d4cad591d5088209247fe8343262a485c169416b895618ec6e28c510c222cb2057c4ab036e19b427994ef0b221e1c3d28dc5013b4b1c11783532b564754208844104923ff41a182150bd244b412b825f21f100f6007808f089200f42c090eb267a02747d2403d801e4ecc2a38e3319e24e52012c025036a042c8c4805b0da601040c8803d0b9e003c2618afd0692316c47a88471dce0414331809f05e6302c6148263290100f68c48ed2804b01040da86d3021600f40c88024807b4624a0a8696804b462402d803509e61b4c27d83730b9e06bca00959f1752225c01e81c9200e163c0cb9459216e02bca3585a70e86153c13f914523764c0c012816b0fb50dce8c4805b0da60e6c08293b9032e027c0e483ab1e2a2e642c382630cc61aa2085c1b502160dcc1ba8386871b00fcacf43878082574c36986250b9e0e6c3598de686eb1b4c27d8265006231b4aa3913e86e706d4020810b2ba61b4c1ba83731cc6173c312437380b61b4c27d826500620dcc6364375836a010408595d306ea1b4c31285cf1d090dd602d86d304ca00c40c083739566173c215839a83b71b4c147410ba1ce06d4369810b23520a3a085c10b036a01040ed4337801e39b20edce6500620dd404b87fb108213ec09384910da60a3c13e8c0b00ca053458e833701aa2d340fa820305e62e645fb8bed0b76076c1c38c1522aa2fca19bc14d0da60a3c1ba827d03260cdc5a681fd17ee0c0c771434d84fe435219bc1932302082485a83bc821706d43698041021646a4189d0e7051f09f41ba8ab282170cdc873827d0da60dd45598375029a2c741478b99213607d40858b4c851f053458e8c0b00ca06942dd8c1522aa2fcc189820317ee076c1c68387051d0c4e0a68b1d169a41ac220810b8626042c5f64337a1ce064c369827d06ea2acc1728b9903fa09f41ba86d317ee2d341ba800f0da60c0c74a8f9100ae12b433493071f2d0c0e1d2839d051f304c1478bec85cb0694109918103262fac60585b50b76301c60a83b70812492c83584ad088209e215dc04124560ae20dac1b51f4d086621d811a836b0cdc0da8219008248ac1a682b903920b9454b8f590a1244747c98419151e406c8a58a8b14e60aec0578801103204eca9c42b989e64c4c0cb8013014a4da4820906905720d04124911d228a0c0a1a6c04124561124344834d03920b945468a9704fa1eb454c865f06e60ed47f49219007e37ca1dace7f0c12385a1b9ce270c123a321a6c689008248ac7ac81af069a0d7686482b902562ac215cc1cf0e064b1c15c434d9f2609f420c8aa7228a2a3210cc1b50322086419b42b988160ae2181c24d0571091e3819039039d0866181834d277204140cb8f230b0e1aba082cb0700ae13cc01a84c3230e08645ad84810c46180c123824128624f1c38d86570bc21c2c26b835d020a0dfcab083730a690866261821927760b4a1a6c4c3093e120403c8179032e3e8418b8f2280f313cc01a84c3230e01f403c8bb1284e04cc1a683b705a61c2c2f286328607130cae98689076a11cc9dc83e306061eb41fd87cd08064c34557430380ca09f41818ab515522a8c58a928909390f8e9dc85d30f5a16943eb87cd0806155c21a924b0f860c641f187230855174e344827d156629fc36793831d850ed67ac8e9b168a3e820dac1b5066f01047744329a3520ed2031c339066e018c1a641b5a1ce3e4c13186c509e61afc0da84ab06520d4c7d44329819244a45e741b786560cdc38b8249090106d6016819d09e6560c6b18d671f420b4c0da92090192200430288730da906d62e98d611aca00fc01685091f52183c36a887110f2) (ReplayFast.packedGroup 6 0x2e1c1cd85cf04fa2ab20acc00f01ee3a8c0c88fb4825b3e0c840800f1d463d7c7da83630fea22640da940080d7095c051812d1d26266c5c3806b01e313ac2aa84a1163e33e40ac827d1dfe03c456d85dd05a607fc0fd406b970e13ac0078d7f0aaa4dec25b81590afe17fc2fb827d00d607fc77f412d801e266c7518d7b1c763ed45c390d70ff62344336812d17f652bc30b86811f7504b67518b87001e3ed4078812c84af420412b426f8eb6123212bc0a3001e3ed44cd803c81473edc8408e3f01463ef4088c99b060d028e7538b8721ae1fdc3f587f310f600a4280855506d1027600b8041013a574c7c48e93170e003c0518191022108b65df87f511321fcc803957f09324fa4a1d8f6682233d8477994192565028e5c384c30af1027600b80a30139040e26694ee81473a4c00784fb008211247c1899b170e2efc3f987f7200e21d405191a9022205e40c98103045a37fc7639547276219743a7422d815e383c24c939525ba17242558b0315e104468d48b87177e1fd4018800f0082064408841b78bd21ada0c8cb870259055e24c919c822338f4088919d1de5028e00784571f06028c01e81039de602bc79640a388ae064c2c781b9007a055a04ec0171d4e2e1c19480411dea3a9c5c38bbf0fe6115c4cd803d0d8502065b58bbe804b4ee42094017832200947ce80250322005c040809d196e06dc0518103045a1b4ca0088990b9e13ec13787ad070616045258a4d18ba302c3328854845b0e6c0d0800f018a13cc69a861117f5040e04e8017032200940518081036e32dc11681028447173c228940082073d542e781030da60e64605809f15f9040e27986d3280222844138897111e173c00780c509f60b4c5258b7d0206145402e912f0b0245ac1118fcd2b2a3d0a116c0a3013a020400b8025032208b40db41fd8b1e13cc0fe422d8b1e003c06284f303fa3e62108c51700ba184c8e4848f0d7a103cac741fd8a2a44bc91641b781ea06dc7b8869510020ae440c8478836f1b4c15c82ba813b020400b80250322028c04e90e7018e067484f86d3001e2a1c06281fd20f64ea415184ab24e206dc85241fd9e7a060c7e4409d813a028c0c88017004a0204007819d09e6095c7cc409d810213cc0ce80a30322005c01286d303b653bc3d2878726fa163c0dc8beb0a9e05ac255809c83b7003c7cc4081802e00940c880a30da6076c07b80810d363a2a040c191004a005c05181db04ca020407b86d3127e13ec2e083550d8e173c7ba95450736149c0fbc4910c0a2b6a040c6d301ee0aec1ae86d31f9602040fb800f1d163ab4759940108320d349d441f78da624fc27d81f702be026424887f5113250041cd8e2300ba2b6c01490ad0c0a149c7ba41f78da62acc00781dd275209fc1268ad3230a1fec3fa884111320b34a00838b1ed107761cd818b1f91020636980811d1637bc1c68e6a8103461404087fb0fe6173c42088db200e34a4692839b1c463b5c02385c923de3dd20edd0e7045a064401281db0146005c0ee81fd05ca003c759805d0a2a493415182a7197a32fc9b391d5042207dc9144223949a2fd20eec22d032200940ed80a3002e003c7e586d309f607f4172817902be026424887fb0fe6234442088db03ba24fc0fa907b27522b6c0f9827f0c0a29f4165921d1b9107d679e90d91fa90776248821103ea088c56d81dd2391088e1118fd485cb3f2c36991ad05b709f45a6422d83b6028c01281910459094e2dd8b32845b2c6c00c858f032606e4aa681bb17d63f2c369838106fe45243e1822d049a47240078eb3018a06ec1c0837f2292094c3e182db0a2a459422087d485b706347e441dba1ce005c07881db01450aae42088db200e011a129c38106fe45243e195c5170a2ccc2dd8b7c83fb0aac5b4886e8203064c2c781bb03720d2a062d54f1b550206132808081670264129817d16f63cd2040c4fb159e4fca00bc0a3004a064400b80b3018a13cc8c491e5230e51840bc81a104be1b4c00781010b9e500444f88a11082209c04085151f92565479e41018aa60e6a059c017014600940c886d309f6003c08081fd01660b6c2e794011132225c3fa888f05ca3acc73d85152aca15745af42e5a7ce3c7a16dc05b073614541af40b3820207f427d80b30b9e186474b40b3848e1b4c27d8ab10026163c363837b2192066402d8d2b07363a2c3d685152a8a446424884d307de02cc29a41fd84fa07f2129ce8b16f63da20fec2470da6302c082c5cf1ea9040636980cd0625005e080803528b6028c007810123121b4c01281910732005c0e4839505762e6404f8b33020a040e1cd8fc902fe3cf200bc0a3020200940c8803528b2163c0cb91bb002e462402d81fd228a073c19f840f080e102c9b4825d020644b43d287ce83fb1b4c8c4800f006a51642c781972376005c0fe84f32ac2094c1618519051f065c08241fd832e19548b994ff07363c0c7e481af03122cca080c0a30da600940c8824703fa016c079828f15660e1415d81550b1e06648dd90c906f62ac45438ad3020604040e7833f07ce102c1b791030fb621743cd872d121a572458242bb83920e5454b424784ca3a5a0fed0e70da601941cc827d051e272c12381fd057639ec7358eb905af161c0d9864a85770e6436982ba83fb0e64369819305ca2e640fe81f90d4d091e00782472772))) (q (ReplayFast.packedGroup 6 0x462403286c7012e4bbc3fd849b11b6220c4608f9f11a60f6c9fe8650820705ac0238103036a4624044806702ae015c257822d231209f409784af2312019c365814d240a2ec42ab854f225a39940f78e9d1d3e3a5406185e927761cac0d6940f1ce906b60c9838127964a02081c1b5008e05ac0448067035a015c2578103045b067c04e88cd08761eb411e8489036f50c429f86270c2e1f442ab906b073e492c207801505621f6a081c0890d9605ac023918900ce09f409781ad0062025c3f990070ff62104257808d089205349028bb10aae153c2a3912d210a17a49dd8fb322da1e640db8eed1dd6149c9fa86050b0e50c408183f0836f1e64902855706360534a1381b705124c6416682cb034a1044117906b287e166c24182c2836f3e5c7d580af031a3c9c0c98381046106b60078031156e025c6ae8d591dce3e8c0f68fa4808f3e6c02391891d35011e0b581b5008d01fe278819300fe1644a7792650aae1e72023d189036e2efc0d68473008e3e9a0a5c14d0112019c0cf91db041e10a40a5421f84ca4212101c1ed23c507f613281ed012d07be74f82891cc907b63fd82ab0fe506ee2f49238808f011c77441b78d123e9a0dac6ed011106b67d08ee9044e3ea20b5c6e10111055e0078e98808f1fcc80387fb11b621046b08d65035a011c7d4414b829a1d34ae14139886610a41a340d9806a2c1c8b491a68113009404480d9083d0406a7780d48113009492c808881e3553c0668620811303c42568025036219b40a68bb109e21ea43eb87cd08061f0c391877f22d2057404440f1804a196c078822903620534261857d0afe2ec429f856d0a8e0cf41a091d522c6104411784f10f5211a42b095ad0f9a17a433e81790406097c92593d5010a0974013827f02023e1474b809b20620b1a080cf6b08c621dc42082c71d2503c6012814d036213c43d48b37098615f42bf84030f9a54a429f85470f8617a42fa872305a656b40bc825f1d363dac7cd40ab8806346a012c025002e3f0c01b80ab0147005c01280371f86028c7b284c901e239047dc8d851b1204040248f308203003c1478fbe81473f0c05180ab8072003c97b8fbe81473f0c4cd84c91f724624720819d09e6362c16990e71f06028ca278f3081471c4c392800f1f7e00b424c8449007e13cc27d8d8b0b1e42dc88a85471f8e4e548e7887110ea401c2e1889b015616c45524037802e00947e18ea9006e3d940078fbf0146390407b80fd1e6203c42aa884f26c206d2078cfc30b9e13241168fb881473f0c7548f650b9e266c84084c91f723fa4ae98f311d52003c7df8187150a10ac0cc9361155900de0128017006d00f60c981bb0202052c10340379f86266c0078fbf006e4204873936101e100de7e18ea909f6266c2648fb9006e39048d490e7007a2014798403d9f063aa4018819302ae1fd422d4037801e00f47df4025804a4bc401b4079874607b201bc017004a00dc05180791ea204e40b58e3b036e114c6bd81fc836f38ec2e78ef101ea06bc01f8afd152a5694ae381c920d2124409d8513032e4f0c0a98a7a82d7173c2a98ef1035e4ee414795c7043d04e600b8025006e028c03c8f510b9e010409c80f509562bf457486cd093237fc72181af0a264c1c54a93c5039104e60208449002e009401b807901463d4427d899b02724ee4147913912063b1a09cc5cf09f611cc0d7866327723e0c14781c917522eac3668f33031203eca0491fd1156207c09c813d07f2158a051c0791f6e010477a84f31ec6266c0518e3f005a00fc9f48801100620643f5813b25c201b4797822f032e05aa051cf631f6e010477a850908924ee47e2864128260a3c797407980d63d8c7db80411dea06bc7de932710061fac03c8e3f064e34e203ccfb700823bd47de8f63035e4c9c400881925c23cbc0cb8078806f00949788037002e028c7c2412da7520a8c09640a381463e2402081ef09f638b401682570a42226444d88730fd64e540db845e84af112412b8ee11f1a023c01f86410ad652a212bc5f11dc107be24c8e2c825b031c83d92712149028e7c4806b801e3e1a01bd189004b005c4cd812d014600dc74380251bd601ac751800f026b0c1c752406b80821264027c04f1ccd00960078ea5004a04d474385cf0082189201bc0a3025a01ac00b803703dd08b60d7935c83df03dc0f787ad045a13ac2aa84a125ee1684008854509ae122c244856927f21f5c21a8152845b266c12b85cf16022bf433586cd045a0174983893c845b12ac20187d7086a09e47dd822d1df1095e7af8e1f0082126476a85f109563d9c3668aee83df003c07b839b1c7a173c07e8256806f028c096806b002e266c15c804105760b9401b84ad16de15a456d954f00a207ba172c04109f63d7c2e782e5255a1492172d3b912790aee00790811f690ae607982b913361eb47a885cf16021894335842b15590ae600780f307363bcc84085cf001e3ed47f482579e5a06640c38a8483231b34a8b412d80d6005c75380a31ec604b471f87ad03223edc27590a70fe6401497091191e5d06467b180411dea056601f92be825b3a9c0ac812d1ec6010477a8fe91e5e06643d6884f0a8e061c91c8a870cce2a220acd5d3025b42047db40a3a1ce01aa04ec4cd09ae377a035c017013a028c035812d01ee05647498b87032206d625085788323) (q (ReplayFast.packedGroup 6 0x4fdc21788991142423441380790cdd040e13382f6819b378c0fa8df680e30334038810325e213cc0b98197033a0e6c00782fa820740b4038c0cd23a203344cd807125e2040c0078f028207146c007810308f63f4a081c00f1faa00fc366919507ed01c6066899b2b02046c0388dbf1e123f6c01f92a31eea04ec378840d0b9e08f47e6407180e2065c2c7929f1f3901c68ca8395020613f48f48801100620643f5802b028e00fc255813b00da08bc03886f118a2103409d803f0b9e448c36081891e69051e01f8f731e2a0c540c195051ed1046eac08ee51f3e465401f86cd2b3e3d52081c3c71dad03364cd80cd0206046c0a394af001e13ec28d81b1018a0a84014926b0dca0e6c07e85cf1e7a05dc86b90950ff212444128845093e077409d882303e206942088ff90faa01640dbc7c11fd612020bbcfd326a23c620a3c99b019a046c27582a10dca4dec0bb8298823703344cd811b0296076a08dc103019a266c0a381b7073605640078ee682070334081899b023606fc0078cc309d64dec14cc5f70bfe0bfa0dfc4eb0542472497b801505420eb4a1e93ec8237266c27581bf02360e6c0078cc31cda00fc2aa85cf2b4a124421885f7236a0b4a08dc337294e003c6618e7d01f60aea066c99b0572033408d416d8a2a1314457816d05f1082ea5b8f94819b003c7cc8e97019a082c7ba851500ba003c062802917f612ac27d861716de03f42e785691e8645bc19694472a2e062ca5b8fcc8417082c00780c50a2a09a637882de84173a5c0668f9d098a069400780c50052146c320830f0d9a2fec255861716de15a41058f69296e570478a420b84ce430c3c386fb2161033600781d3019a003c8df820b26f23f4a105c00f00521b3406980c504160c4c7e4420b886e067c10592c903823fac69f411b85723a5c08d8269051f3c247ba81af030e51da134ce9704d20e1414782e51e0e1bc414c42e580521b34170ced709fa020a147c2691eaa4f4c1c642699d2e146c07794fb001e00a41348f031e0e3bec25586410d9a099c14990c30bd21e1c37d8bb715660b843eb4269807e09a424882e5051e1b347b9818b2b190a3e01f828f04ce567c7b9428fa1ae1fcc803828e85cb3da41e88f94851f0a3c9f48f72851f190437d828f156509a61728db51b723dcc7ca89090c51046e15c8f9f26f23b9474b8f9d063610dc6ab880504d2046c78f431b8d9a00a43208f1929f10c4e320826729f10b9627e80290d4a52a413388971136365c6c9933a8573266c15c82e5062612dc2aa86fb08d615d42bf856702a60cbc12191628627529c2aa84eb096e11b414a80d300220054aa5901909ae13648d58d050b410c0e0078ebc85cb0b2c15c402396de1244a5e80228597266c28a954f087a4ed42518b6f057f2c7c2b285ff225907de3fd87f511b6226490e81f729510ae64cd81110572003c15f8ee7007e176c00794a7059620147a442cb93360b262aa800f096e4dec67c85e90bee17fc149916d171a099c7c842bf801e0afca528f0c857f0ae401f85db294e003ca5288051e8d0ae615c8337001b00fc0078ebf19861904366959f0736529c73e9219001a0aee65481791a0d0ae600794a51d790a4ea6590d682574324558829302550ab6a278e8285571b34041428f8df600a4861934d0f0e17a43eb82e1176d09be3ae826e84f317f496184a109da366c319875b0c2248ea095c12b039d095e1d58a9e847b0624360423b8a361b2c0124231845a567a01bc6e1006d08b628d86cb006d011e27f8046841b003c72c41fb9e2a0c3c70c41f59bea0c3c6f341cba49608ea0a3c6e908864c0c25b87d50f821ef40e585f703f6051c9b38feb0c2a54220e5c6e908861f543de87c1096e4c0c8698633028e183cabe41bf933606de28984a1090e1b94309846f201e125a0dacf0f03623c320d6cedd03623b7a0b5c26b0caa44ec0b98169181d053628a805d0ad2072a0a5c513095604be24386b88207003c8168eb281e3492c3ea40cd9faa46fc7ba401f994e09c4327814106f6096c00f8215042e0ac4a75833f065a102c57a920f09a21ec45a9868c8187130c37694f322c61a0c197833b057d028e37080a2813b1b3c1e04089a10200f604486ed013a34ec01e8f84813b00f47c2918901860334007803d1f0e130c0a68bb1033e022403393b90afe10ec3d6809d036d033604486ed019a030c01e8e93006200f404486cb16c64bbc77040cd807a3a4c061803d011209f45b18491029a2ec42498f8300ce15fc2a385570a9e42142f48f8b1dc23e1c89693bb015e179c0d68f1a818700f47c44085a5de5514023c4fd1df100f60448067008e03c402380cd00a242b488380852312022403386cb029a130cae18bb1007a1bb411781bf1a763e748ba93bd041a3ae47598e7b04fe1044320844b0122161c1648843112902160da8047055a033402890ad2312022403386cb1a763e748ba80f1220e1b1c0619545001e025c24880c50fe602140098b1b029607d413e8922818734ec7cd404781121bb4081816b231204bc75c8e6b0512011c65f808903b612bc03386cb1f3a45d406183210bd21e1c9dd822d033e0274466843b036d08b68c48e6b00ce09f48c48cbf095e0f4c32c81ad235a504473d412f81121bb4044816b008e040c09741b7836e2d7a097d18922ea3e7477286cb001e) (ReplayFast.packedGroup 6 0x4c6a024c0430236266c0238085009201748e884f3032e163c13592f50026004400a817125022d2c83481cf2a3e0d1409884ab091a18447d9857a80bb010c08d805d008e266c0a5405d8086017408d404f8a9e013a02ec049010a011c021806b1c3a01742e78e4b09fa37b4018858f02863e54366824f2a2d01760218de900d6010c28d8047010a012470e814500ba01cc07781090316202c3fc88250922062c2e781af2aae2a1454a841102ce0bcc5ac407389f6378c7058e090062062c2e7819080bb146c05484c5019a06940e2818b10161fe43fa88251132173ca0095570d964b6a024c04700860124007902d1c6501264cd806b0086011c042807300ba388463f8c831c2201242eb405da3a2072402e8f151c3637e41d585cf0842386436686fb175101768e884fb039213cc224826b016205fc086816b1cbe382c02e81a70b9e504c44b8b970cc250020b5c17f09f611240b580fb0b9e504ca04869f115505ae4818e08816313ec2248dfb1c560eac0c1923f0c8204347144073801e0214023804300d602c4039902d073638546f88fe91c0901ce04280b1008e010c0358449133601cc0b681d502d60704708416d9bca379c6fb8df50122161c2e78bf482d711240ea818d10161fd444c816b1c3655cc70c416b90161fcc349805c822313c408640b1801e0214023804300d6266c088902d073638546f88e4709f606145f085870062173c3f99517111e1b2c13a82af016245aa088c085008e010c035800f02d608341cd81111c2905ae05484490a3605b406681d502d6386c72f8be106f213ec2e787f30922223c6b88b6e83ab02347158e211e2a38a427e86410b0e4a1c9df41c18d26392a0b5c51b0d2607ea088c6931be102160239195008e010c0358085024637a2042c0431c6e011c4cd807389e209b4086405d8f26382a027c4f10f5256b427786ed04be19f41df40479c5a010e02e851b00d6013c22b80a30a36013c02e802500d6044427d84990d96148c44d87eb008e18d401691cf0e7a151c02080f5095615fc578813717de01cc0218ea0808f017428d806b009e0104016849908ae266c023819d09f6009436591cf0a4618d42a388970bd242dc9d985a5200e1e94042916d01464eec088408599b64764680404780ba146c035804f005a126422b84fb004a1b2c8e78547119a028c365851b008200b424c8457008e07042918085112e226c0b58b87200e1fac3ef8d8927a1044628d8041001e3efc77981111f81070628d80411d563aa40888e6682d7399c5c384c881a700549be8ece809f1bb402787a909e2266c0698b370aae153c948902281a71ea44cd846923622cdc618404f80ba13ec0358499038205ac069804f1d0d034e3d4851b036200b424c80d30d96148c57b808482d713ec27887a929de0404733816b1ced070602e84fb001e01ac24c81c11d4a06541cd94990b9e226430e87f504be202c33d818b0f6a3e0a0cac4fb020313c43d481010329070603585152a9e146c0d884fb005a12644cd87a90382151c2a78557239e56141ab86cb0e3e346a0e0d54f1336108a0cac49901a6418c405416b805a12648ec80fb036620046548831180504761b0907a82271fac2a385e90dda044a038c1b3030a4ada02ec07123a20172086c6f50f5254343459553166e16842ef81d480bb53ec02e40d3893234ca02ec07100d612644cd805d001e034c0868ebd01fa52647a388990fea202c0c5820a821b003c99b8e9881a7266c035807100ba0eec24c802d29322264439845d0a8e226c3f585e90df6044a02ec05d07360c8c06982950df6374c08681c109b20302086c29508861bec6e987d52a96492c885405d80ba46fc7ad405da66e126402e95891d09017602e810d023a0a8486786e5042104768df8e90821b1124a548641112e1d3c73a407180d601c4086811d0276003c0168499077652648918899113621cc3f5845d22ae01cc39e804302d60654762416b898e3b147738ea10312065c2558b74823b09ac08e8ed2821b01c4035816b021a04ec0e683a70b2d04360a292a309fe00b424c8f1503e21b2c0e68523239e225c086879283e313cc92d416b80d6550c038826b00d601c408e8f5b023a0e6c2798499022207c40b58f5c83e300b478a81f10fce21c4958845d021a490a0f8d00704ad0476279819d271d01c6035849902123994035811d007e126403894fb03e101c601f8499022256947488071073507c6ad28e8e823b4de4035811d03e2055a0fac019054a4d9a0f8c06b00e2110c98d86fb0faa439c3cc924b1d624e1410982ac823b1a44088844326361bec3ea90e70f32492c7ca93850426513c74041118c821b3427e84992952227c46d8b9b112e401c01f83f5039a1f7c9cb91e9023a0d64146828b109901c637285f080d701c4035800f1c7a044471d41dd8a2a12ac5b781818aca0602096c0c7033a04b20dfc1b1014506061ad84ee80d701c47c2806b00e2003c1658f8682ef0afc9da406ba5e201aa09ac4a3090e10f4128406b80e204d45ce806a826b01c409a8ee082e70a4c2f48b1e826b01c409a8173026a529401f822d2b3e20147b294a71e6105ce038851d1d5104d601f800f1336196c09a81111f8208c4164839a826b003c4cd8134828f567c000818080e3051c0388e30828f01c4088811b801e38ca03cc6410d9a))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c70640858162146c04182b3008202046fe40018162146c04182b3008202047048001021638a2000c0b10102021470c80690106146c1598041001e395c70480910a8e0004248803309e653bc0cb82b30082382464f8025245a1f2c069801900224f148c084850afa07e486d40d38c22151c24685710412069498c880110e648349dd4091810202c40428e190dba01a2042c06909e6020405880830a360acc020800f1cae38241448c9f193a1b4494d8801200e21cc44b94011c52067416993bb0066503c2f48f95120e118a000c6d109fa0b5400091ce81070124023869101dd008e0a68022810301a427e80b10a36126401680430dce0acc3688899239e42342a380812456020c2798085032e5304052878704be32b2042c0690a36010c15980b1010248ac02080830c821264373889719fa11249338ec48107020424c851b056601040078cfd1e1a1b2476e4081893200b427e86d1239e151c28d82b3008233f404093b30b02163c224933d01223b12040c2b3044901a604080690162146c04282b30da201040418de31bce06bc57f9318810702c428d808505660104368808100d213f4018808304ca19049888c6d0ff61fcc42088db200e2e6c069828903da4c6416681df18e1034e2e78dfa810700c405880850da2020403484fd010638a2042c00f010201cc719408180d202c428d8499008633f437382b3001e226407b80410fea020473686c91cc50206853812480d302c428d8085056646a403480d31bd213f40188081023a02c471b4081806202340c9800f0162146c15980410da213f42248e0918ca31a41328641262231b486187fb0fe6236c9fa80810ed217b42f585830a4e16bc456919111860a0c30640d38162021428d82b3235201a4020844901a637d46f282d71bc5034e27e803101a603f408ed31118da1fec3f988db200e428c2dd931881fb034c14480b11c320354a0840d3806202c428d82b3008211247048df90c820dac9884069801e146c15980410da213f42248499005a33f48e7854701a6064c07e8e6d1ce212ac2d2893115de2ba499e87c50f9616bc03440fd99fa00b424c851b0566010427e81271dd5034e24c86e711321fd444b8cfd0a360acc020844901a639c49348e6081a733f401684990a360acc02084fd23e2049ca3c40b18a3606c405880fd041a034ca9080d3016203f40078c930cb608a408e86ed08190476058800f01fa38546f8811d0d260e6a08ec00f01fa02c40698c9302d5034e069858f023a065c94f411d81a6012436882b301fa003c0588e470cb608a428d8df104c253c407b810081a7012407e800f0162391c70a80d31be204747028289281d047602486d1001e391ca5d82230735044e32780cc81fb146c08e80fd02262b640a1950501e9050e0a1851b036202c407e8ca30c35050e08e84fd01fa44ac013801103421ed427a831d19ee17a4365861f2a02124424584d70b4d03f608e80fd0a360124159811301ea115c327827302e2495c31785c5047e48ca089c5152a9e044c08e40fd81fa04740ce8049056613d432d82290a3606c43278273254a005412d8c2b080a0ac493b834300fe3b3c2d340fd81fa0472097d54f0a2a0e2208ec0b101a637a2080c4ef0dda033433e8ab281a7193c32d8229019b1ea427785f30dda17ec2fa825f166e45b41df40b1820204740588043019a034c00782b30736146c0d882730c5e448c7a44101823a0404021411d8162010c066811c81a7047428d81b1033a003c0698dd102cd034e016849909fa1b443738635239e22642f4854710e61c04069411d8932146c0d8800f1d7e13f401686d1239e151c16c86348163126408e80b1083a33dc43a86cb11364ffa058c11d028602c402182b3005a126428d816d01ea04bc22f85e902e313c4327827324ae05c43178ece82e3193ca9f412f8932146c32d887519e2226c097416d89f604740168499033a05b429191cf1132151c43980d3833a13c43278273254a034c59a416d8d96196c114856082d7067c0b3c65b0621050e08e85152a9e044e32d82290a3e044a08ec0cd0162146c0d88e9e823717a41ff41138a2a553c278864f04e61a349dd85d8820313f436883a90c6902c624c802d0162010a07ec515018e0472066c0cd0086003c01684990a3606c407e826102023f3c18e8cf70bd2441c17a410184be12643738113113103f6066810101fa0e6a080d0d70fea2264abb40fd819a146c0d891070201033602184990a3606c407e811b019a09840868f012a420c7406a882c819b046c01684990a36196c86b87f30fee1fd480387eb113203340ca812fa93206b208dc2b3005a12643738cfd0ade226412f867b0f6a116207ec0430a3606c428a811b025e098427d8101190e0eec07e85e9063a0be42c78f3a825f126432d82290a064a5208dc043005a1264373856f1132097c089c7a90cf50436016849909fe043459183f5112e0ad4808410d856e0b0479491d2819b4bbc2e585c8816313f436886e70c6a473c089889a80e702140248047008601ac224899b2a0a01cc0588de3205a379c0d785cf1bea05b46fb93f7112e401c592827f293901ce066810900e603ba066ce1d107612445b78adb0aca5014aa786110f360332077c7ad019b10e437d840323a902c628d80a9019a4b5c1ea40738922144c097405d8f5a) (q (ReplayFast.packedGroup 6 0x4ee427f8027000a173c0d7959f0a4a002c450882701623eec9858fcc8163009c00088970b9e12bc02b826f09fe190403b842f0e9e17a40488f2a800b13cc28d80010112009c7af8f751ed2001414492b5015b1e1ca07911b1e2901ce27f851b00020224013839b0b9e06bc0398525001e22847da8827261502469dd922c8107021403cc0010a36024469d8e6500f202c4041810b1d25020e28d800101123a1203cc00100f202b400080830986003c12280271d7e1b9426e40838d2203bc03cc0010a36024469d8e65010602c40d785cf0002130c1228e950312405403c40b18002055c9dc8e9e815b4ee4077408381063a12048c0271d2d00e621b824501ca00e2043c6d328022284413889f1082173c00084ad00ae106483f822f010e04dcab1408b888609aca71408596220002041d17900010206387871b0c06544203fc9331ea501ce013800f1f9101ae7ea804b1e11016e2ab8ccc80870004013851b007a039400080270a36047c01e403985e20a4404540378a565002013d0810001008e11782ce801b0e441be858b042a53ac1ee40018002008c0068e30804701cc011800100d600dc007804304ca00340138c8d1922083470281ed2309009e000806b006e010c132803925ee2c7c013841a8073003465083068047008c27e807e804700dc006807f004600e40bc94a7015a34f201cc00100d600dc021826502be4dcc24885e926d5008e01c800f001a008c2e78e248047016c01b8093000201ac159851b01ee01fc0218515004616440418b1e80ff0034650800f060e396201cc4fb000201ac0218619006f01fc0068043000201ac369800f1be200dc2e7839b09f6525c2328ff6806f003400780810072324c6478043000201ac28d84fb27e622844138085006e391c11c82b31c4a03d4aca93131c290216006800f0102324c64782dc806f000403582b30a3600da040c00d001e010c000806b0da63964040839b2306067470290a104be00142aa84708103173c006800f1cb2010c01c800100d6516c7238263266210ba03fd581001a318c1834077913e225c46d8069a00e165201bc19b006d012670082891c9500de07a8116801b146c021865b000201ac1598071009201a401b800f008601dc03f8e6d1982003203fc04900d200dc658830680ef00dc024800f1d32012403484a315b61454000806b0566010c32d851b004a019c30f8431114a156c09a4049a5e2000403580430566196c28d80a300924bc42798043000201ac369803f2b3e355c6a98f9f1eaa190490480c905120674a1a88010c0a0b4c3db908d254217a4338866f07321e1c862404980924bc40008ee480934bc4024800103b501265fd8611295e12ac000806b001e4bc406280430da613cc03f80c70552067488e812d00920c1403380771b2901fe5b7855d0c0a000427d8105000201ac02193f3113e225c03f888f04fe47240d285c70b0e003c00080c5245a3c7a03fc8db0002010c90e8f9e806f0004035804304ca00a404b87fb11a2024c0348037001e1b4c25b807326f613ac2aa85e90bee17fc67c90130cee3734a924073800201ac02182b30cb6146c038c6e1004900de021800100d601a403980710cb600da039c069000201ac021826502e501c66b7830680d301a4000806b0086196c0408f9e80d300040078f990086000403580690086000403582470566146c28a8e9723ce07dc13f91c90a7a06947f38f1e80d33a5c7728d551aa2011e0f691e68087011c00780431f4500de159851b006d011ea528001001e3e64021c047008638da023c043294a000471840438086560402340498a2a1a1a023c07317b2010e000806b008e010c7ce8229060d010e11480430c9e012413885f280933a5c327851b036200fc27f80a9005201247e68dbf051e01c403f8f42809300fc81288010fea435c12f85f2808f000428d804904520c1c114804700d201ce0008f9c80d301a42518d210bfa4b0c0088015277609bc1c8923a80d30004035812f1e1239ac67086d1005217bc170404983622e747ce4047800201ac114804909f601a4023849100e60c1c783407380e62dba041c5ff026901ce28a954f000208a47ce843d02ed011e0238e9c8093012400094a51dc9012632782292a9e145417c8c310589011e0148b2b2a89010e37682788003011c15980b108ae146c0518043000238e2023c049008e020c0f2807281070124077804681030acc28d80a280e7010c023800100e6083437288450091010e00080b108ae146c24c80430566020427f80852456020c0348523112e401c8f481a50122034e0cb858f15ae4c4a041c083007e146c159845700d2028cacf8e90810b010c0408cf1272a151c058851b0566000422b8069010a42dc048c0a309fe12642918897200e0d22042c043010213fc24c80b100d2148c44b900723d206940e681370106003c159851b235202148ec8207032639f2042c06919e24e542a38b090399020e01f84ff005a126408685388103000402180b10a360acc0208eed0a360acc22b80a280d30acc28d86cb002d0006058851b09fa01a4040808305661b4402080012456021414484f30122065c98980a50026097c8209369034a41a4126945f2a3e2a0470e81e114ed00060418001012201a427994ef0f0e163c04280810642377c25c4091810a020c00080810892) (ReplayFast.packedGroup 6 0x3e2202bc0011c69013e0008f58807b000474d403980023ea2013c0011ac5003e0008eb48017000475340059dd20006005851b000a06c401c8001007a003c02740018016146c00281b1001e00e4316865b0452009c00080c51fa900e601e851b001600e400281b1004e01bc784403d8a360004002800b0cb608a40d8803d001e18b42618bd5007a001428d81b10016003c058403d8a36000401e82b30112002c01c80050cb606c4739800f010606d201ec00b000a146c0d8803d00ae003c03c804f8c5a013a03cc08700ad01be679804e80af002c28d80050362000402b80cf0159015e00580390a3600140d880011ce64bfc77c403d801600e428d80050362009c0008f09019e3eea005c0010016014402b806f0986021402b803d00de00c499585cf001e13f400280910da2545c0c580788123015c037800f0002002c067809080df015c01e800f001600e4013800103d63e643688515013d00f628d80010016033c0448039000a196c114806f073632040ee400b800a015c27e80390016173c01e80310d2602cc36895171d8a062ca908ee28167015c043c03d0002021c063403d8072009c772400b800a000402b80930cb608a428d803d0016022405980f30da2321c080403d800a13c401c80270002146c76b92730079031e007800509e200e49398ef280af000406380570a36001497f80890105031e000800500ae2f4c01c851b0002001402b92ff01120e6c0078ef30da2500444c881925c218c476640578002130c002865b0452055c02b826f17aa00e473240c58a2a06045af40b38072000428d80891da902c60008bd31d7d02b65e98eaa813f009c00780c50a360004067808901260014a0082f9071222642c790930fea02ca039c7ab079900e6039809f000a01cc00587a90d962cdc32d822908d200e40e980a90a3603cc2e781af152a4994051c1c90fae06648a2409f800a13c4327827305f902466bf804e81070014376808280e7002c01c807303a602a4002851b0b9e1bb431240799f22548479040439f92548479e4039808600e403c839b0002021e02b84af010b09bc027c0050cb608a437693fb084630c402740798086009c7aa403980f200e436580430736020e000800525fe13d401a8057095e09bc32d822922561ea427784230a9e1f5c93284032b5a0d3c04f80d880f3146c0028039008606c474886d100163a1a01cc03900e72f6400240398086002c05480050a3606c47488e8701e60a243768abf000a193c376865b04521ea427785f319ee4a3c12683931d11002ea7d80058002146c00280730016000403c93b9007101e600286aa8017146c000800b056602240028f5a8073002c002803880e7009c1f6403982163eaa005c0390002146c0058d3b000a01e4049803100e63bdc27f81870b9e08b4a8b407380f200e400080730002146c0058d3b0212091424890a70fea226404140738016146c69d8109277212440394083a8021b2c048407980f200147c54079810a0004002830300ae12b498380738df6020a01cc0051eb600048bc80050002146c0448f64802f0acc00b400b804e3e74002c0010a3600e469d84fb001e002c056800500e600e401882aa80e70004002803900e6146c69d800b1da501ce01380010a36048c01e403980f20014039803880f3009c28d800100720acc0448f5480e713ec2cc40398016009c0f5800080170014005803909fe00c463685cf000201cc9dc8005001600e41f287f30ff6236c27f82b30a3602240348f5c80e7001400586d304ca13fc01c803118da0f943fd88410fe6401c28d8001056602241cd8079001e009c039407985124c640ef82cc8073002c27f8005005e31b42e78005004e00bc03c800b2622146c00082b3011234a469281ed27723dd2005c0050072021c00084ff014600c400782ab0015028e28d80770001021e01c80271f09020e0008245004e020a01cc001010e001401c93b9048a0de424880270df6020e5db844700ff4c540554039800a00e4041800f00fe173c36681468107000401391791ea900e604380010e3a001400784ff004e3c646ab84af00fe00e436680831ea9021e0078f87000a01e404383788123009c26e40878922000412280270df61372041c1af05de500203cc00f004e3e6201bc4f32235001600280830476000403c851b09e60244051800f010e00dc69d80ad98323bb201bc00f004e000435a8fd51e06173c01b408780f2020c11d80050122028c279851b000200d40138641010e1124a008899112e42343a783f10b1e065ca2c825f26ca19ca043c00f004e0004a0088991032021c2a991e525c23cf2043c00f000200d40138f0328b6021c77d40a38106001401380010a3607ac69d8ee08123146c00080890736154c769407f804e00047cc93b91f3d0016002800109aa01e2005c7b91f0d0016000800b2772020c11d84ff00fe173c0d785251142209c0028f8d26163e5a002c083047613fc03f85cf0a4a225c000800b095e015c1378079000a112401a864102161d3c78d945904be10bc2f4809080ff000400593b90106146c0448f5d000201e4041851b0112028c03f8f53051213cc056832081470004041851b00ef02247a8400b8a3600040418089073608ec27f85cf0a4a003c013800b00e7028c7d2400b801e13fc03b8f86800b009c1d0800100e6))) (q (ReplayFast.packedGroup 6 0xee0a78457012600ec054864f17c6018c066414fa2f2022a024c049029e45e48fb8282829f012422b800b0152042c11f8e428093069c22b800b0566053c8fb80491c9654846c3831d01aa151c0dd404988ae002c159814f23ee069c32784e504c2116c47787f31c36401c9748048834f115c00582b3029e129c22b800b0566053c8fb802f1cbe4c443f9900704ca012672c821d1cb24c9c0d2804b0152475c70d81932302432410983b70092492c0c68b2e829f022408540838112020c085414b83823da48fb8e4482730754003816c816706140d6830f0369027e0058bc9027206c404f80fd0166002c10d8173100a4bc40d641498b5602220a3c80501dd027e0d880710016155425b937b0bee17fc04f80b319f204e415980ff22da421c0cf81c1015e03ba09cc00b294e02ce0058bc90165048625884e3210203b429740b3809e027c09080b3075614240c390a7244e1fcc80281de8167027c09081af0a12002c0c392bf244e012c35080b282434204005409f80164bc401e408ba3ee0222040c2651f0d01760e0826300dd014e272808101da14ca005c00b036212f4118400b80a6002c04f8055037e022c00788050202064c2c781b90a12047408b86e500ba110c0e087d5031a1f049138feb034a46040fa84f88117022c0df41079a5e363c080944f0381027e029800b00aa047c9f488010fea20649708101037e09a4853800e80170154005805300ca02a404f81ad037e3754084814b0619027e029800b013e06fc2278d2f289e03f204fcdd5005a01940b59597061a05240a5816681171b9406f808a801701540054061805a4c443fb87eb0fe621ec8038265007e023c282821d264e4f6c1428281024200b422481c710f6099424a85b7252a50941f481070466488a005c0530016052412a809300ca069c0f881232352051c04f88050a26184c98384ab018e3eb400c8061032646040de81a5029e18241078139170d07c601f92bf0792052c08241a781521254084806e801701540a4800a815b1254282802d089200fc04790b7006e151c3c3845d10ee21c443c88d1200e21ec0e387f1203a2a449ed941705020ad42af86730a9a19da005c055046e095402980ad0016051c04f84f30a26069c5c7828b03e102b6056919504d240b41e48d6901b102b681680ac846f015411b425781c2454211bc053007a01bc24a802d2b2e465402741a784de42dc32984ce82930acc03840db82121244375850f26a5029e07d817b034e029a029c05300ab143c87a405380ae01540298f9c810312fc9a9405381020a4c02a814901b6014c05491f71ebe321c12b826c82930a4c02a808101b6014c8fb8bcd1d15036e06d80532b7209e206dc05303a6143caf480dd1d66095c42583171cf5020614980550292014e0df812700a60204adc800e810345e408f405381b600d40294055810201c402a829322f208dc0b695b902d508de8bc82450dca0154054810909220a4c11b83c90a0a012ca118bb72ade070400085e90c0a099c0818f6b0fe6151c43d8350846f02a408495b902be222447388fd111620dc85387f7101e061c372824505661a44001817702a308dc5ef4055810201520a4c6eb01d2143c25f830b09a60acc38e8245063e05440a4956d0535020627284bf2261015614c807080a70acc4cd86e5048a130c823808116aa0154029919885332c4401e42938dc640b40df429183120e5a147c4e901c24ca2146d12d04dd0a2ea2780c68437086c04442838112021213ccfb504ca23bc12b8f3c84eb1c54910426f8b1e0b0a136cf15072a3f9a135c4e51e2109a60cb83ca84af143c27283b284a34c24a31424f8d9e0a24285841904c606bca2f4069912201a2095c12b2939084613381c0840f0384377841e826b3934722802f223e0984103412f805e084200bc6cb002d011e096800f025e04d40238142849b193c13992572465091e32094e6847f0424248847c847b1ddc134422d958e08b20b7c16f04e908ee1978454847356bc0d84231967606c2116c4f30b11080e6d48da50405077606a80948107021404181dd03fa05ca114c06f2412015a112c70d06ed088e71e8e57192232340fe42119c76321464481fd1ca1083698887fb0fe6236c034c50b00d1082e7a888d31eb508267168e3718f231d40fe42078ae620020fdc67f064907de8a1931883e3516c0e041ed81c6360437b93df082907ae25985fd1af9079632782f91862456a0f0d209100e236c32485bd21450006000938283bf0004a9c41dd800232520edc001192d07560008fe2839b000468841c9800237620e0c0011f2506d60008ec2835b0004760419b80023dfa0cac0011ac106460008d64830b00047464181800237720bfc0011a6d05de00086d882e7000472d417180023e9a0b6c0011fb905ae0008f7c82cf00047e1415f800212720abc0011f6d05360008fc4828f00046c141438002393a09ac0011b5904be0008db0825b00047eb412780023f4208fc0011ee104760008dae822f00046d9410d80023f62085c0011cb904160008f628203000479f40fd80023d2a079c0011e9903be0008f2281cb000470b40d980023d12063c0011e5d03160008fde8167000472a40b180023e82056c0011d75027e0008fbc812300046e340878002389a042c0011c7d020e0008c9880f300047cd406f8002) (q (ReplayFast.packedGroup 6 0x862a380468007056400192bf00964204719401992020002001d5b90032000c000890102b2393200cc09f0006061c017801900420184021806b21022adc1118ba5013501ae1018fd28087000c00c802100c2061c000800d005e024c054806b22e220043fa881901364b84130804280d7139409085550962420426b8d7d01da07ec2d0406185123702010c0190042000c000802f01523f5403592b903ae3d0c130826b1f990086000800d012602a40044019ab723e1a004d08117c9000eadc800900063e1a004c001120256e485387f3200e4fa47194003a14e1fcc80384570016000c00480190a8e0082023c6f32362135c0294021835e3fa49938f49235e3f8200cc0090006429c3f9900708ae002c0c38001247217a40d793271b9a3f843798468801309945a2826500120a1414084570016000c6b690a70ff220943fb88750fe6401c3fd8861030e00040178dcf0a1206bc9f48fe903563d2413584e51f9e10640f4813d20b6220c00c8547021e0ec457d401982be1172004d0a70fe6401c9a2400181020004006804f0007429c3f9900722e1000600c8021013e003405480010336042c086814d030e429c3f987f7200e203c122810900124c9c0af888b111220dc47e88e7000605dc37d81508013027c000800d035e066a000c00d00120414000800d0042047c22480a92a0a04ac0b58f150c82132a000c00d03820004010811f0032021c04f80a910161fec46894fb02d6042432082670922091437d863d0bd219d43c3807e80130024a7d806e80130024010807880130064010808f0152112485387f30fee1ff495f8009009605c4320854300de0424248815f110a015c0c88195048a1bec5db956f0902191c2c185e90c0a1cb422688ac8043420402b8019801a00fc95f804e801b006401080470106003401f902520121a72023c061008e0064037922f02e1018602380830c8200bc006803f0f2a266c03087fb11a202bc13384b709d64dec2aa85e90bee17fc67c95250ce902be00c802183820034041850b008e01843f9900723a609fc8f481a5004200640a34047815e011c00c809f001a035409186fb088647543ea88050812103c10980fc81ab020c2858019001a03540e481670512201442d80fd04be086459540d580320034041803f005e1e5403740478032020c04980af001a01940238157025a190408b811d0a1600fc017808f28464c6c3d2879903821e1c0c682670206489c42d90c30ff61fcc34c88d110f619d42f480d5024e1fbc2df847e81ab12ac9dd923c815f02bc006880501060064a7880d510161fcc803920926f2031a057c019001a2014a78810081070064040c09f00710186017862b01290126005810c80771c4438f83810975007e22485428033007c00c84e500764df42a785570b1e064c0dc94a717d641e46bd804921060a32024c0190076529c00f90791af6027c272937d0a9e155c5f584bd225a09bc29b85290afa07e410280f10425007e024801980762fac00f80188093139401d937d0a8e064c2c7800d20f2012424a94df031a51ac7c140498076163c0c981b909ca4df42a784bd009215b483c809f00c20694109924b165e06341bd8f8280c3142400692270c12018c0408fbe809313949be854f0aae2fac28692e9090e44b201dc03b097a0034402847d1e3500ee00f804880331394a7780190f5200ea00cc4e526fa153c2ab858f032606e4a5394ef013e00348f182650fe6401c54f81a504264604925877b00322cbc5ca818d0786368c7e68061225a4ba47e740198032153c272875d21060edc7d9826f0bc61c9a024c00d013e2014793403b813e3eaa00fc00d007e00bc2858795204a0a2440087f50076012486b84e5001a020c00f880b092a03545f594ef26fa1ecc2a78d6b156e44b497440839f3a0034a5388051e49012601d800d007e409440087f5005e54840ee403b801a12f401f902510021fd401787950d3a3e5401d82890a16435c272869d0566424c00f880b0c9e125406a92e91f2100ee27294a70aaa03542188cf922be432c30085f9002a097c67a916d0b721682010c37b10a6008200fc02f23a62aac40087f510e61734405400d810647dc00f80490106003437b8814801b003404f8e38801b007c006803b015e391c7c1911f1002206445e94a71c2102be017818d1c5a098404d87f3200e447c719403b81062f8c024401f801a0124041803b0016394c83c8e3b17c604d2006c08320f202bc13f803b001a002c02480a9003e0354a088e12815f012401d800d0016394c0418141015e035470983011c7502be07586f704ed0036024808303d60124041809f0962044c05780a9001902be3ad833306860924576400d994e09c43278551015e003491d92fd2542085c128400d84e2193c2ac879f0722003410a8c67063102be138864f09da52842c584e08107015c8bc80888093012401d812f005e1a4404181a722f2050ca5380e50aaa233405781c0834f0124017812f0d22020c8bc8172825f0124017809f010645e40854049a0f2012404f803b025e47dc7298e4304ca529c4778e1a809304bc8fb8048825f00ec8fb9079025e12c4017847d0411012604f8e5e8077053c0248123007641e40b941138dee4772031c0d5031a079a024c049029e38b2024c049005e08340a78e370077053c01d81db0225) (ReplayFast.packedGroup 6 0x4e0098057009200cc011809f007e02040cd813b2b2e4fa42488801100620643f592e100da03cc117858f00fd02060408023009d021e224850907563c54148923e8103000c320803f009200cc2248509011e04ecacb93e90922200440188550fd61604036822f00ff012422b800109e6000c32d86fb00b61202009c00109e6008c001809f015203d40099313014206840e0807f0516513c079824f1e2901fe001809f0216021c12780848027015c04f8039007e000c02484490c82486407780010026008c05480f50092027c0cb80d326d2025c20381cf026201bc00181e105122aea024c07f00460004001809f25e2012408f95c702ae0a248b880e5100e0404420858f2282030a03fc00100fe4bc4588814280ff00ac000802300fe565c248949700f101fe978811e80470004040808b004601fc81f810680470004040808b007e008c001809f089203540a69347018d03568ca8000811746248ca80848103008c000808125e2022c07780030b0e192403c408b8566022c02b407fa5e2055a011c0010046063c0a48d2f09e6163c01b946b0f0e0704037800304c601fa025c003009632b203fc003013e00e4114908f1959008e0c78003013e196c365802501be110c21691d480131124a094001800200f406a84a7004603c43d680a90006196c004809f0df201fc03040f181e202a401184a701aa000c32d800909ca027c0d184bd111a1be426b84d900c2127c2d3827d0c06085c76740f18152008c25380d50006196c00484e5013e163c60e826b00b614dc37c80ed00c203c438d860281e3420425f8003013e196c05486f900c2120413e860304ea085c2e840238046000404f8e9e8047000425380d51d26022c00186cf051219040008c1f0a1212f480e9435100e1edc42088db048e1be402986050822008c31d40e581f61ac206ac09f001b1bfc53c890109ca12f483c95df20de003406a918f0afa153c841400d867a0d0400640d582a64274197916281870e0c0e040538df21f52023c7a9135e0442013c3450666054c5d8401d818617ca005c22d0a1a129424340038002000c01e8171001606748c48057003a56dc077401d89e6513c07d81c102ca1ed413d836d0b4e0a7ca8c400b813e00e4000803d009e002c03791711002206402792e1027e03ba005c0270002108401e40038002002c74e80031d0a007437b88e514f237a474c94a5019a3a5a00ec00100063a140d7809f1d3e02a474981ef22e22004403881910824b8473a801d1d2a10640c481f702761ea45f186f31bd2014ca83825f008d000e00090791d2600048fb8de90056027c74f8509196a32c4904880310fe529425e86ef17c6000c74b8e991d2a1254548944f17a2181473a822f0c6e064c932400b81aa002c072806b1eb5039606a800b013e3eac7c59171100220640728e37279e4b8479240e581aa002c04f8fab1f1645c4400881927ae3e746b592e1019a3c941168fa28017528c00580e51f3e03c407080dd1eba38e40668be31f4903c60788fff1c7103c6a648fa5019a081c7ae40e581ca03c41038f5081e303947ff850b051203ac0708f551c3a00b49048801100612f43778be310e61fac43f8f571f5e2a449ed8495026e18142ae83cf0aee08bc2a382970c6d03ae25e94e481cb3ffc0728f8522e2200440c87a925c200dc78f40e581ca03ac9f4880110322f8c970813f1e4103ae7168c7b1c6645c411688012ace3832072c1af019a4c9c400881925c204fc70640d581c607b49eb94c91f3a3e8c8ca8f5b019a240471b40cd80661254acb40af9a7201b4248822f014f1be431d409788164c741584083814e52d472c406b81c214da034cf550c923872031c0dd0a6d017e198833d00be092a030c4bd0a6e29c4076863300fa090403d83b90265012e03488ca808f0b1c11780c28043026480093f0803b139c41c400da3aa0bac8b14003833e1ed460693908003024c054800d0002000c00e800116c2000a00ec7a10039006604f8f7a8007027c001800d1eba003405480930032019402380ed0042000c00084bd064a1bbc7ad40478042000c159899b00021bf400690f309b2012c7bc94a5019a011a025c0210032000c00680a90612011ca528f5a808f000c00694fb1ee5008600c800100ca003404980a917ca000c0068f5700021bf400c8003001a00bc04780a906123d5487980210aaa201413391ab1e2a06647a940198006003400c8e1c8043138c2aa937b0bd201aa00cc0030032008400680012386002c7ae402180020064001800d005e00840238d2d1a623d840fe8f790c9e139c3779250808f00048e1800d1eaa01847a8402180420002021c4e50b41008625f824514e9006602385e90006000400680930152027c00c9081009600847b38f75190e010a010c5e921020004025800d012602a4041806100c6008491c4083801a00bc0498f5f223e321c40087f50136212c0c695210295012e00685e92102082c025406b8c82025c3fd87f311a21fbc8c5867480c3321c113404b813e00040068f671eea350c6a08f81190e0494272821f043a1fec3f985470a92152c14288d110c2401c99383ab036606942c78afb2192168c3c38f6d02f24bb433a82bd0c86191411283ae808f17a40018001001a42047b78901001a000c04f8f7b0002024c0548f6111a6321c7bc8043a10a)))) (q (q (ReplayFast.packedGroup 6 0x6840cb8641006e405c04c403780c6007c0cb8037010d012600f81a1033a065c03193d7012e01cc02d803788321a3a00fd5750c8200dc224801f04be527c001802304c602b480b8086806f4f5c040401f897a018caba802d003e1b2c36790f314f20c948d5803f01c2151c022849501a601d200fd575000612f401b8063005a008c070828f220a2d7400f91ab275612542a38787009100de9eb84e90d2201fc03b803701ba01f469a871f0df21eb405540dd897a196c20c82d1045e1be453c84dc806f1124320883f107a42346568787006e499c043406380f6018c00240d5a3ee0012069d1b922ad033602a800c8123139429b906f231e07fc8d540478dee011caef401d8df2002a007c057001e00740e0400f801e015a00cd54f0121003e00280cf00de003c2a38019007a062c130855500f234ec08d8f6a81934bc403c40c78a2a08f2061c65517890006000934a815f000421340ad80020fca054c0011c11029e0008e0a8147000478640a180023c1a04fc0011ded02760008edc8137000466f409980023b2204bc0011d95023e0008ec68117000476640898002333a043c0011d89020e0008ce481030004772407f8002335203ec0011dc501ee0008dfc80ef000466b407580023b52039c0011dad01b60008ed080d3000477c406180023b7a02dc0011df501460008f0880970004701404380023bc201fc0011de500be0008ed880570004776402180023baa00fc0011dcd005e0008cdc801f42040078005019e06fa007c01d0032007c0028017019e02240d19081001e46bc69d401f802e05e400f802b003a0704130802f01361fe441287fb1082106400c8005019e02240d1858f2102014401f8d3b025a0434ae3802122821e1c13f85a109861334655857e807f001400e8019019e022401f80168057007400c8005019e022400b81a30b1e4204015811e807f46bc0d1401da102007403c402ba36234ea00ec01d0009005e00280172b5234ea00fc005019e42040ab8d3b003e46bc063401f800a033c00f908102ae34ec00c808902aa068cad4401f800a033c8408157003b540c69d4019800a005c5e98d3a802f420403c400580020012009c0f3000e0362005c4e50a5a135c19280e900261ea42d3800b0d22005a009c01d0026139429684d7064a0374005801f005600fc01a800109ca14b426b804300160c9406e84f7003e05e42548691011a0064320826501321fec3f988d111b6404c5cd85e90e6e40bc02580610b06161c2c2805b181601a462b85bd2322317c35182872496175423a8c3719c60892034c53f0ada0cc419e87d707f6111202dc5ad00b5018600086410fde21442248f0280b7139419280dd0952002c34885b10b5e028c5cc8ba7175a0edc92583fb0d59012e5158c4b10a216c42d68ba31992312201fc4e50a5a135c005832501ba007c0bc8035003200861328020806b0004732402b864a167425a918f00fa371200fc4e50b4e168c3cc87ad09ca12a4348801f004600ac01a81d903c600fc8a29385188a2c9c2d98571187d00fe5d08b130f8e15c45d685b3174d00d662087c7228a0d3ca2b83e08057000420c81871cd1008e0008ed2803f1eb45be801f16e200040118e63083239a2011cb2b05b5007e3e3914504a62e1200ec01309ca1b2c367852d09ae00742d387a90031007636584e5002614b400586cf0d22005c00cc0012102139429684d7064a0374254800b0d2233b402d848100f601f409994270afe018410b93150231005e26c84e509521ea4a6d87d7080601cc89b801c80131ea400440139c92000a005c0e70649002626c84d72a0e097c1df40039dc200060018001002600249e78d8104d6006400f93d7002e38ec722800b1c9a02740358e22802f000400980091b0209ac9eb80231f06006485b85470b1e065c04f853701c23d7c9f481891002005c03a8411022a014c07c81748047007c90488030fd6000c0648605005600fc00c8013000201ac0118f54803f0064009800904d600046c093cf013e4f5c7dd8e531f9a00d40358f748033000400980091b0200640058f87000200240098d8100324f3c71680cd0a6e03847a8401980260004004800b006e1e1c13593cf00060064367801f015a12e4025401f8026000400480030d9e00dc3c3826b0096098c7c8401980260004004800b04d64f3c04f853701c2007c72c8fcf003200d620c8189002d007e000800900264f3c04f8e390002004c29b80e1013e03347ae4009802600040318001002601ac0048f15003e3834000801327ae3c7c015803f02764fa440187eb00da08bcacb849100260334001809f0df2029c53c860501923d2200fc0090002004c9eb803509d23cac70780cd296a3cb2004c00100264f5c01a85090006027c00f806b00d2390c71d8e1f0c820022034c0010026161c03593d7000601dc14480e500d101de00080130b0e007c03584e9013e020c715401f81f6161c0d9800100264f5c54f8ca9289e20240bd80770a6e03847aa801f000501de03584e9013e3db4ad98382809332b4467845c806b0004aba8012804704ec0574017835e04ec8a193e88027000c024800109e6008c04f865b002600d403f819b0c8213540e08087032e516426d825f00ee005c0258787006d01fe0008013006a516c04f803903820004009807f162201ba03fc24f0005) (q (ReplayFast.packedGroup 6 0x400e86910026002c2508639003e001c12f8adb0aca0034159899b09d6155497b8b1f002a17743cd85a109be4b5200fc1a91fce0022009c001001600740048093061e033c0258029000a01e400980fd02fa2f8400f87f30c7e4014a998295237a0db412c82e905ce0b8c2558dca8027000400e8691001a031c005c001003a1a440048093061e004c005817d004601e45f087f3200a4cbca99402380020074348800901260c3c005800d0566266c9db401f82fa01fa004c0090dfa00040398008803b000406b85110a62134c00080d70a22001414a90190182006c02c955f04b90026004803c802700040028012802f1f0c3be815a801b003400040078002070412f890b0166099c0b8400580020024212858f000a005c03c80010aaa0acc4cd80cf060e1bec25b80070aea15fc0948153065e0cb421f824311f21f54a8485170441005e00f87a50f32051415980051336005c0c2817f02d6006401383c8802f007400080cf009600b40a2800508ae007c3d681c10f4a1e64159899b031602543f9887b0df6001c013802b0046005c61d84910aba0de40b68501279100ae000800b061e00640624027800216448db8bfa802f00043d281450566266c28b82a1002e009c30a9037036e1f52013c59f24fd008e000872b2222183c8d1401f8df60014159899b000e007c000851517f653d430b805f080614ea00fc0050b1e008403c8145003e06140b58019079100862aa84eb0b41007e0008005019e012c00e928d01610076002803c8033000406795d10095005e0008331067a070c81340078002006400383eb0301003600c80070301002e09c80008013474400040058dfa000406b91bd0002035c288800b000a00240b7800101ae513400b8511047612f447c83330e1e1c6c3018ffc8017000402c81c30179002600080d70a220a740e280c0800b56bc000400384ca0f7a000c053001600ac0048003000a005c2aa84b1004e10c42ff85f722da155400284e50b421e1c96f84b1086217a49eb8035001a008403e864100021f4c081400d800a421c2aa84e50b420f141ec8555000a12c48af801527ae003498b8120801b0014258855522be005437e93172269002600280030aaa0242001c003000a002437b8081001a011c00e849511ca012a00ec037021200d2006c077000900260408003000a01540408003001a001400480350056007c8ca809c801301440028009005e2404184804280130424248847d0009000e040800d000a002400e8075013e000c01a801f04ae01a2001c01d0006014c03440038012007404f8033000a003403a800308921394320822b011e4df4a7785470f0e035402590c3284a1b2c24a8e07007d00760068009000600740228053004600148fb804b0056001427280310d9e1904861878729de479c3f9808d0892141c93388510b0201ac24a808b0a1a0132022c003013a00c400284e5008a435c3fb887520de024428685472416028a022c087000900760068009000a00d402b800d000a007c00e825700550076002801f00a60182001c00504be000c01a949f0045000e00182650041002601b8035000a1bbc0048bdc801b011400e8005001a015628786eb01b643dc0718034801b0114006800480a31e84002404580a2001400e84e5001652d40028055009600140e9802b17ca0014019801f0146011424a91570fd21f9c25e881910e621ec970943300da181485b854708c217a437c86328017014c00284bf0df2002c015405380aa0012028c01d00a2001402984bf006e01ec01a4053806e00140e9806280a300dc01a80050dee29e44728047251a012a00ec00500aa001400e80a103a6014437784bd001a014a028c0a1000a12fc11880510de6002a00ec1d3000a015425e8051003e00740418325001a03b2041c6f90009007600e800480ff47cc91b407b89ca1bcc004852c808f020c02340778dee29e2035c64100fd015e035809c809701ec953805680930cbc1b29162808701240028043092212cc0574049800a3bbc0064043812e01dc02580850196144404d8e4100920e1432783710086164c044408580962f640b9404b8096026403b404b8096025c04d80770cb651b487880848137474403b4097812e01de00284e929ae01da04bc0970196015a04bc4f3012e026c002901f00ed026e04b8bd90566026c02594cf0081026e27991831c3a4f840074099a30638749eb800e812f025c25e8004812f025c02584b300ad025e5ec82b321e20102044c049070a0dc4139925705d9021e8fb80a880ff0994a8790c280ef01dc00f80a680ef00dc05440738a22035c87b404b82861394add804a80a7139c6048325006e03b2026c4e5111a124464d4017802e019c28790f2802f005c07f8d4704aa0f5c04d401780ce2ce400b82b3066a1c8c3e180670656014c055804d1585005e19a87230f86019c394833917d629e4566808903a215b400b8183152641f4029406381da03aa02dc2a701720a8c90d404980921c7c38887230e421c6401b83570a22070413d8163002a0e42024c049038209ec0e0831d038233dc33c85f2809300dc0658ad9227a0932021c4f5006e144416180cb04e6495c12d824d02d2029201bc273000a193c27486ef2515007eaba864127ae007c0cb819d006e010c04780750892405a01bc01f033a008c0248449003e) (ReplayFast.packedGroup 4 0x6c427884030f9a005c3d48bd9092213c426b84d92a0e342c12f803d193601e2006c7a90f9a4ddc2018bd9036213c405580170e46163400a800d0b4e057401d81a2803f007c025803280630194018402380ca008a025c4c10095011e0a7804a803f007c025403b8e3200ea015c02b26910076022801c808306c4020402d805a001c00e400b80162f72016c02d008b1394021c00b20dd001600281708003016c0004005800a0172020c00500e100960028024807f00141a74039800a249201bcadb000100d60008005008100ce9f080008063001407b402f81760002016c00502ad00ae1518000805300142224027800a09f2011c0050491007e0688000803b00140374019817a000200ac0b50001004e28a8000801b02dc000400b8a220002004d14f0001001e5e38000800b033400080072966000400391bf0002001c00480bf000a05c2004c0050de205c2002c005089602c2002c00501de001c004812300f2002400382b3133612dc275855526f633e401c85f70c8208ac2338210800f001c00e804e800f000400e800b000a001c079823901fa0024a5780d9003201e437282a10a2e0734159899b02c2030c00a84eb0469002e00080cf009600240be802925c5001e000801d0012024c002830f0016004c006800701f900362fe8b1e800f))) (q (ReplayFast.packedGroup 3 0x64000802e801f4bc4006c00d001e139403c400f808601e2002c045000a002c00681d300f24bc40184005801a00b4007853700f2004c25b85550016074c00485751f6215fc09485412b9e00841b387ad038200140138aea802700242508b1f004a187c01b400f8a6e0322006c009008a00d2005c0470016139400f400b801e013a004c6ed19ee002c00a84f103621ea4004840326ee1f3405584412496005c32680130056011c0119162801300343d481b1002a13c432786851a1617d49478079003600e41c780090026079200dc1c103961f3a004c049007200fc1c7800900520ff4200825d003600ba00ac7a90016) (q (ReplayFast.packedGroup 1 0x4dec2f4800f000e002c002801d001200040b581850006066a000c00d0aaa13ac25b846d0022001c2bf8cf926f617dc004802500ce0b4c0ff81f30402) (ReplayFast.packedGroup 0 0x340038041001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40083 : (runProg 6 (evenMask 217) (s40083,get4 s40083 0) p40083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [4, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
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
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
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
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h46 h47 h74 h82 h85 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u128 (R u110 (R u108 Z2473 108) 110) 128)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s40083 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z815,Z4476,Z815,Z815⟩,⟨(R u91 Z1585 91),Z5472,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2584,Z6737,Z2584,Z2584⟩⟩,⟨⟨Z188,Z3651,Z188,Z188⟩,⟨Z1154,(R Z4754 u8 8),Z1154,Z1154⟩,⟨Z1799,Z5986,Z1799,Z1799⟩,⟨Z2792,Z6929,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z443 65),Z3866,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4887 u8 8) u112 112),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u47 (R u37 Z1969 37) 47),Z6248,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨(R u57 Z2915 57),Z7126,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u10 Z676 10),Z4212,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u85 Z1493 85),Z5183,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2276,Z6462,Z2276,Z2276⟩,⟨(R u121 Z3144 121),Z7486,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3469,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z951 27),Z4556,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R Z1630 u64 64),Z5596,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u116 Z2676 116),Z6782,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R Z295 u69 69),Z3696,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1184,(R Z4795 u8 8),Z1184,Z1184⟩,⟨(R u108 Z1846 108),Z6022,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2824,Z6971,Z2824,Z2824⟩⟩,⟨⟨(R u27 Z531 27),(R Z3988 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1365 27),Z4964,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6302,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2940 121),(R (R Z7311 u18 18) u82 82),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u110 Z717 110),Z4276,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1514,Z5264,Z1514,Z1514⟩,⟨(R (R u110 Z2376 110) u112 112),Z6526,(R (R u110 Z2376 110) u112 112),(R (R u110 Z2376 110) u112 112)⟩,⟨(R u110 Z3194 110),(R (R Z7531 u18 18) u82 82),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3550,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u116 Z1025 116),Z4628,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u128 Z1651 128),(R Z5734 u112 112),(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u37 Z2703 37),Z6826,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z350 u69 69),Z3784,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1214,(R Z4826 u8 8),Z1214,Z1214⟩,⟨(R u116 Z1863 116),Z6066,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2854,Z7013,Z2854,Z2854⟩⟩,⟨⟨Z582,(R Z4036 u8 8),Z582,Z582⟩,⟨(R u91 Z1390 91),(R Z5081 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2102 121),Z6341,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2977 121),Z7359,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z758,Z4336,Z758,Z758⟩,⟨Z1534,(R Z5349 u124 124),Z1534,Z1534⟩,⟨(R u47 Z2398 47),Z6569,(R u47 Z2398 47),(R u47 Z2398 47)⟩,⟨(R u128 Z3246 128),Z7658,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3603,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1109,(R Z4700 u124 124),Z1109,Z1109⟩,⟨Z1736,Z5942,Z1736,Z1736⟩,⟨Z2757,Z6885,Z2757,Z2757⟩⟩,⟨⟨Z394,Z3828,Z394,Z394⟩,⟨Z1238,(R Z4855 u8 8),Z1238,Z1238⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6132,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u128 (R u116 Z2890 116) 128),(R (R Z7083 u18 18) u82 82),(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨Z642,Z4140,Z642,Z642⟩,⟨(R u91 Z1422 91),(R Z5131 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2188 47),(R (R Z6369 u18 18) u82 82),(R u47 Z2188 47),(R u47 Z2188 47)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7425,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z789,Z4408,Z789,Z789⟩,⟨Z1550,Z5413,Z1550,Z1550⟩,⟨(R u121 Z2523 121),Z6704,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3337,Z7794,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3390,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z826 u112 112),Z4496,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u91 Z1592 91),Z5487,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2613,Z6745,Z2613,Z2613⟩⟩,⟨⟨Z192,Z3658,Z192,Z192⟩,⟨Z1158,(R Z4766 u8 8),Z1158,Z1158⟩,⟨Z1813,Z5991,Z1813,Z1813⟩,⟨Z2802,Z6935,Z2802,Z2802⟩⟩,⟨⟨(R u10 Z466 10),Z3875,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4911,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u47 (R u37 Z1973 37) 47),Z6256,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨(R u57 Z2926 57),Z7135,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4228 u112 112),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1502,Z5196,Z1502,Z1502⟩,⟨(R u37 Z2294 37),Z6483,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3167,(R (R Z7504 u18 18) u82 82),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3479,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z973 91),Z4572,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1635,(R Z5634 u112 112),Z1635,Z1635⟩,⟨(R u116 Z2683 116),Z6790,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z300,Z3750,Z300,Z300⟩,⟨(R u85 Z1189 85),(R Z4803 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1851,Z6040,Z1851,Z1851⟩,⟨Z2830,Z6979,Z2830,Z2830⟩⟩,⟨⟨(R u91 Z548 91),(R Z4000 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1377 27),Z5020,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2047,Z6311,Z2047,Z2047⟩,⟨(R u121 Z2944 121),Z7332,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u47 Z728 47),Z4296,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1518,(R Z5294 u112 112),Z1518,Z1518⟩,⟨(R u110 Z2380 110),Z6535,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u128 (R u110 Z3198 110) 128),(R (R Z7544 u18 18) u82 82),(R u128 (R u110 Z3198 110) 128),(R u128 (R u110 Z3198 110) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1036 u82 82),(R Z4656 u112 112),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5764,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2729 101),Z6836,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z382,Z3792,Z382,Z382⟩,⟨Z1223,(R Z4834 u8 8),Z1223,Z1223⟩,⟨(R u37 Z1885 37),Z6092,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2858,Z7057,Z2858,Z2858⟩⟩,⟨⟨(R u108 Z600 108),Z4056,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1394,Z5090,Z1394,Z1394⟩,⟨(R u10 Z2126 10),(R (R Z6355 u18 18) u82 82),(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u121 Z2981 121),Z7368,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z772 u111 111),Z4352,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1538,(R Z5356 u112 112),Z1538,Z1538⟩,⟨(R u47 Z2406 47),Z6590,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R u128 Z3299 128),Z7688,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨Z155,Z3616,Z155,Z155⟩,⟨(R u85 Z1123 85),Z4716,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1758,Z5959,Z1758,Z1758⟩,⟨Z2766,Z6890,Z2766,Z2766⟩⟩,⟨⟨Z398,Z3833,Z398,Z398⟩,⟨Z1243,(R (R Z4861 u8 8) u112 112),Z1243,Z1243⟩,⟨(R u101 Z1935 101),Z6138,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u128 Z2894 128),(R (R Z7087 u18 18) u82 82),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z654,Z4156,Z654,Z654⟩,⟨(R u91 Z1428 91),Z5138,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2205 108),(R (R Z6390 u18 18) u82 82),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z3111 57),Z7434,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4424,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1554 27),Z5433,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,(R (R Z6717 u18 18) u82 82),Z2541,Z2541⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z830,Z4516,Z830,Z830⟩,⟨Z1606,(R Z5503 u124 124),Z1606,Z1606⟩,⟨(R u116 Z2623 116),Z6768,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3666,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1175 85),(R Z4774 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1818,Z5995,Z1818,Z1818⟩,⟨Z2806,Z6944,Z2806,Z2806⟩⟩,⟨⟨(R u10 Z478 10),Z3881,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1329 u18 18),Z4925,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u101 Z1988 101),Z6264,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2931 121),Z7149,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z700,Z4248,Z700,Z700⟩,⟨Z1506,Z5212,Z1506,Z1506⟩,⟨(R u101 Z2320 101),Z6488,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7513 u18 18) u82 82),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3509,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z995,Z4584,Z995,Z995⟩,⟨(R u128 Z1642 128),Z5648,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u116 Z2692 116),(R (R Z6796 u18 18) u82 82),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z331,Z3760,Z331,Z331⟩,⟨Z1199,(R Z4808 u8 8),Z1199,Z1199⟩,⟨(R u108 Z1855 108),(R (R Z6046 u18 18) u82 82),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2839,Z6990,Z2839,Z2839⟩⟩,⟨⟨(R u91 Z557 91),(R Z4009 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),(R Z5066 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2060,Z6315,Z2060,Z2060⟩,⟨(R u57 Z2948 57),Z7340,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u47 Z734 47),(R Z4304 u124 124),(R u47 Z734 47),(R u47 Z734 47)⟩,⟨Z1526,Z5315,Z1526,Z1526⟩,⟨(R u47 Z2386 47),Z6539,(R u47 Z2386 47),(R u47 Z2386 47)⟩,⟨Z3202,Z7640,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1073 85),(R (R Z4664 u112 112) u124 124),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5784,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2738 101),Z6845,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z386,Z3816,Z386,Z386⟩,⟨(R Z1227 u8 8),(R (R Z4842 u8 8) u112 112),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1891 101),Z6110,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2869,Z7065,Z2869,Z2869⟩⟩,⟨⟨(R u108 Z611 108),Z4084,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1398 27),Z5100,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2145 108),(R (R Z6361 u18 18) u82 82),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7399 u18 18) u82 82),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z776 u111 111),Z4364,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1542,Z5362,Z1542,Z1542⟩,⟨(R (R (R Z2461 u44 44) u46 46) u64 64),Z6596,(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨(R u128 (R (R Z3313 u112 112) u124 124) 128),Z7733,(R u128 (R (R Z3313 u112 112) u124 124) 128),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3632,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1130 85),(R Z4733 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1763,Z5969,Z1763,Z1763⟩,⟨(R Z2776 u38 38),Z6898,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z402,Z3854,Z402,Z402⟩,⟨Z1248,(R (R Z4865 u8 8) u124 124),Z1248,Z1248⟩,⟨(R u110 (R u101 Z1939 101) 110),Z6162,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u116 Z2898 116),Z7108,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R Z666 u69 69),Z4172,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1469 u21 21),Z5144,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u108 Z2253 108),(R (R Z6396 u18 18) u82 82),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3118 57),Z7445,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4444 u112 112),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1564 27),(R Z5447 u112 112),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2565 u18 18) u52 52),Z6722,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,Z4536,Z936,Z936⟩,⟨Z1620,Z5547,Z1620,Z1620⟩,⟨Z2632,Z6776,Z2632,Z2632⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3690,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1180,(R Z4782 u8 8),Z1180,Z1180⟩,⟨Z1831,Z5999,Z1831,Z1831⟩,⟨Z2813,(R (R Z6950 u18 18) u82 82),Z2813,Z2813⟩⟩,⟨⟨(R u10 Z485 10),(R Z3946 u112 112),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R (R Z1357 u74 74) u82 82),Z4954,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R Z2009 u111 111),(R (R Z6293 u18 18) u82 82),(R Z2009 u111 111),(R Z2009 u111 111)⟩,⟨(R u121 Z2935 121),Z7304,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u110 Z707 110),Z4268,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1510,Z5218,Z1510,Z1510⟩,⟨(R u110 Z2365 110),Z6496,(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨(R u128 (R u110 Z3187 110) 128),(R (R Z7522 u18 18) u82 82),(R u128 (R u110 Z3187 110) 128),(R u128 (R u110 Z3187 110) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1013 u18 18) u52 52),Z4608,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R u128 Z1647 128),(R Z5691 u112 112),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R (R u116 Z2697 116) u124 124),(R (R Z6804 u18 18) u82 82),(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨Z346,Z3775,Z346,Z346⟩,⟨Z1206,(R Z4815 u8 8),Z1206,Z1206⟩,⟨(R u108 Z1859 108),Z6056,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2849,Z6999,Z2849,Z2849⟩⟩,⟨⟨(R u10 Z566 10),(R (R Z4024 u8 8) u112 112),(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u91 Z1385 91),Z5075,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u57 Z2067 57),Z6337,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2952 57),Z7350,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z751,Z4320,Z751,Z751⟩,⟨Z1530,Z5340,Z1530,Z1530⟩,⟨(R u47 Z2391 47),Z6559,(R u47 Z2391 47),(R u47 Z2391 47)⟩,⟨(R u47 Z3231 47),Z7649,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3589,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4680,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1726,(R Z5839 u112 112),Z1726,Z1726⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6854,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z390,Z3823,Z390,Z390⟩,⟨Z1233,(R Z4851 u8 8),Z1233,Z1233⟩,⟨(R u101 Z1896 101),Z6122,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2884 u52 52) u64 64),Z7073,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z621,(R Z4112 u124 124),Z621,Z621⟩,⟨(R u27 Z1402 27),(R Z5120 u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2157 108),(R (R Z6365 u18 18) u82 82),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7403 u18 18) u82 82),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z781,Z4388,Z781,Z781⟩,⟨Z1546,Z5372,Z1546,Z1546⟩,⟨(R u57 Z2503 57),Z6620,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3317,Z7746,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z173,Z3641,Z173,Z173⟩,⟨Z1137,(R Z4741 u8 8),Z1137,Z1137⟩,⟨Z1787,(R (R Z5975 u18 18) u82 82),Z1787,Z1787⟩,⟨Z2780,Z6921,Z2780,Z2780⟩⟩,⟨⟨Z406,Z3861,Z406,Z406⟩,⟨Z1252,(R (R Z4876 u8 8) u112 112),Z1252,Z1252⟩,⟨(R u37 Z1959 37),(R (R Z6240 u18 18) u82 82),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7116,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨Z671,Z4192,Z671,Z671⟩,⟨(R u85 Z1475 85),(R Z5165 u112 112),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z6455,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,⟨(R u121 Z3137 121),Z7458,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z808,(R Z4460 u124 124),Z808,Z808⟩,⟨(R u27 Z1571 27),(R Z5466 u112 112),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2573,Z6732,Z2573,Z2573⟩,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z817,Z4480,Z817,Z817⟩,⟨(R u91 Z1586 91),(R Z5478 u124 124),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2592 u82 82),Z6738,(R Z2592 u82 82),(R Z2592 u82 82)⟩⟩,⟨⟨Z189,Z3652,Z189,Z189⟩,⟨Z1155,(R Z4758 u8 8),Z1155,Z1155⟩,⟨Z1808,Z5987,Z1808,Z1808⟩,⟨Z2797,Z6930,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z450 65),Z3868,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4888 u8 8) u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z1970 37),Z6250,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2917 57),Z7128,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u10 Z677 10),Z4216,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1496,(R Z5187 u124 124),Z1496,Z1496⟩,⟨(R u47 (R u37 Z2287 37) 47),Z6464,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,⟨(R u121 Z3150 121),(R (R Z7501 u18 18) u82 82),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3470,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z954 27),Z4560,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1631 u64 64),(R Z5601 u112 112),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u116 Z2677 116),Z6783,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R Z296 u69 69),Z3708,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1186 85),(R Z4800 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u116 Z1847 116),Z6024,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2827,Z6972,Z2827,Z2827⟩⟩,⟨⟨(R u91 Z541 91),(R Z3991 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1371 27),(R Z4988 u124 124),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6308,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2941 121),(R (R Z7312 u18 18) u82 82),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4280,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1515,Z5273,Z1515,Z1515⟩,⟨(R (R u110 Z2377 110) u112 112),Z6528,(R (R u110 Z2377 110) u112 112),(R (R u110 Z2377 110) u112 112)⟩,⟨(R u128 Z3195 128),(R (R Z7536 u18 18) u82 82),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3551,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u116 Z1033 116),Z4632,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u128 Z1652 128),(R Z5736 u112 112),(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u37 Z2706 37),Z6827,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z352 u69 69),Z3786,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1216,(R Z4827 u8 8),Z1216,Z1216⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6068,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2855,Z7014,Z2855,Z2855⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4040 u8 8) u124 124),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1391 91),Z5084,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2106 121),Z6343,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2978 121),Z7360,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z761,Z4340,Z761,Z761⟩,⟨Z1535,Z5350,Z1535,Z1535⟩,⟨(R u47 Z2401 47),Z6570,(R u47 Z2401 47),(R u47 Z2401 47)⟩,⟨(R Z3263 u111 111),Z7664,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨Z139,Z3613,Z139,Z139⟩,⟨Z1110,Z4704,Z1110,Z1110⟩,⟨(R Z1737 u38 38),Z5954,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2760,Z6886,Z2760,Z2760⟩⟩,⟨⟨Z395,Z3829,Z395,Z395⟩,⟨Z1239,(R (R Z4856 u8 8) u124 124),Z1239,Z1239⟩,⟨(R u101 Z1932 101),Z6133,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u116 Z2891 116),(R (R Z7084 u18 18) u82 82),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z643,Z4144,Z643,Z643⟩,⟨(R u91 Z1423 91),Z5134,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2194 u44 44),(R (R Z6370 u18 18) u82 82),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7426,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z790,(R Z4412 u124 124),Z790,Z790⟩,⟨Z1551,(R Z5415 u124 124),Z1551,Z1551⟩,⟨(R u121 Z2525 121),Z6713,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3339,Z7815,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3412,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z827 u112 112),Z4500,(R Z827 u112 112),(R Z827 u112 112)⟩,⟨(R u91 Z1596 91),(R Z5490 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2616 u52 52),Z6746,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z193,Z3660,Z193,Z193⟩,⟨Z1167,(R Z4768 u8 8),Z1167,Z1167⟩,⟨Z1814,Z5992,Z1814,Z1814⟩,⟨Z2803,Z6936,Z2803,Z2803⟩⟩,⟨⟨(R u10 Z471 10),Z3876,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4917,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z1974 37),Z6258,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2927 57),Z7137,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z685,Z4232,Z685,Z685⟩,⟨Z1503,Z5204,Z1503,Z1503⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6484,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨Z3176,(R (R Z7509 u18 18) u82 82),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3483,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u91 Z980 91),Z4575,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u128 Z1636 128),(R Z5636 u112 112),(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u116 Z2685 116),Z6791,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R Z322 u8 8),Z3752,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1190 85),(R Z4804 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6042,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2831,Z6980,Z2831,Z2831⟩⟩,⟨⟨(R u91 Z550 91),(R Z4004 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1378 91),(R Z5054 u124 124),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2056,Z6312,Z2056,Z2056⟩,⟨(R u121 Z2945 121),Z7333,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z729,Z4300,Z729,Z729⟩,⟨Z1519,(R (R Z5295 u112 112) u124 124),Z1519,Z1519⟩,⟨(R (R u110 Z2381 110) u112 112),Z6536,(R (R u110 Z2381 110) u112 112),(R (R u110 Z2381 110) u112 112)⟩,⟨(R u128 Z3199 128),(R (R Z7564 u18 18) u82 82),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3568,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1069 85),(R Z4657 u112 112),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5770 u112 112),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2732 101),Z6837,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z383,Z3810,Z383,Z383⟩,⟨(R Z1224 u8 8),(R Z4836 u8 8),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6094,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2859,Z7058,Z2859,Z2859⟩⟩,⟨⟨Z608,Z4064,Z608,Z608⟩,⟨(R u27 Z1395 27),Z5092,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u10 Z2137 10),(R (R Z6356 u18 18) u82 82),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2982 121),Z7374,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z773 u111 111),Z4355,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1539,Z5359,Z1539,Z1539⟩,⟨(R u47 Z2407 47),Z6592,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R u128 Z3305 128),Z7694,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨Z161,Z3618,Z161,Z161⟩,⟨(R u85 Z1124 85),Z4720,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1759,Z5960,Z1759,Z1759⟩,⟨Z2768,Z6891,Z2768,Z2768⟩⟩,⟨⟨Z399,Z3835,Z399,Z399⟩,⟨Z1244,(R Z4862 u8 8),Z1244,Z1244⟩,⟨(R u110 (R u101 Z1936 101) 110),Z6140,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨Z2895,(R (R Z7092 u18 18) u82 82),Z2895,Z2895⟩⟩,⟨⟨Z656,Z4160,Z656,Z656⟩,⟨(R Z1446 u124 124),Z5139,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2211,(R (R Z6392 u18 18) u82 82),Z2211,Z2211⟩,⟨(R u57 Z3112 57),Z7441,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4428,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1558 27),(R Z5436 u112 112),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2547,Z6719,Z2547,Z2547⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3436,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z852 u18 18) u21 21),Z4520,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1608,Z5504,Z1608,Z1608⟩,⟨(R u116 Z2626 116),Z6769,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z247,Z3668,Z247,Z247⟩,⟨(R u85 Z1176 85),(R Z4776 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z1819,Z5996,Z1819,Z1819⟩,⟨Z2808,(R (R Z6947 u18 18) u82 82),Z2808,Z2808⟩⟩,⟨⟨(R u10 Z480 10),Z3883,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R (R Z1354 u74 74) u82 82),Z4933,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R u101 Z1996 101),Z6282,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2932 121),Z7170,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u110 Z701 110),Z4252,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨Z1507,Z5213,Z1507,Z1507⟩,⟨(R u101 Z2322 101),Z6493,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3183 u46 46),(R (R Z7514 u18 18) u82 82),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3510,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1006,Z4588,Z1006,Z1006⟩,⟨Z1644,(R Z5656 u112 112),Z1644,Z1644⟩,⟨(R (R u116 Z2694 116) u124 124),(R (R Z6797 u18 18) u82 82),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨Z334,Z3762,Z334,Z334⟩,⟨Z1201,(R Z4809 u8 8),Z1201,Z1201⟩,⟨(R u116 Z1856 116),(R (R Z6047 u18 18) u82 82),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2841,Z6992,Z2841,Z2841⟩⟩,⟨⟨(R u91 Z558 91),(R Z4012 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1382 91),Z5069,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2061 u112 112),Z6316,(R Z2061 u112 112),(R Z2061 u112 112)⟩,⟨(R u57 Z2949 57),Z7341,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u47 Z739 47),Z4308,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1527,Z5316,Z1527,Z1527⟩,⟨(R u47 Z2388 47),Z6540,(R u47 Z2388 47),(R u47 Z2388 47)⟩,⟨(R u110 Z3203 110),Z7641,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1077 85),(R Z4668 u112 112),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5787 u124 124),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2740 101),Z6846,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z387,Z3817,Z387,Z387⟩,⟨Z1228,(R Z4845 u8 8),Z1228,Z1228⟩,⟨(R u101 Z1892 101),Z6112,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2875,(R (R Z7068 u18 18) u82 82),Z2875,Z2875⟩⟩,⟨⟨(R Z612 u74 74),(R Z4096 u112 112),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1399 27),Z5105,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u110 Z2148 110),(R (R Z6362 u18 18) u82 82),(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7400 u18 18) u82 82),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z777,Z4372,Z777,Z777⟩,⟨Z1543,(R Z5366 u112 112),Z1543,Z1543⟩,⟨Z2488,Z6617,Z2488,Z2488⟩,⟨(R u128 (R Z3314 u112 112) 128),Z7738,(R u128 (R Z3314 u112 112) 128),(R u128 (R Z3314 u112 112) 128)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3633,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 Z1131 85),(R Z4734 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1765,Z5970,Z1765,Z1765⟩,⟨(R Z2777 u38 38),Z6899,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z403,Z3858,Z403,Z403⟩,⟨Z1249,(R Z4866 u8 8),Z1249,Z1249⟩,⟨(R u110 (R u101 Z1940 101) 110),Z6164,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u128 Z2899 128),Z7109,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R Z668 u69 69),Z4176,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1470,Z5153,Z1470,Z1470⟩,⟨(R u108 Z2264 108),Z6450,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z3123 57),Z7450,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z804,Z4448,Z804,Z804⟩,⟨(R u27 Z1565 27),Z5450,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2567 u18 18) u52 52),Z6723,(R (R Z2567 u18 18) u52 52),(R (R Z2567 u18 18) u52 52)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3445,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z938 27),Z4540,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1623,Z5550,Z1623,Z1623⟩,⟨Z2639,Z6777,Z2639,Z2639⟩⟩,⟨⟨(R Z272 u38 38),Z3691,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1181,(R Z4783 u8 8),Z1181,Z1181⟩,⟨(R (R Z1842 u44 44) u52 52),Z6000,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2815,(R (R Z6951 u18 18) u82 82),Z2815,Z2815⟩⟩,⟨⟨Z512,(R Z3962 u124 124),Z512,Z512⟩,⟨(R (R Z1358 u74 74) u82 82),Z4956,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨Z2011,(R (R Z6294 u18 18) u82 82),Z2011,Z2011⟩,⟨(R u121 Z2936 121),(R (R Z7308 u18 18) u82 82),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z711,Z4269,Z711,Z711⟩,⟨Z1511,(R Z5219 u124 124),Z1511,Z1511⟩,⟨(R u110 Z2373 110),Z6521,(R u110 Z2373 110),(R u110 Z2373 110)⟩,⟨(R u128 Z3188 128),(R (R Z7523 u18 18) u82 82),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3538,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R Z1014 u52 52),(R Z4612 u124 124),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u128 Z1648 128),Z5713,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R (R u116 Z2698 116) u124 124),Z6819,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨(R Z347 u69 69),Z3776,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1208,(R Z4818 u8 8),Z1208,Z1208⟩,⟨(R u116 Z1860 116),Z6060,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2850,Z7001,Z2850,Z2850⟩⟩,⟨⟨(R u10 Z576 10),(R Z4028 u8 8),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1387 91),Z5076,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 Z2070 57),Z6338,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2953 57),Z7351,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z752,Z4324,Z752,Z752⟩,⟨Z1531,Z5341,Z1531,Z1531⟩,⟨(R u47 Z2392 47),Z6560,(R u47 Z2392 47),(R u47 Z2392 47)⟩,⟨(R Z3233 u64 64),Z7650,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4684 u124 124),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R Z1733 u38 38),(R (R Z5847 u112 112) u124 124),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2753,Z6860,Z2753,Z2753⟩⟩,⟨⟨Z391,Z3824,Z391,Z391⟩,⟨Z1234,(R (R Z4852 u8 8) u112 112),Z1234,Z1234⟩,⟨(R u101 Z1898 101),Z6124,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u116 Z2886 116),Z7074,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z622,Z4116,Z622,Z622⟩,⟨(R u27 Z1403 27),Z5123,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u110 Z2160 110),(R (R Z6366 u18 18) u82 82),(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7408 u18 18) u82 82),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z783,Z4392,Z783,Z783⟩,⟨Z1547,Z5381,Z1547,Z1547⟩,⟨Z2511,Z6622,Z2511,Z2511⟩,⟨Z3319,Z7766,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z179,Z3642,Z179,Z179⟩,⟨Z1141,(R (R Z4744 u8 8) u112 112),Z1141,Z1141⟩,⟨Z1788,(R (R Z5976 u18 18) u82 82),Z1788,Z1788⟩,⟨Z2781,Z6922,Z2781,Z2781⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3862,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1253,(R Z4882 u8 8),Z1253,Z1253⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6245,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7118,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R u10 Z672 10),Z4200,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u85 Z1481 85),Z5171,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R (R u108 Z2273 108) u124 124),Z6456,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,⟨(R u121 Z3138 121),Z7459,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z809,Z4464,Z809,Z809⟩,⟨(R u27 Z1572 27),Z5467,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2578 116),Z6733,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3386,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z820,(R Z4488 u112 112),Z820,Z820⟩,⟨(R u91 Z1590 91),(R Z5481 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2594,Z6739,Z2594,Z2594⟩⟩,⟨⟨Z190,Z3653,Z190,Z190⟩,⟨Z1156,(R (R Z4761 u8 8) u112 112),Z1156,Z1156⟩,⟨Z1809,Z5989,Z1809,Z1809⟩,⟨Z2800,(R (R Z6932 u18 18) u82 82),Z2800,Z2800⟩⟩,⟨⟨(R Z455 u74 74),Z3873,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4899 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z1971 37),Z6252,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2923 57),Z7129,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z679,Z4220,Z679,Z679⟩,⟨Z1500,Z5189,Z1500,Z1500⟩,⟨(R u47 (R u37 Z2290 37) 47),Z6481,(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,⟨Z3155,(R (R Z7502 u18 18) u82 82),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3472,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z967 91),(R Z4564 u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1632 u64 64),Z5613,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u116 Z2679 116),Z6784,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R Z297 u69 69),Z3716,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1187 85),(R Z4801 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z1849 108),Z6030,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2828,Z6973,Z2828,Z2828⟩⟩,⟨⟨(R u91 Z544 91),(R Z3992 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1372 27),(R Z4999 u124 124),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6309,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2942 121),(R (R Z7317 u18 18) u82 82),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z724,(R Z4288 u112 112),Z724,Z724⟩,⟨Z1516,Z5276,Z1516,Z1516⟩,⟨(R (R u110 Z2378 110) u112 112),Z6533,(R (R u110 Z2378 110) u112 112),(R (R u110 Z2378 110) u112 112)⟩,⟨(R u128 (R u110 Z3196 110) 128),(R (R Z7537 u18 18) u82 82),(R u128 (R u110 Z3196 110) 128),(R u128 (R u110 Z3196 110) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3563,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1034 116),Z4648,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1653,Z5749,Z1653,Z1653⟩,⟨(R u37 Z2708 37),Z6829,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z380,Z3787,Z380,Z380⟩,⟨Z1219,(R Z4828 u8 8),Z1219,Z1219⟩,⟨(R u37 Z1879 37),Z6070,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2856,(R (R Z7054 u18 18) u82 82),Z2856,Z2856⟩⟩,⟨⟨Z596,(R Z4044 u8 8),Z596,Z596⟩,⟨(R u91 Z1392 91),Z5086,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2112,(R (R Z6353 u18 18) u82 82),Z2112,Z2112⟩,⟨(R u121 Z2979 121),Z7362,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z764,(R Z4344 u112 112),Z764,Z764⟩,⟨Z1536,Z5351,Z1536,Z1536⟩,⟨(R u47 Z2403 47),Z6571,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R u128 Z3292 128),Z7665,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨Z141,Z3614,Z141,Z141⟩,⟨Z1111,Z4708,Z1111,Z1111⟩,⟨Z1752,Z5957,Z1752,Z1752⟩,⟨Z2762,(R (R Z6887 u18 18) u82 82),Z2762,Z2762⟩⟩,⟨⟨Z396,Z3830,Z396,Z396⟩,⟨Z1240,(R Z4857 u8 8),Z1240,Z1240⟩,⟨(R u110 (R u101 Z1933 101) 110),Z6134,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R u116 Z2892 116),(R (R Z7085 u18 18) u82 82),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z644,Z4148,Z644,Z644⟩,⟨(R u91 Z1425 91),(R Z5135 u124 124),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2198 108),(R (R Z6371 u18 18) u82 82),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3105,Z7431,Z3105,Z3105⟩⟩,⟨⟨Z793,Z4416,Z793,Z793⟩,⟨Z1552,(R Z5416 u124 124),Z1552,Z1552⟩,⟨(R u121 Z2529 121),Z6715,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3413,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z828 u112 112),(R Z4504 u124 124),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u91 Z1597 91),(R Z5493 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2618 u52 52),(R (R Z6765 u18 18) u82 82),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3661,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1168,(R Z4769 u8 8),Z1168,Z1168⟩,⟨Z1815,Z5993,Z1815,Z1815⟩,⟨Z2804,Z6938,Z2804,Z2804⟩⟩,⟨⟨(R u10 Z472 10),Z3879,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1307,Z4922,Z1307,Z1307⟩,⟨(R u101 Z1985 101),Z6260,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2929 57),Z7142,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z688 10),Z4240,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1504,Z5206,Z1504,Z1504⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6485,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R Z3180 u64 64),(R (R Z7510 u18 18) u82 82),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3486,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z985,Z4576,Z985,Z985⟩,⟨Z1640,(R Z5644 u124 124),Z1640,Z1640⟩,⟨(R u116 Z2686 116),(R (R Z6794 u18 18) u82 82),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3756,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1193,(R (R Z4806 u8 8) u112 112),Z1193,Z1193⟩,⟨(R u108 Z1853 108),Z6044,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2832,Z6982,Z2832,Z2832⟩⟩,⟨⟨(R u91 Z554 91),(R Z4005 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),Z5057,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2058 u112 112),Z6313,(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨Z2946,Z7334,Z2946,Z2946⟩⟩,⟨⟨(R u47 Z731 47),(R Z4301 u124 124),(R u47 Z731 47),(R u47 Z731 47)⟩,⟨Z1520,Z5309,Z1520,Z1520⟩,⟨(R u47 Z2383 47),Z6537,(R u47 Z2383 47),(R u47 Z2383 47)⟩,⟨(R u128 (R u110 Z3200 110) 128),Z7633,(R u128 (R u110 Z3200 110) 128),(R u128 (R u110 Z3200 110) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3570,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1070 85),(R Z4659 u112 112),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5773 u112 112),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 Z2734 101),Z6839,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z384,Z3811,Z384,Z384⟩,⟨(R Z1225 u8 8),(R Z4837 u8 8),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1889 101),Z6096,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2862,Z7059,Z2862,Z2862⟩⟩,⟨⟨(R u108 Z609 108),Z4072,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1396 27),Z5098,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2138 u44 44) u46 46),(R (R Z6358 u18 18) u82 82),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R Z2998 u124 124),Z7375,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z774 u111 111),Z4356,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1540,(R Z5360 u124 124),Z1540,Z1540⟩,⟨(R u47 Z2408 47),Z6594,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),Z7695,(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3619,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1125 85),(R Z4724 u124 124),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1760,Z5966,Z1760,Z1760⟩,⟨Z2771,Z6892,Z2771,Z2771⟩⟩,⟨⟨Z400,Z3839,Z400,Z400⟩,⟨Z1246,(R Z4863 u8 8),Z1246,Z1246⟩,⟨(R u101 Z1937 101),Z6158,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u128 (R u116 Z2896 116) 128),(R (R Z7093 u18 18) u82 82),(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨Z660,(R Z4164 u112 112),Z660,Z660⟩,⟨Z1447,(R Z5141 u112 112),Z1447,Z1447⟩,⟨(R Z2222 u111 111),(R (R Z6393 u18 18) u82 82),(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨(R u57 Z3116 57),Z7442,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R Z801 u8 8),Z4432,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1559 27),Z5439,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2558,Z6720,Z2558,Z2558⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4528 u112 112),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1614,Z5505,Z1614,Z1614⟩,⟨(R u116 Z2627 116),Z6770,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3670,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1177 85),(R (R Z4777 u8 8) u112 112),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1822,Z5997,Z1822,Z1822⟩,⟨Z2810,(R (R Z6948 u18 18) u82 82),Z2810,Z2810⟩⟩,⟨⟨(R u10 Z481 10),Z3884,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R Z1355 u82 82),(R Z4934 u124 124),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u101 Z1997 101),Z6284,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2933 121),(R (R Z7293 u18 18) u82 82),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z705,Z4256,Z705,Z705⟩,⟨Z1508,Z5214,Z1508,Z1508⟩,⟨(R u110 Z2361 110),Z6494,(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7519 u18 18) u82 82),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3512,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1011 u18 18) u52 52),(R Z4596 u112 112),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R u128 Z1645 128),Z5671,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R (R u116 Z2695 116) u124 124),(R (R Z6798 u18 18) u82 82),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z335,Z3763,Z335,Z335⟩,⟨Z1202,(R (R Z4810 u8 8) u124 124),Z1202,Z1202⟩,⟨Z1857,(R (R Z6048 u18 18) u82 82),Z1857,Z1857⟩,⟨Z2843,Z6993,Z2843,Z2843⟩⟩,⟨⟨Z560,(R Z4016 u8 8),Z560,Z560⟩,⟨(R u91 Z1383 91),(R Z5070 u124 124),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2062 u112 112),Z6318,(R Z2062 u112 112),(R Z2062 u112 112)⟩,⟨(R u57 Z2950 57),Z7343,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u47 Z742 47),Z4312,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1528,Z5325,Z1528,Z1528⟩,⟨(R u47 Z2389 47),Z6557,(R u47 Z2389 47),(R u47 Z2389 47)⟩,⟨(R u110 Z3204 110),Z7643,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3577,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4672 u112 112),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5788,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6848,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z388,Z3818,Z388,Z388⟩,⟨Z1230,(R Z4847 u8 8),Z1230,Z1230⟩,⟨(R u101 Z1894 101),(R (R Z6114 u18 18) u82 82),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2880 u52 52) u64 64),Z7070,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z618,Z4100,Z618,Z618⟩,⟨(R u27 Z1400 27),Z5115,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u110 (R u108 Z2154 108) 110),(R (R Z6363 u18 18) u82 82),(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7401 u18 18) u82 82),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z778,Z4376,Z778,Z778⟩,⟨Z1544,(R Z5370 u124 124),Z1544,Z1544⟩,⟨(R u57 Z2490 57),Z6618,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u128 (R (R Z3315 u112 112) u124 124) 128),Z7739,(R u128 (R (R Z3315 u112 112) u124 124) 128),(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3635,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1135,(R Z4736 u8 8),Z1135,Z1135⟩,⟨Z1773,(R (R Z5973 u18 18) u82 82),Z1773,Z1773⟩,⟨(R Z2778 u38 38),(R (R Z6918 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z404,Z3859,Z404,Z404⟩,⟨Z1250,(R Z4867 u8 8),Z1250,Z1250⟩,⟨(R u101 Z1941 101),Z6234,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u128 Z2900 128),Z7110,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4180 u124 124),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1472 u21 21),(R Z5154 u124 124),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z6453,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,⟨(R u121 Z3132 121),Z7451,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z805,Z4452,Z805,Z805⟩,⟨(R u27 Z1566 27),(R Z5457 u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2568 116),Z6728,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3446,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z941 27),(R Z4544 u124 124),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1628 u64 64),(R Z5591 u112 112),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2646,(R (R Z6779 u18 18) u82 82),Z2646,Z2646⟩⟩,⟨⟨Z285,Z3692,Z285,Z285⟩,⟨Z1182,(R Z4785 u8 8),Z1182,Z1182⟩,⟨(R (R Z1843 u44 44) u52 52),Z6018,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2817,(R (R Z6956 u18 18) u82 82),Z2817,Z2817⟩⟩,⟨⟨(R u27 Z518 27),(R Z3980 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1363 27),Z4962,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2028,(R (R Z6295 u18 18) u82 82),Z2028,Z2028⟩,⟨(R u121 Z2938 121),(R (R Z7309 u18 18) u82 82),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u110 Z712 110),Z4271,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1512,Z5221,Z1512,Z1512⟩,⟨(R u110 Z2374 110),Z6523,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨(R u110 Z3192 110),(R (R Z7528 u18 18) u82 82),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩⟩,⟨⟨⟨Z88,Z3545,Z88,Z88⟩,⟨(R (R Z1015 u18 18) u52 52),Z4616,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1649,Z5716,Z1649,Z1649⟩,⟨(R (R u116 Z2699 116) u124 124),Z6820,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨(R Z348 u69 69),Z3780,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1210,(R (R Z4819 u8 8) u112 112),Z1210,Z1210⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6062,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2852,Z7006,Z2852,Z2852⟩⟩,⟨⟨(R u10 Z577 10),(R Z4032 u8 8),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u91 Z1388 91),Z5077,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u57 Z2076 57),Z6339,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2954 57),Z7353,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z753,Z4328,Z753,Z753⟩,⟨Z1532,(R Z5345 u112 112),Z1532,Z1532⟩,⟨(R u47 Z2394 47),Z6562,(R u47 Z2394 47),(R u47 Z2394 47)⟩,⟨(R u128 Z3239 128),Z7652,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4688,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z1734 u38 38),(R Z5848 u112 112),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2754,Z6861,Z2754,Z2754⟩⟩,⟨⟨Z392,Z3825,Z392,Z392⟩,⟨Z1235,(R Z4853 u8 8),Z1235,Z1235⟩,⟨(R u101 Z1899 101),Z6126,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u128 Z2887 128),Z7079,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨Z639,Z4128,Z639,Z639⟩,⟨(R u27 Z1404 27),(R Z5124 u124 124),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2170,(R (R Z6367 u18 18) u82 82),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7409 u18 18) u82 82),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z784,(R Z4396 u112 112),Z784,Z784⟩,⟨Z1548,(R Z5401 u112 112),Z1548,Z1548⟩,⟨(R u121 Z2516 121),Z6624,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3322,Z7773,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z184,Z3644,Z184,Z184⟩,⟨(R Z1147 u82 82),(R Z4747 u8 8),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1789,Z5982,Z1789,Z1789⟩,⟨Z2786,Z6923,Z2786,Z2786⟩⟩,⟨⟨(R u1 Z417 1),Z3863,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4885 u8 8) u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1961 37),Z6246,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u116 Z2904 116),Z7119,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z673,Z4204,Z673,Z673⟩,⟨(R u85 Z1482 85),(R Z5174 u112 112),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z6458,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,⟨(R u121 Z3142 121),Z7465,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z811,Z4468,Z811,Z811⟩,⟨(R u91 Z1580 91),Z5469,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2579 116),(R (R Z6734 u18 18) u82 82),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3388,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z825 u112 112),Z4492,(R Z825 u112 112),(R Z825 u112 112)⟩,⟨(R u91 Z1591 91),Z5484,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2606,Z6740,Z2606,Z2606⟩⟩,⟨⟨Z191,Z3656,Z191,Z191⟩,⟨Z1157,(R Z4764 u8 8),Z1157,Z1157⟩,⟨Z1812,Z5990,Z1812,Z1812⟩,⟨Z2801,Z6934,Z2801,Z2801⟩⟩,⟨⟨(R u10 Z463 10),Z3874,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4904,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6254,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨(R u57 Z2924 57),Z7134,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u10 Z682 10),Z4224,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1501,(R Z5190 u124 124),Z1501,Z1501⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6482,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,⟨Z3158,(R (R Z7503 u18 18) u82 82),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3475,Z35,Z35⟩,⟨(R u91 Z971 91),Z4568,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1634,Z5616,Z1634,Z1634⟩,⟨(R u116 Z2680 116),Z6785,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R Z298 u69 69),Z3719,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1188 85),(R Z4802 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u116 Z1850 116),Z6038,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2829,Z6974,Z2829,Z2829⟩⟩,⟨⟨(R u91 Z546 91),(R Z3996 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1374 27),Z5008,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6310,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2943 121),(R (R Z7318 u18 18) u82 82),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z726,Z4292,Z726,Z726⟩,⟨Z1517,Z5288,Z1517,Z1517⟩,⟨(R (R u110 Z2379 110) u112 112),Z6534,(R (R u110 Z2379 110) u112 112),(R (R u110 Z2379 110) u112 112)⟩,⟨(R u128 Z3197 128),(R (R Z7543 u18 18) u82 82),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3564,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u116 Z1035 116),(R Z4652 u112 112),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1659,Z5760,Z1659,Z1659⟩,⟨(R u37 Z2714 37),Z6830,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z381,Z3789,Z381,Z381⟩,⟨(R Z1222 u8 8),(R (R Z4831 u8 8) u112 112),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1881 37),Z6090,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2857,Z7056,Z2857,Z2857⟩⟩,⟨⟨(R u108 Z598 108),(R Z4048 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1393 91),Z5089,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2117,(R (R Z6354 u18 18) u82 82),Z2117,Z2117⟩,⟨(R u121 Z2980 121),Z7367,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z771,Z4348,Z771,Z771⟩,⟨Z1537,Z5352,Z1537,Z1537⟩,⟨(R u47 Z2404 47),Z6572,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R u128 Z3294 128),Z7685,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨Z151,Z3615,Z151,Z151⟩,⟨Z1115,(R Z4712 u124 124),Z1115,Z1115⟩,⟨Z1754,Z5958,Z1754,Z1754⟩,⟨Z2764,Z6889,Z2764,Z2764⟩⟩,⟨⟨Z397,Z3831,Z397,Z397⟩,⟨Z1241,(R Z4858 u8 8),Z1241,Z1241⟩,⟨(R u101 Z1934 101),Z6136,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u128 Z2893 128),(R (R Z7086 u18 18) u82 82),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z647,Z4152,Z647,Z647⟩,⟨(R u91 Z1426 91),Z5136,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2200 108),(R (R Z6372 u18 18) u82 82),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z3106 57),Z7432,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z796,Z4420,Z796,Z796⟩,⟨Z1553,Z5417,Z1553,Z1553⟩,⟨Z2537,Z6716,Z2537,Z2537⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3415,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z829 u112 112),Z4508,(R Z829 u112 112),(R Z829 u112 112)⟩,⟨(R u91 Z1598 91),(R Z5500 u124 124),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2621 116),Z6767,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3663,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1169 u21 21),(R Z4773 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1817,Z5994,Z1817,Z1817⟩,⟨Z2805,Z6943,Z2805,Z2805⟩⟩,⟨⟨(R u10 Z475 10),Z3880,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u10 Z1319 10),Z4924,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u101 Z1987 101),Z6262,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2930 121),Z7143,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z699,(R Z4244 u124 124),Z699,Z699⟩,⟨Z1505,Z5209,Z1505,Z1505⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6486,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7512 u18 18) u82 82),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3508,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z989,(R Z4580 u124 124),Z989,Z989⟩,⟨(R u128 Z1641 128),(R Z5647 u124 124),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u116 Z2689 116),(R (R Z6795 u18 18) u82 82),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R Z324 u8 8),Z3757,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1194,(R Z4807 u8 8),Z1194,Z1194⟩,⟨(R u116 Z1854 116),(R (R Z6045 u18 18) u82 82),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2837,Z6983,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z555 91),(R Z4008 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1380 91),Z5065,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2059 u112 112),Z6314,(R Z2059 u112 112),(R Z2059 u112 112)⟩,⟨(R u57 Z2947 57),Z7335,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u47 Z733 47),(R Z4303 u124 124),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨Z1524,Z5314,Z1524,Z1524⟩,⟨(R u47 Z2385 47),Z6538,(R u47 Z2385 47),(R u47 Z2385 47)⟩,⟨(R u110 Z3201 110),Z7634,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1072 85),(R Z4660 u112 112),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5778,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6840,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z385,Z3813,Z385,Z385⟩,⟨(R Z1226 u8 8),(R Z4838 u8 8),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1890 101),Z6106,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2863,Z7060,Z2863,Z2863⟩⟩,⟨⟨(R u108 Z610 108),Z4080,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1397 27),(R Z5099 u124 124),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u110 (R u108 Z2144 108) 110),(R (R Z6360 u18 18) u82 82),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨Z2999,Z7395,Z2999,Z2999⟩⟩,⟨⟨(R Z775 u111 111),(R Z4360 u124 124),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1541,Z5361,Z1541,Z1541⟩,⟨(R u47 Z2444 47),Z6595,(R u47 Z2444 47),(R u47 Z2444 47)⟩,⟨(R u128 (R Z3312 u124 124) 128),Z7703,(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3620,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1129 85),(R Z4728 u124 124),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1761,Z5968,Z1761,Z1761⟩,⟨(R Z2774 u38 38),Z6893,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z401,Z3841,Z401,Z401⟩,⟨Z1247,(R Z4864 u8 8),Z1247,Z1247⟩,⟨(R u101 Z1938 101),Z6160,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u116 Z2897 116),Z7107,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R Z665 u69 69),Z4168,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1468 u21 21),Z5142,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u108 Z2251 108),(R (R Z6394 u18 18) u82 82),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z3117 57),Z7444,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z802 u8 8),Z4436,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1560 27),(R Z5440 u124 124),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2563 u18 18) u52 52),Z6721,(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3441,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4532,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1617,Z5532,Z1617,Z1617⟩,⟨(R u116 Z2630 116),Z6771,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3689,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1178 85),(R Z4780 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1825,Z5998,Z1825,Z1825⟩,⟨Z2811,(R (R Z6949 u18 18) u82 82),Z2811,Z2811⟩⟩,⟨⟨(R u10 Z482 10),Z3934,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R Z1356 u74 74),Z4953,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2000 101),Z6286,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2934 121),Z7297,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u110 Z706 110),Z4264,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1509,(R Z5215 u112 112),Z1509,Z1509⟩,⟨(R u110 Z2362 110),Z6495,(R u110 Z2362 110),(R u110 Z2362 110)⟩,⟨(R u128 Z3186 128),(R (R Z7520 u18 18) u82 82),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3515,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1012 u18 18) u52 52),Z4604,(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨Z1646,(R Z5689 u112 112),Z1646,Z1646⟩,⟨(R u116 Z2696 116),(R (R Z6803 u18 18) u82 82),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z336,Z3769,Z336,Z336⟩,⟨Z1205,(R Z4811 u8 8),Z1205,Z1205⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6054,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2847,Z6998,Z2847,Z2847⟩⟩,⟨⟨Z565,(R Z4020 u8 8),Z565,Z565⟩,⟨(R u91 Z1384 91),Z5072,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2063 u112 112),Z6320,(R Z2063 u112 112),(R Z2063 u112 112)⟩,⟨(R u57 Z2951 57),Z7344,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u47 Z744 47),Z4316,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1529,Z5329,Z1529,Z1529⟩,⟨(R u47 Z2390 47),Z6558,(R u47 Z2390 47),(R u47 Z2390 47)⟩,⟨Z3211,Z7644,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3579,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4676,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1712,(R Z5819 u112 112),Z1712,Z1712⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6853,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z389,Z3820,Z389,Z389⟩,⟨Z1232,(R Z4849 u8 8),Z1232,Z1232⟩,⟨(R u101 Z1895 101),(R (R Z6116 u18 18) u82 82),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2881 u52 52) u64 64),Z7072,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z619,Z4108,Z619,Z619⟩,⟨(R u27 Z1401 27),Z5117,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u110 (R u108 Z2155 108) 110),(R (R Z6364 u18 18) u82 82),(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7402 u18 18) u82 82),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z780,Z4384,Z780,Z780⟩,⟨Z1545,Z5371,Z1545,Z1545⟩,⟨(R u57 Z2497 57),Z6619,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨(R u128 (R (R Z3316 u112 112) u124 124) 128),Z7745,(R u128 (R (R Z3316 u112 112) u124 124) 128),(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨Z172,Z3639,Z172,Z172⟩,⟨Z1136,(R Z4737 u8 8),Z1136,Z1136⟩,⟨Z1786,(R (R Z5974 u18 18) u82 82),Z1786,Z1786⟩,⟨(R Z2779 u38 38),Z6920,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z405,Z3860,Z405,Z405⟩,⟨Z1251,(R Z4872 u8 8),Z1251,Z1251⟩,⟨Z1958,(R (R Z6238 u18 18) u82 82),Z1958,Z1958⟩,⟨Z2901,Z7115,Z2901,Z2901⟩⟩,⟨⟨(R Z670 u69 69),Z4184,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1473 u21 21),Z5156,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R (R u108 Z2271 108) u112 112),Z6454,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R u121 Z3136 121),Z7453,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z806,Z4456,Z806,Z806⟩,⟨(R u27 Z1570 27),Z5460,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2570 116),Z6729,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3449,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z945 27),Z4548,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1629 u64 64),(R Z5595 u124 124),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u116 Z2674 116),Z6781,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z287,Z3694,Z287,Z287⟩,⟨Z1183,(R Z4788 u8 8),Z1183,Z1183⟩,⟨(R (R Z1844 u44 44) u52 52),Z6020,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2821,(R (R Z6957 u18 18) u82 82),Z2821,Z2821⟩⟩,⟨⟨(R u27 Z522 27),(R Z3984 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1364 27),(R Z4963 u124 124),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2032 u38 38),(R (R Z6296 u18 18) u82 82),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2939 121),(R (R Z7310 u18 18) u82 82),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u110 Z713 110),Z4272,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1513,(R Z5244 u124 124),Z1513,Z1513⟩,⟨(R u110 Z2375 110),Z6524,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨Z3193,(R (R Z7529 u18 18) u82 82),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3546,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1022 116),(R Z4624 u112 112),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u128 Z1650 128),Z5728,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2700,Z6821,Z2700,Z2700⟩⟩,⟨⟨(R Z349 u69 69),Z3783,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1212,(R Z4822 u8 8),Z1212,Z1212⟩,⟨(R u108 Z1862 108),Z6064,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2853,Z7007,Z2853,Z2853⟩⟩,⟨⟨(R u10 Z579 10),(R Z4035 u8 8),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1389 91),Z5078,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2093 121),Z6340,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2955 57),Z7354,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z755,Z4332,Z755,Z755⟩,⟨Z1533,Z5348,Z1533,Z1533⟩,⟨(R u47 Z2395 47),Z6564,(R u47 Z2395 47),(R u47 Z2395 47)⟩,⟨(R u128 Z3241 128),Z7657,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3599,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,Z4696,Z1095,Z1095⟩,⟨(R Z1735 u38 38),(R Z5849 u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2755,Z6881,Z2755,Z2755⟩⟩,⟨⟨Z393,Z3827,Z393,Z393⟩,⟨Z1237,(R Z4854 u8 8),Z1237,Z1237⟩,⟨(R u101 Z1901 101),Z6130,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2889,Z7080,Z2889,Z2889⟩⟩,⟨⟨Z640,Z4136,Z640,Z640⟩,⟨(R u91 Z1421 91),Z5125,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u47 Z2181 47),(R (R Z6368 u18 18) u82 82),(R u47 Z2181 47),(R u47 Z2181 47)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7424,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z787,Z4404,Z787,Z787⟩,⟨Z1549,(R Z5412 u124 124),Z1549,Z1549⟩,⟨(R u121 Z2519 121),Z6702,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3327,Z7774,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z186,Z3645,Z186,Z186⟩,⟨Z1148,(R Z4753 u8 8),Z1148,Z1148⟩,⟨Z1791,Z5985,Z1791,Z1791⟩,⟨Z2790,Z6924,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z424 1),Z3864,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z4886 u8 8) u112 112) u124 124),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1962 37),Z6247,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u128 Z2905 128),Z7125,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z674,Z4208,Z674,Z674⟩,⟨(R u85 Z1487 85),(R Z5177 u112 112),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),Z6460,(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,⟨(R u121 Z3143 121),Z7466,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z814,Z4472,Z814,Z814⟩,⟨(R u91 Z1584 91),(R Z5470 u124 124),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2581 116),Z6736,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3382⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40083 ok40083)
