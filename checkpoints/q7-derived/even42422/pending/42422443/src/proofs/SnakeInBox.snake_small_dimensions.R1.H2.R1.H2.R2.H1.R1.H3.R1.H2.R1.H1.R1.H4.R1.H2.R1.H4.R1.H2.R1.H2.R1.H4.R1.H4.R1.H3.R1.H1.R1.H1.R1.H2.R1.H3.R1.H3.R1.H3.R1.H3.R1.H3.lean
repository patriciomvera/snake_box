import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s40203 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 9932668948) (lf 57349)) (node (lf 8412526040113556504708) (lf 1035935128222482476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12175328519692063621130) (lf 7895981169550786134046) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 15906726115) (lf 999897533902471194) (lf 15906726115) (lf 15906726115))) (node (node (lf 1384601) (lf 3424599) (lf 8781442897289941483546) (lf 1384601)) (node (lf 35737416622125) (lf 900827140743299136) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330785941) (lf 7896107278036934131756) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056437) (lf 990900781685899334) (lf 2056437) (lf 2056437))) (node (node (lf 7822230220957683957892) (lf 878297595049787416) (lf 129754184122416) (lf 7822230220957683957892)) (node (lf 1368215) (lf 1135024766928781398) (lf 1368215) (lf 1368215)) (node (lf 9224371956933029675162) (lf 9298276011418640646208) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816747) (lf 6493992581253686394892) (lf 17114816747) (lf 17114816747))) (node (node (lf 6375596059) (lf 864777999202385950) (lf 1071978764487606340) (lf 6375596059)) (node (lf 4228341791) (lf 9371657643955939688476) (lf 4228341791) (lf 4228341791)) (node (lf 140752589668572) (lf 1112497969007476748) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926889394241) (lf 8781343811501069385742) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1597573) (lf 3211569) (lf 81369229721620) (lf 1597573)) (node (lf 1384489) (lf 1026927929101942830) (lf 1384489) (lf 1384489)) (node (lf 15906611405) (lf 1080989265498505246) (lf 15906611405) (lf 15906611405)) (node (lf 132507057823949) (lf 1112511164757819428) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11611119757) (lf 3228009) (lf 8191345245313766752282) (lf 11611119757)) (node (lf 132504104607917) (lf 1135014321366990912) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967038103) (lf 9150593961442522431532) (lf 14967038103) (lf 14967038103)) (node (lf 8121131109) (lf 140746078945331) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410069) (lf 131951597019160) (lf 14764703824) (lf 3825410069)) (node (lf 12416622761) (lf 1144037463741677664) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218653) (lf 1080990367828721736) (lf 139103322218653) (lf 139103322218653)) (node (lf 14020102025498824900700) (lf 130851279847436) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 999886538786652302) (lf 1116979578335592478) (lf 1062970465587003472) (lf 999886538786652302)) (node (lf 4362592305) (lf 8412490002516081475612) (lf 4362592305) (lf 4362592305)) (node (lf 7852564549) (lf 98415820701710) (lf 7852564549) (lf 7852564549)) (node (lf 141304224751809) (lf 129751902421006) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 8191345242015231868948) (lf 2483200005)) (node (lf 59926403915789) (lf 954870335466537012) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 9371810772940340330536) (lf 16040714439) (lf 16040714439)) (node (lf 69826438291503) (lf 14898937907) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1204243) (lf 3539315) (lf 8781442902787499622436) (lf 1204243)) (node (lf 1482805) (lf 1135017066589290568) (lf 1482805) (lf 1482805)) (node (lf 15101239449) (lf 8265042160611307880494) (lf 15101239449) (lf 15101239449)) (node (lf 16443547861) (lf 639588117464072204) (lf 16443547861) (lf 16443547861))) (node (node (lf 102815008792731) (lf 878300893853155356) (lf 1062946276330995760) (lf 102815008792731)) (node (lf 12953542837) (lf 1144040758518464614) (lf 12953542837) (lf 12953542837)) (node (lf 105785658228184424664121374) (lf 1144046260975550548) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980484317) (lf 8707754992490189996044) (lf 16980484317) (lf 16980484317))) (node (node (lf 1297089473536049180) (lf 900812293779554344) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 581699) (lf 8486403079600620503068) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 135799618699284) (lf 7449927751) (lf 7449927751)) (node (lf 3252619) (lf 8117459183229922230286) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1171591) (lf 3195211) (lf 8781388854094412939290) (lf 1171591)) (node (lf 11142112670088899641358) (lf 878307492936286266) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14430134419) (lf 1080990365681238056) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762097385646) (lf 108863664209988) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 83418980732527781374738436) (lf 3359103) (lf 1071946878650286116) (lf 83418980732527781374738436)) (node (lf 516147) (lf 1117009268907638868) (lf 516147) (lf 516147)) (node (lf 8255152219) (lf 1080990366889197626) (lf 8255152219) (lf 8255152219)) (node (lf 17249018101) (lf 8191020978444014092300) (lf 17249018101) (lf 17249018101))) (node (node (lf 6241361933) (lf 131951865454620) (lf 8781713125362212110384) (lf 6241361933)) (node (lf 12148121757) (lf 8264843990133075312664) (lf 12148121757) (lf 12148121757)) (node (lf 9371950412022486253726) (lf 1135043461646352504) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140204578824383) (lf 6051198666989325418510) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 88255274414891845003001860) (lf 1134999474403246120) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044231) (lf 8486529180390187106332) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121000009) (lf 738675004706947098) (lf 8121000009) (lf 8121000009)) (node (lf 3211535) (lf 693635711039127572) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548869) (lf 3326241) (lf 122055723565076) (lf 548869)) (node (lf 6912548903) (lf 1116999921515298860) (lf 6912548903) (lf 6912548903)) (node (lf 1925325) (lf 9150359766565317345310) (lf 1925325) (lf 1925325)) (node (lf 1941613) (lf 16577232932) (lf 1941613) (lf 1941613))) (node (node (lf 900812294652477572) (lf 3178845) (lf 999883785980379162) (lf 900812294652477572)) (node (lf 1369129474381430828) (lf 963877535526600768) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 134705007206549) (lf 9298059827641410191404) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056439) (lf 1062958375723958342) (lf 2056439) (lf 2056439))) (node (node (lf 5838675991) (lf 878307490654584856) (lf 655428) (lf 5838675991)) (node (lf 1515577) (lf 1026943873429831776) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 1080980472223924296) (lf 68725987057749) (lf 68725987057749)) (node (lf 9372081034554964132026) (lf 8117306059743079727116) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6375858207) (lf 954849991749959710) (lf 990900775847329862) (lf 6375858207)) (node (lf 8523341855) (lf 7379454319987958022172) (lf 8523341855) (lf 8523341855)) (node (lf 15504023779) (lf 999897532962947084) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002361) (lf 7305649321597894688782) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1597575) (lf 3424565) (lf 1071938082557165588) (lf 1597575)) (node (lf 3825606697) (lf 131954482987054) (lf 3825606697) (lf 3825606697)) (node (lf 1695823) (lf 6862963506918730334248) (lf 1695823) (lf 1695823)) (node (lf 132507057627309) (lf 12013928496) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9961448981879698046982) (lf 3178861) (lf 11006410788) (lf 9961448981879698046982)) (node (lf 16174686377) (lf 963880284506996808) (lf 16174686377) (lf 16174686377)) (node (lf 15101255893) (lf 1080989266438029356) (lf 15101255893) (lf 15101255893)) (node (lf 8389566549) (lf 1112511168515915868) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253527) (lf 1134990678310223896) (lf 17180917840) (lf 1253527)) (node (lf 12953526425) (lf 131956697751652) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976811344028) (lf 1135039060915486792) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139105067180253) (lf 8191147079233580695564) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8191210140077751713934) (lf 1144001176099864606) (lf 1071978764487606352) (lf 8191210140077751713934)) (node (lf 8657575985) (lf 9371720694350722990108) (lf 8657575985) (lf 8657575985)) (node (lf 130307497681061) (lf 990890333842407438) (lf 130307497681061) (lf 130307497681061)) (node (lf 141303956250849) (lf 792711605111881742) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1220741) (lf 3440961) (lf 8707863083279293595668) (lf 1220741)) (node (lf 130304007577765) (lf 1026927929504596020) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714383) (lf 9150485872852442087464) (lf 16040714383) (lf 16040714383)) (node (lf 13503584176538181550126) (lf 15972810803) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10403094675) (lf 3424633) (lf 999889283538518052) (lf 10403094675)) (node (lf 11363716797751741530132) (lf 1144024264971190339) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16711950537) (lf 1080987067548958766) (lf 16711950537) (lf 16711950537)) (node (lf 991351) (lf 8190993956846249820172) (lf 991351) (lf 991351))) (node (node (lf 8043618172539944263818) (lf 878307490923020316) (lf 8191246178216592326704) (lf 8043618172539944263818)) (node (lf 12550840493) (lf 138554572365948) (lf 12550840493) (lf 12550840493)) (node (lf 123710025162911) (lf 9298185957018279116896) (lf 123710025162911) (lf 123710025162911)) (node (lf 69827243663455) (lf 999876089399083020) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 11208532131) (lf 963862688562855976) (lf 11208532131) (lf 11208532131)) (node (lf 1859779) (lf 9371846795140289593372) (lf 1859779) (lf 1859779)) (node (lf 131407143297191) (lf 98416223453204) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 990869989521752078) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134610055) (lf 3178833) (lf 10335420442) (lf 10134610055)) (node (lf 131404458762415) (lf 1008913531397734458) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132995625029) (lf 1144046258022760488) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303419363505) (lf 120952453627955) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 86321931657363) (lf 3506559) (lf 8781641061171104284708) (lf 86321931657363)) (node (lf 93696104730989123072213014) (lf 1144030866671910996) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6107586587) (lf 8412616123096857378880) (lf 6107586587) (lf 6107586587)) (node (lf 2056315) (lf 6051225687487578062860) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230805) (lf 1134992877333479452) (lf 1062958370958917700) (lf 121506572230805)) (node (lf 864793395117523100) (lf 8412490000317058220056) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 6510338141) (lf 806222408020246540) (lf 6510338141) (lf 6510338141)) (node (lf 9445881521099733975230) (lf 7305577264003856629774) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125905424130211) (lf 810742500255236140) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466154191170060422) (lf 9371972895929856196636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621361843396968488) (lf 792718200235491354) (lf 1621361843396968488) (lf 1621361843396968488)) (node (lf 3326223) (lf 8781343814799604269076) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548871) (lf 3375401) (lf 792714902841458708) (lf 548871)) (node (lf 11342766215) (lf 1144021519279570988) (lf 11342766215) (lf 11342766215)) (node (lf 1925327) (lf 1080969474288910366) (lf 1925327) (lf 1925327)) (node (lf 68726792429613) (lf 1112497970618089508) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1155211) (lf 3342685) (lf 8707755000186771390490) (lf 1155211)) (node (lf 11879702697) (lf 1026927930309902400) (lf 11879702697) (lf 11879702697)) (node (lf 52232641372183) (lf 1080980470344876076) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056403) (lf 1153057307581481030) (lf 2056403) (lf 2056403))) (node (node (lf 10268893319) (lf 963853892469833752) (lf 15972810820) (lf 10268893319)) (node (lf 8120639541) (lf 131956428857440) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861204) (lf 1080987069293789256) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727732019293) (lf 9445471633052583362572) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 87421577519247) (lf 1008893187278503966) (lf 1153030364848586822) (lf 87421577519247)) (node (lf 17114341567) (lf 8486258964412544385052) (lf 17114341567) (lf 17114341567)) (node (lf 15504007331) (lf 1153057303689166860) (lf 15504007331) (lf 15504007331)) (node (lf 141304358969585) (lf 8707601871202370748430) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1335443) (lf 3408183) (lf 8707754996888236507156) (lf 1335443)) (node (lf 11879653541) (lf 1135014320159031342) (lf 11879653541) (lf 11879653541)) (node (lf 5436465167) (lf 9297933724652820332584) (lf 5436465167) (lf 5436465167)) (node (lf 9298240007368016167116) (lf 13289021510) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11745353871) (lf 3309933) (lf 122056797306916) (lf 11745353871)) (node (lf 434227) (lf 1026930679290298440) (lf 434227) (lf 434227)) (node (lf 15101255881) (lf 1135039059036438572) (lf 15101255881) (lf 15101255881)) (node (lf 7852433461) (lf 1153057309057876060) (lf 7852433461) (lf 7852433461))) (node (node (lf 1515673) (lf 711654512359882780) (lf 140752253354076) (lf 1515673)) (node (lf 9150449853405299277976) (lf 1135032463510175844) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1826911) (lf 9372081006510169096264) (lf 1826911) (lf 1826911)) (node (lf 141304224719069) (lf 990868890010025996) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 4362330137) (lf 783718703467708456) (lf 8707863122861712195676) (lf 4362330137)) (node (lf 141300197744817) (lf 9150368772665060474908) (lf 141300197744817) (lf 141300197744817)) (node (lf 129757741858980) (lf 1153019920428040206) (lf 129757741858980) (lf 129757741858980)) (node (lf 9482770506747171700960) (lf 8781442890692871716878) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 90170288537626) (lf 11074183301)) (node (lf 15906218149) (lf 131954483036212) (lf 15906218149) (lf 15906218149)) (node (lf 184724396580942) (lf 9298113868637915480104) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735759) (lf 891809487940640816) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14161240211) (lf 3539321) (lf 891802891542118436) (lf 14161240211)) (node (lf 101716973625493) (lf 1008922877850550356) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867253227720) (lf 1117024660661141550) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2040055) (lf 5682263784414951669772) (lf 2040055) (lf 2040055))) (node (node (lf 1946378261) (lf 954870333855924252) (lf 999895880608383024) (lf 1946378261)) (node (lf 16980074669) (lf 139654084452478) (lf 16980074669) (lf 16980074669)) (node (lf 140202699612319) (lf 9298276029010826690656) (lf 140202699612319) (lf 140202699612319)) (node (lf 115457138711704186634616894) (lf 8191345237617185357836) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1351717) (lf 1026913083346157608) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 9298113862040845713436) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108016365720617126) (lf 1112510064172433428) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424519) (lf 8707854072781503954958) (lf 3424519) (lf 3424519)))) (node (node (node (lf 13356032135) (lf 3293521) (lf 130852219371546) (lf 13356032135)) (node (lf 855780697969049742) (lf 131953878720570) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 51132995510293) (lf 1080966176693501996) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507124990128) (lf 129754385449028) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 117108525703317) (lf 702645114081869848) (lf 9445732855025110859812) (lf 117108525703317)) (node (lf 1515671) (lf 1026938375871692886) (lf 1515671) (lf 1515671)) (node (lf 14832853203) (lf 9150593972437638709312) (lf 14832853203) (lf 14832853203)) (node (lf 8389615675) (lf 7305604284502109274124) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312397) (lf 756691608145297438) (lf 122052099571780) (lf 10537312397)) (node (lf 1135009372759752860) (lf 9371846792941266337816) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 70925010313297) (lf 1112473779751305228) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841401) (lf 8707529813608332689422) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 125906229469349) (lf 900827139401121836) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528773) (lf 1135039057962696732) (lf 4899528773) (lf 4899528773)) (node (lf 1925227) (lf 891811142845382682) (lf 1925227) (lf 1925227)) (node (lf 3375385) (lf 738671707312914452) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 8191147083631627206676) (lf 1106053)) (node (lf 11745419399) (lf 954870335063883822) (lf 11745419399) (lf 11745419399)) (node (lf 1925339) (lf 1080987066475216926) (lf 1925339) (lf 1925339)) (node (lf 1639378441399468076) (lf 990882084149420068) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1206980094170578948) (lf 3318163) (lf 999883785980477466) (lf 1206980094170578948)) (node (lf 16174686383) (lf 131954483134528) (lf 16174686383) (lf 16174686383)) (node (lf 14967038163) (lf 8265105209906579554348) (lf 14967038163) (lf 14967038163)) (node (lf 1728691) (lf 135804584968272) (lf 1728691) (lf 1728691))) (node (node (lf 14429708439) (lf 1026904287253135384) (lf 122059079008326) (lf 14429708439)) (node (lf 3825541145) (lf 1117015865977405536) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441811996) (lf 8486529204579442917448) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 14020102025499227619436) (lf 9395896332) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 122608365592731) (lf 1035914785042776094) (lf 8781650087062056714310) (lf 122608365592731)) (node (lf 12819226783) (lf 9371702679952213475356) (lf 12819226783) (lf 12819226783)) (node (lf 6778806341) (lf 806229005224329230) (lf 6778806341) (lf 6778806341)) (node (lf 141304358904001) (lf 108861181181966) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1089541) (lf 3359035) (lf 999880487445594132) (lf 1089541)) (node (lf 1417261) (lf 878307492533633076) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 7084360464600666636328) (lf 7449862223) (lf 7449862223)) (node (lf 9298226494919463764140) (lf 974928) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11879440525) (lf 3359091) (lf 792723698934480932) (lf 11879440525)) (node (lf 1482931) (lf 131954818244680) (lf 1482931) (lf 1482931)) (node (lf 14430052505) (lf 9372080991117006307372) (lf 14430052505) (lf 14430052505)) (node (lf 16712114357) (lf 5682236762817187397644) (lf 16712114357) (lf 16712114357))) (node (node (lf 85232590831888008332066826) (lf 774704907143184412) (lf 891809487940780080) (lf 85232590831888008332066826)) (node (lf 12819325083) (lf 1117019160754192486) (lf 12819325083) (lf 12819325083)) (node (lf 69825364451415) (lf 9298185950421209350228) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249050845) (lf 1152998479011282956) (lf 17249050845) (lf 17249050845))) (node (node (lf 6509797401) (lf 837761898996252712) (lf 9445804944504986124382) (lf 6509797401)) (node (lf 141300197695665) (lf 1080969474154692636) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 9932529684) (lf 1892455) (lf 1892455)) (node (lf 9482770504547611443392) (lf 999877188910612494) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 4764852231) (lf 3342661) (lf 738675006653104154) (lf 4764852231)) (node (lf 1433647) (lf 1135014320561684532) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 9371954888128416448552) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017742) (lf 1062946276330856496) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46731190542357) (lf 3391869) (lf 8781541981979301953572) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 1035944475614822484) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867253129368) (lf 9371846808334429126708) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2039929) (lf 666609715228344332) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069845) (lf 1026906486276390940) (lf 8707854091473201627184) (lf 51129237069845)) (node (lf 16980123829) (lf 1144050657881211000) (lf 16980123829) (lf 16980123829)) (node (lf 8265145767599913156766) (lf 9150621013826612281444) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358985919) (lf 8707863078881247084556) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 55528894341157) (lf 131952670761000) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848834) (lf 8412724189696705167388) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6913040425) (lf 1062947928283119636) (lf 6913040425) (lf 6913040425)) (node (lf 3260685) (lf 9445795893325266255886) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11342651527) (lf 3490133) (lf 792718202181648410) (lf 11342651527)) (node (lf 8781505959783715618958) (lf 1135009370007896122) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308434414017740820) (lf 8412580083304722071596) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007733) (lf 140754065293380) (lf 1007733) (lf 1007733))) (node (node (lf 6641530511650192507012) (lf 756688309610414104) (lf 108863462883376) (lf 6641530511650192507012)) (node (lf 1466519) (lf 131955758227542) (lf 1466519) (lf 1466519)) (node (lf 16846151899) (lf 9150611986836148224064) (lf 16846151899) (lf 16846151899)) (node (lf 17114833147) (lf 8707556834106585333772) (lf 17114833147) (lf 17114833147))) (node (node (lf 990878240020267148) (lf 878297595452440606) (lf 999920069864292420) (lf 990878240020267148)) (node (lf 4362592303) (lf 8264852999531353325596) (lf 4362592303) (lf 4362592303)) (node (lf 15101321437) (lf 9396215820) (lf 15101321437) (lf 15101321437)) (node (lf 70927023808577) (lf 84671925010446) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6641602578041397330052) (lf 1008913530458210348) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 745551) (lf 6346436652957855711262) (lf 745551) (lf 745551)) (node (lf 7449960547) (lf 135800021450778) (lf 7449960547) (lf 7449960547)) (node (lf 3162395) (lf 8191093040436098662420) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 90117) (lf 3178785) (lf 108861583835156) (lf 90117)) (node (lf 8412526040113757855876) (lf 131952939196460) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1695949) (lf 8264916051025648255006) (lf 1695949) (lf 1695949)) (node (lf 16846266603) (lf 1062947928685772826) (lf 16846266603) (lf 16846266603))) (node (node (lf 1646745) (lf 3490135) (lf 891797393312874522) (lf 1646745)) (node (lf 35737416622121) (lf 954868683447631936) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443482325) (lf 8265042159511796252716) (lf 16443482325) (lf 16443482325)) (node (lf 2007267) (lf 1112510067527876678) (lf 2007267) (lf 2007267))) (node (node (lf 7822230220957885309060) (lf 810731505138958360) (lf 130853695766576) (lf 7822230220957885309060)) (node (lf 2023591) (lf 1144031962425442390) (lf 2023591) (lf 2023591)) (node (lf 1810525) (lf 9372062987713613070400) (lf 1810525) (lf 1810525)) (node (lf 17114816731) (lf 738667309266403340) (lf 17114816731) (lf 17114816731))) (node (node (lf 2080563215) (lf 878307491057238046) (lf 1153043558988234820) (lf 2080563215)) (node (lf 8523341883) (lf 6346436651858344083484) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 98415686582284) (lf 6913040483) (lf 6913040483)) (node (lf 70926620958785) (lf 90169483231246) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1138823) (lf 3309873) (lf 990873288056537108) (lf 1138823)) (node (lf 31339370061861) (lf 1035923581135798318) (lf 31339370061861) (lf 31339370061861)) (node (lf 14832738445) (lf 1117024659587399710) (lf 14832738445) (lf 14832738445)) (node (lf 132507057823917) (lf 1112518861339328548) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13758734477) (lf 3309929) (lf 9445723842328297963546) (lf 13758734477)) (node (lf 16174686381) (lf 1144019867797536832) (lf 16174686381) (lf 16174686381)) (node (lf 14430036119) (lf 9298167914032467279916) (lf 14430036119) (lf 14430036119)) (node (lf 8121131093) (lf 140749501890640) (lf 8121131093) (lf 8121131093))) (node (node (lf 1261038683667218452) (lf 131954482806808) (lf 14898937936) (lf 1261038683667218452)) (node (lf 12416622745) (lf 1035953267949748324) (lf 12416622745) (lf 12416622745)) (node (lf 139103053717661) (lf 9150620998433449492552) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224768237) (lf 140746884644876) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 999903581552459926) (lf 1116999920575774750) (lf 1071977664975962192) (lf 999903581552459926)) (node (lf 8657575999) (lf 1080958479038251036) (lf 8657575999) (lf 8657575999)) (node (lf 6778560549) (lf 135799216046094) (lf 6778560549) (lf 6778560549)) (node (lf 141304224686305) (lf 130851414065166) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 8707854076080038838292) (lf 4630683653)) (node (lf 1351106279510409228) (lf 1008905281906409524) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13893165199) (lf 8412616109902717845544) (lf 13893165199) (lf 13893165199)) (node (lf 13503584176538450182222) (lf 14899634270) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1812111379) (lf 3252619) (lf 891802890871013412) (lf 1812111379)) (node (lf 31339638464533) (lf 1135017070347386952) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711852233) (lf 1080973873409228846) (lf 16711852233) (lf 16711852233)) (node (lf 16443547829) (lf 7305550241306580729868) (lf 16443547829) (lf 16443547829))) (node (node (lf 120407194820755) (lf 837755301926486044) (lf 1071953475719954480) (lf 120407194820755)) (node (lf 12953542829) (lf 1144040762276560998) (lf 12953542829) (lf 12953542829)) (node (lf 105785658228184424395685918) (lf 9298276022413756923988) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445872513900345131228) (lf 8781541968785162420236) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1297089473536049176) (lf 900827139132686376) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 811075) (lf 1080973872201269276) (lf 811075) (lf 811075)) (node (lf 7449927719) (lf 891794094777851924) (lf 7449927719) (lf 7449927719)) (node (lf 3318163) (lf 8707754993589701623822) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 3260747) (lf 96767358402586) (lf 1237127)) (node (lf 11142328850567662002214) (lf 900827140340645946) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14698569875) (lf 9150620980841263448104) (lf 14698569875) (lf 14698569875)) (node (lf 9372022478413690945710) (lf 135802974158916) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 83418980840614172431630340) (lf 3383707) (lf 1153011673150914596) (lf 83418980840614172431630340)) (node (lf 417831) (lf 1135023663659057236) (lf 417831) (lf 417831)) (node (lf 6241869851) (lf 1117024661466447930) (lf 6241869851) (lf 6241869851)) (node (lf 16712114361) (lf 8707529812508821061644) (lf 16712114361) (lf 16712114361))) (node (node (lf 51129237020685) (lf 131954482839580) (lf 108857020432452) (lf 51129237020685)) (node (lf 16980025517) (lf 1080949682676662296) (lf 16980025517) (lf 16980025517)) (node (lf 1843297) (lf 1144050660901109880) (lf 1843297) (lf 1843297)) (node (lf 140203773386943) (lf 81373390077966) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88255274414894044026257412) (lf 1135014319756378152) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466157489772093634) (lf 1080989265364287516) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8120999977) (lf 806234503587856410) (lf 8120999977) (lf 8120999977)) (node (lf 3244303) (lf 693635711844433940) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 90119) (lf 3195173) (lf 129752305074196) (lf 90119)) (node (lf 6912598055) (lf 1135001673426501676) (lf 6912598055) (lf 6912598055)) (node (lf 1679499) (lf 9371720695450234617886) (lf 1679499) (lf 1679499)) (node (lf 68726792478821) (lf 98417297096740) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 106507) (lf 3195229) (lf 1071941381092048922) (lf 106507)) (node (lf 1369129474381430824) (lf 1008911878976176192) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1098999269653364884) (lf 9371846803936382615596) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023651) (lf 1071965574978715718) (lf 2023651) (lf 2023651))) (node (node (lf 5838725143) (lf 900827138058944536) (lf 14764703812) (lf 5838725143)) (node (lf 4362543157) (lf 1035951068926492768) (lf 4362543157) (lf 4362543157)) (node (lf 53332555767837) (lf 9298113886230101524552) (lf 53332555767837) (lf 53332555767837)) (node (lf 2072701) (lf 8191093036038052151308) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915351) (lf 954870333990141982) (lf 999907975236288582) (lf 52228882915351)) (node (lf 12953575611) (lf 7822176177757792567324) (lf 12953575611) (lf 12953575611)) (node (lf 15772459235) (lf 1112511163147206668) (lf 15772459235) (lf 15772459235)) (node (lf 141304359002353) (lf 738668409583337486) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1204363) (lf 3506485) (lf 1153002877057794068) (lf 1204363)) (node (lf 10920724719606218145828) (lf 1116988374428614702) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 5436465223) (lf 7822194198753371848744) (lf 5436465223) (lf 5436465223)) (node (lf 139104127590605) (lf 1466436) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9961593097067773902854) (lf 3195245) (lf 108862657576996) (lf 9961593097067773902854)) (node (lf 16174817457) (lf 1008916277022687304) (lf 16174817457) (lf 16174817457)) (node (lf 14430150857) (lf 9150611975841031946284) (lf 14430150857) (lf 14430150857)) (node (lf 8389566517) (lf 1062970470351863900) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416393365) (lf 1135014318682636312) (lf 122060555403356) (lf 12416393365)) (node (lf 16711688377) (lf 1117018061242564708) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811278492) (lf 1144046260170244168) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980599021) (lf 8781442889593360089100) (lf 16980599021) (lf 16980599021))) (node (node (lf 2080612377) (lf 1144021518340046878) (lf 1153043558988234832) (lf 2080612377)) (node (lf 11806492703664705568816) (lf 7379481341585722294300) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 134706081079461) (lf 999897533097164814) (lf 134706081079461) (lf 134706081079461)) (node (lf 141303956250817) (lf 8117360104038119899150) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1351813) (lf 3522881) (lf 8781650059574266019860) (lf 1351813)) (node (lf 11879686285) (lf 1035926879670681652) (lf 11879686285) (lf 11879686285)) (node (lf 1513262256791076936) (lf 9371846801737359360040) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140203907735787) (lf 15973376110) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161191059) (lf 3449251) (lf 1062939679261229092) (lf 14161191059)) (node (lf 93091568007182266614972436) (lf 1144024269602144328) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101141145) (lf 9150593962542034059310) (lf 15101141145) (lf 15101141145)) (node (lf 1040503) (lf 8707502790911056789516) (lf 1040503) (lf 1040503))) (node (node (lf 8043618171440365453450) (lf 900805696709787676) (lf 8707755012281399296048) (lf 8043618171440365453450)) (node (lf 12550840477) (lf 138554572824700) (lf 12550840477) (lf 12550840477)) (node (lf 140202833862863) (lf 1117024664016584800) (lf 140202833862863) (lf 140202833862863)) (node (lf 69826438225983) (lf 1062926485121794060) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15235063971) (lf 963877533915988008) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 8412670146501176623132) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846534) (lf 135799618797588) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3547567) (lf 999877188910710798) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3211601) (lf 120956614574106) (lf 11208351879)) (node (lf 131403519221903) (lf 1026922978950807610) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132995624981) (lf 9298275998224501112872) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303419347121) (lf 120958292295748) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 99516071190675) (lf 3539327) (lf 9445723847825856102436) (lf 99516071190675)) (node (lf 1515699) (lf 1008923973604081750) (lf 1515699) (lf 1515699)) (node (lf 8255135771) (lf 1080973874617188416) (lf 8255135771) (lf 8255135771)) (node (lf 8523849851) (lf 84671790792716) (lf 8523849851) (lf 8523849851))) (node (node (lf 10537361549) (lf 1135014318951071772) (lf 1071965570347876420) (lf 10537361549)) (node (lf 1135012671697354924) (lf 9150395792063801491480) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 70925010329681) (lf 1112467182681440268) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881518900173848766) (lf 666610815545278478) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 125906229436579) (lf 878300894926897196) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 1080990364875931676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621351947657871400) (lf 98416626008090) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3195157) (lf 9445426601454356086804) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286739) (lf 3457321) (lf 7305703368091958116372) (lf 286739)) (node (lf 15503532199) (lf 878300895061114926) (lf 15503532199) (lf 15503532199)) (node (lf 1695883) (lf 1080973872335487006) (lf 1695883) (lf 1695883)) (node (lf 1639378441399517284) (lf 90165322604580) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1171595) (lf 3162463) (lf 8781541976481743814682) (lf 1171595)) (node (lf 132503030849705) (lf 1035933476740448320) (lf 132503030849705) (lf 132503030849705)) (node (lf 12618104422856248672278) (lf 9150539918246993887276) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056371) (lf 120952453726259) (lf 2056371) (lf 2056371))) (node (node (lf 14429659287) (lf 963877532842246168) (lf 17180917828) (lf 14429659287)) (node (lf 4362543145) (lf 131956428505155) (lf 4362543145) (lf 4362543145)) (node (lf 12839366271999406669852) (lf 9150593976835685220424) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889492573) (lf 96766418878476) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122606218076311) (lf 1008913529518686238) (lf 8707854103567829532742) (lf 122606218076311)) (node (lf 12819325103) (lf 1080956280014962716) (lf 12819325103) (lf 12819325103)) (node (lf 15772442787) (lf 666610813599121422) (lf 15772442787) (lf 15772442787)) (node (lf 141304358969569) (lf 9445471634152094990350) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1597587) (lf 3424567) (lf 8781541973183208931348) (lf 1597587)) (node (lf 12416524453) (lf 1144021519413788718) (lf 12416524453) (lf 12416524453)) (node (lf 6375989319) (lf 9371720700947792756776) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007368016167084) (lf 16577511494) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13892837519) (lf 3285391) (lf 129753378816036) (lf 13892837519)) (node (lf 483379) (lf 1035937874786959432) (lf 483379) (lf 483379)) (node (lf 16711950551) (lf 1144046258291195948) (lf 16711950551) (lf 16711950551)) (node (lf 16980582645) (lf 1062971569863491678) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269787) (lf 878288799225069596) (lf 129757271130206) (lf 1269787)) (node (lf 1531963) (lf 1144039659006836836) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 8412724220483030745172) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249050869) (lf 999876089398984716) (lf 17249050869) (lf 17249050869))) (node (node (lf 6509813785) (lf 878297596123529256) (lf 8781650099156684619868) (lf 6509813785)) (node (lf 12953526449) (lf 1080966175619760156) (lf 12953526449) (lf 12953526449)) (node (lf 134155788370084) (lf 1112473780288176148) (lf 134155788370084) (lf 134155788370084)) (node (lf 9482770506747171700928) (lf 891790796243107854) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1105927) (lf 3227973) (lf 6493992588950267789338) (lf 1105927)) (node (lf 130303739076749) (lf 1116991672963498036) (lf 130303739076749) (lf 130303739076749)) (node (lf 184724396580936) (lf 1080987067146305576) (lf 184724396580936) (lf 184724396580936)) (node (lf 140203907735727) (lf 1112497971423395888) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 8117459195324550135844) (lf 7748434236364146507923)) (node (lf 12148056213) (lf 1026937272601968724) (lf 12148056213) (lf 12148056213)) (node (lf 1008923978503880856) (lf 1135039059170656302) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2089207) (lf 6051198665889813790732) (lf 2089207) (lf 2089207))) (node (node (lf 1946378253) (lf 963877533110681628) (lf 1062946276331094064) (lf 1946378253)) (node (lf 16980074653) (lf 1135043454868357240) (lf 16980074653) (lf 16980074653)) (node (lf 140202699579551) (lf 9372063005305799114848) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457101795695841518534718) (lf 8707854071681992327180) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 29140078370853) (lf 1026927928699289640) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940565910645915652) (lf 8265105201110486532124) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870067985174806694) (lf 999880487445356564) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178765) (lf 8781641049076476379150) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1253511) (lf 3342673) (lf 140747824168986) (lf 1253511)) (node (lf 1071961176731410598) (lf 131954483085370) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 64327135043605) (lf 9150422824656682041388) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837104) (lf 130849266237491) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 99516071190661) (lf 878287699444989976) (lf 8781713118765142343716) (lf 99516071190661)) (node (lf 2023609) (lf 1035945571368353878) (lf 2023609) (lf 2023609)) (node (lf 16846135515) (lf 9298167925027583557696) (lf 16846135515) (lf 16846135515)) (node (lf 8523833451) (lf 693631313797922828) (lf 8523833451) (lf 8523833451))) (node (node (lf 121506572181645) (lf 878294296917508126) (lf 129749620490308) (lf 121506572181645)) (node (lf 1135012671294636188) (lf 1080987066072563736) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 6510321745) (lf 1112479277309526028) (lf 6510321745) (lf 6510321745)) (node (lf 70927023841377) (lf 8781316789903305113614) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 125905424130181) (lf 954870334929666092) (lf 125905424130181) (lf 125905424130181)) (node (lf 5436416071) (lf 1144046257217454108) (lf 5436416071) (lf 5436416071)) (node (lf 7449976939) (lf 1112497969947000858) (lf 7449976939) (lf 7449976939)) (node (lf 3408153) (lf 7305649324896429572116) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 8707655917696434176020) (lf 1138821)) (node (lf 15503581351) (lf 1008901983371526190) (lf 15503581351) (lf 15503581351)) (node (lf 1794187) (lf 9150593953745941037086) (lf 1794187) (lf 1794187)) (node (lf 132507057873125) (lf 990890335318802468) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1206988890263601156) (lf 3342687) (lf 1062934181703188506) (lf 1206988890263601156)) (node (lf 11879686313) (lf 1116998270033264704) (lf 11879686313) (lf 11879686313)) (node (lf 14430134471) (lf 9150548925446248644652) (lf 14430134471) (lf 14430134471)) (node (lf 9224480056518695862450) (lf 129754385449040) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429642887) (lf 1026927927625547800) (lf 129755660517446) (lf 14429642887)) (node (lf 8120639529) (lf 1135030260728823904) (lf 8120639529) (lf 8120639529)) (node (lf 123709890977949) (lf 1080989268317077576) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025499227619420) (lf 120955675049996) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 122606218043535) (lf 1035935127282958366) (lf 9445732873716808532038) (lf 122606218043535)) (node (lf 17114325167) (lf 6862963500321660567580) (lf 17114325167) (lf 17114325167)) (node (lf 59930162520101) (lf 1112479277443743758) (lf 59930162520101) (lf 59930162520101)) (node (lf 141304358772929) (lf 9530114062) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 1062930883168305172) (lf 1409392645)) (node (lf 26941055082509) (lf 900818890849321012) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989263) (lf 1080966176425066536) (lf 6375989263) (lf 6375989263)) (node (lf 9298240007367613317292) (lf 2023504) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1450127) (lf 3391859) (lf 792723699739787300) (lf 1450127)) (node (lf 1532083) (lf 131954818703432) (lf 1532083) (lf 1532083)) (node (lf 16711868569) (lf 1080966176827719726) (lf 16711868569) (lf 16711868569)) (node (lf 16980549861) (lf 6051171644292049518604) (lf 16980549861) (lf 16980549861))) (node (node (lf 85232590957989897477251082) (lf 878296495806578716) (lf 96762392510512) (lf 85232590957989897477251082)) (node (lf 16845889723) (lf 1117019164512288870) (lf 16845889723) (lf 16845889723)) (node (lf 69825364418591) (lf 1080990368634028116) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664527069) (lf 891789697402585100) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6510092317) (lf 878304193193394216) (lf 6510092317) (lf 6510092317)) (node (lf 1153027620231119024) (lf 7822320292945868685340) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449927779) (lf 12013699092) (lf 7449927779) (lf 7449927779)) (node (lf 9482761497348356702400) (lf 1062927584633323534) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4764917767) (lf 3162439) (lf 8117306067439661121562) (lf 4764917767)) (node (lf 61027123601455) (lf 1144013270727770164) (lf 61027123601455) (lf 61027123601455)) (node (lf 14698586323) (lf 8486529186987256873000) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762366017710) (lf 1062946277069520944) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46732801155093) (lf 3416479) (lf 990882084149657636) (lf 46732801155093)) (node (lf 466995) (lf 131955623551060) (lf 466995) (lf 466995)) (node (lf 1117015867118911640) (lf 9371846811632964010042) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8658034805) (lf 7305577262904345001996) (lf 8658034805) (lf 8658034805))) (node (node (lf 51129237069837) (lf 1026927927893983260) (lf 8781641067768174051376) (lf 51129237069837)) (node (lf 12953428125) (lf 1144052853146370172) (lf 12953428125) (lf 12953428125)) (node (lf 9371954918371161194654) (lf 1117024664285020260) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358887647) (lf 8781650055176219508748) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 55528894275589) (lf 131954482937896) (lf 55528894275589) (lf 55528894275589)) (node (lf 98530627489893313900199942) (lf 1080987066340999196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121016393) (lf 1112518860265586708) (lf 8121016393) (lf 8121016393)) (node (lf 3293453) (lf 6051225691885624573972) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1253509) (lf 3539285) (lf 8117360110635189665818) (lf 1253509)) (node (lf 1071961176664227982) (lf 1135014320964337722) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308438262509764628) (lf 9150449846254446313516) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007699) (lf 108857020432435) (lf 1007699) (lf 1007699))) (node (node (lf 7822122132367603810436) (lf 878294296514854936) (lf 11811815472) (lf 7822122132367603810436)) (node (lf 1564839) (lf 1117010364661170262) (lf 1564839) (lf 1564839)) (node (lf 14967070875) (lf 1117024661869101120) (lf 14967070875) (lf 14967070875)) (node (lf 16980599019) (lf 8781343810401557757964) (lf 16980599019) (lf 16980599019))) (node (node (lf 1302559) (lf 810734803673841694) (lf 1062970465587003460) (lf 1302559)) (node (lf 4362592287) (lf 8412426952121298173980) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490653) (lf 16577036300) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023611969) (lf 693632412504244238) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8412526040113757855906) (lf 1026915282369413164) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 876623) (lf 1080956280149180446) (lf 876623) (lf 876623)) (node (lf 8255299691) (lf 990876586591281178) (lf 8255299691) (lf 8255299691)) (node (lf 3195163) (lf 8707601874500905631764) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 155653) (lf 3211553) (lf 9932767252) (lf 155653)) (node (lf 1368103) (lf 131954482970668) (lf 1368103) (lf 1368103)) (node (lf 1679555) (lf 8412490003615593103390) (lf 1679555) (lf 1679555)) (node (lf 16040943843) (lf 11006271524) (lf 16040943843) (lf 16040943843))) (node (node (lf 1646761) (lf 3539287) (lf 84667764604954) (lf 1646761)) (node (lf 35737416605737) (lf 954870336271843392) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832803989) (lf 8412616112101741101100) (lf 14832803989) (lf 14832803989)) (node (lf 2007251) (lf 999907980940656710) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 878300893584719896) (lf 140749300564016) (lf 1237015)) (node (lf 2023575) (lf 1144031966183538774) (lf 2023575) (lf 2023575)) (node (lf 53332555817045) (lf 9372081002112122585152) (lf 53332555817045) (lf 53332555817045)) (node (lf 17114816699) (lf 7305649320498383061004) (lf 17114816699) (lf 17114816699))) (node (node (lf 4228112399) (lf 900806796221415454) (lf 1071986461069115460) (lf 4228112399)) (node (lf 4228243487) (lf 6420223628153316507676) (lf 4228243487) (lf 4228243487)) (node (lf 7181475939) (lf 135799081926668) (lf 7181475939) (lf 7181475939)) (node (lf 14167680482238421270592) (lf 6493992582353198022670) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 1204359) (lf 3375413) (lf 999880487445495828) (lf 1204359)) (node (lf 3288670245) (lf 1035935128356700206) (lf 3288670245) (lf 3288670245)) (node (lf 15906480269) (lf 1135039058096914462) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091597) (lf 1153019921904435236) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7527046286980775231620) (lf 3391851) (lf 8781650062872800903194) (lf 7527046286980775231620)) (node (lf 12953460905) (lf 1144021520621748288) (lf 12953460905) (lf 12953460905)) (node (lf 118211661586583) (lf 9371954890327439704108) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131061) (lf 140754065293392) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893333) (lf 1116976279800709144) (lf 15838576720) (lf 10268893333)) (node (lf 16711622837) (lf 1035953271707844708) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811344076) (lf 9371981927318366765128) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224768221) (lf 792710504794947596) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 999903581552459918) (lf 1134993976845107230) (lf 1153042459476590672) (lf 999903581552459918)) (node (lf 4362543153) (lf 9150359765465805717532) (lf 4362543153) (lf 4362543153)) (node (lf 59930162274341) (lf 891811142040076302) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224686273) (lf 792711604306575374) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 8781641052375011262484) (lf 4630814725)) (node (lf 1351139264859242508) (lf 1008913530995081268) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 16040845519) (lf 8486403086197690269736) (lf 16040845519) (lf 16040845519)) (node (lf 13503516619794991923246) (lf 16577708126) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1812127763) (lf 3375481) (lf 90165322743844) (lf 1812127763)) (node (lf 11363446580124630417428) (lf 1144024264971190283) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14295834777) (lf 9371846805035894243374) (lf 14295834777) (lf 14295834777)) (node (lf 16443416757) (lf 639588118269378572) (lf 16443416757) (lf 16443416757))) (node (node (lf 6862900449933387776138) (lf 878304192388087836) (lf 891809488611885104) (lf 6862900449933387776138)) (node (lf 12953542813) (lf 136355549110392) (lf 12953542813) (lf 12953542813)) (node (lf 140202833862875) (lf 1080987070233313366) (lf 140202833862875) (lf 140202833862875)) (node (lf 2089087) (lf 9445624755439914237964) (lf 2089087) (lf 2089087))) (node (node (lf 1297089473536032792) (lf 954855489308098600) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1630403) (lf 9150485866255372320796) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1112497969544347668) (lf 6912794663) (lf 6912794663)) (node (lf 3416479) (lf 8781541969884674048014) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1368199) (lf 3293515) (lf 10335322138) (lf 1368199)) (node (lf 91277957943850287122137102) (lf 954870335869190202) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8043744303020015894674) (lf 1117024660258488360) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419363565) (lf 12013142084) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 83418980840616371454885892) (lf 3408255) (lf 8191345250811324891172) (lf 83418980840616371454885892)) (node (lf 417815) (lf 1135023667417153620) (lf 417815) (lf 417815)) (node (lf 8255168603) (lf 1135039059975962682) (lf 8255168603) (lf 8255168603)) (node (lf 17249018041) (lf 8781316788803793485836) (lf 17249018041) (lf 17249018041))) (node (node (lf 86322065875085) (lf 1116978478823964700) (lf 990900775847247940) (lf 86322065875085)) (node (lf 16980025501) (lf 6641539518842936737816) (lf 16980025501) (lf 16980025501)) (node (lf 53332690051153) (lf 1144052859924365436) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445881521099734106334) (lf 6493920524759159963662) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88255274414894044227608580) (lf 1144006673658003496) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7896134315035445444742) (lf 9150611967044938924060) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6778593321) (lf 10335182874) (lf 6778593321) (lf 6778593321)) (node (lf 3260687) (lf 8117261028144852451348) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 155655) (lf 3227941) (lf 130851816718356) (lf 155655)) (node (lf 11342766243) (lf 1135014320024813612) (lf 11342766243) (lf 11342766243)) (node (lf 1695939) (lf 1080959578684112926) (lf 1695939) (lf 1695939)) (node (lf 59930565189677) (lf 135800692441124) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 122891) (lf 3244381) (lf 1153006175592677402) (lf 122891)) (node (lf 1369129474381414440) (lf 1008913531800387648) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1761367) (lf 7896161321232462676012) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 1112519963132674118) (lf 2023635) (lf 2023635))) (node (node (lf 10268893331) (lf 954846693215076376) (lf 14898937924) (lf 10268893331)) (node (lf 3825639465) (lf 1035951072684589152) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057693) (lf 9371900862525073948744) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889607277) (lf 8707601870102859120652) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 52228882915343) (lf 963857191004717086) (lf 1062958370958999622) (lf 52228882915343)) (node (lf 12953575599) (lf 8264898035527627112476) (lf 12953575599) (lf 12953575599)) (node (lf 15369789603) (lf 1112519959240359948) (lf 15369789603) (lf 15369789603)) (node (lf 141304359002337) (lf 8117306060842591354894) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1335435) (lf 3522869) (lf 891794095449096212) (lf 1335435)) (node (lf 11342766245) (lf 1116999921649516590) (lf 11342766245) (lf 11342766245)) (node (lf 6376005711) (lf 8412490009113151242280) (lf 6376005711) (lf 6376005711)) (node (lf 139104127590573) (lf 2023492) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961593105863866925062) (lf 3244397) (lf 11006509092) (lf 9961593105863866925062)) (node (lf 8855301943827497320616) (lf 1008916280780783688) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16711868629) (lf 1080990365949673516) (lf 16711868629) (lf 16711868629)) (node (lf 7852564565) (lf 1112518865097424988) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253525) (lf 1143997877564981272) (lf 129757136912476) (lf 1253525)) (node (lf 16711622825) (lf 1117018065000661092) (lf 16711622825) (lf 16711622825)) (node (lf 9298154428528259072156) (lf 9298276015816687157320) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980599005) (lf 891789696731480076) (lf 16980599005) (lf 16980599005))) (node (node (lf 4362330141) (lf 774711504212951080) (lf 1153051255569743952) (lf 4362330141)) (node (lf 12953575601) (lf 7895990175650529263644) (lf 12953575601) (lf 12953575601)) (node (lf 134156258156770) (lf 1112511163281424398) (lf 134156258156770) (lf 134156258156770)) (node (lf 141303956119745) (lf 8191147080333092323342) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 9445732846229017837588) (lf 10000375941)) (node (lf 15906250925) (lf 1035935128759353396) (lf 15906250925) (lf 15906250925)) (node (lf 1513262256791076936) (lf 8265096200508301541416) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140203907735783) (lf 17181335680) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403111059) (lf 3473785) (lf 1071946878650187812) (lf 10403111059)) (node (lf 12416622757) (lf 963886881576763476) (lf 12416622757) (lf 12416622757)) (node (lf 16711950489) (lf 9298167915131978907694) (lf 16711950489) (lf 16711950489)) (node (lf 974951) (lf 8781289767206029213708) (lf 974951) (lf 974951))) (node (node (lf 8043618172539877081226) (lf 900827138327379996) (lf 8781541988576371720240) (lf 8043618172539877081226)) (node (lf 16980074677) (lf 139654083993726) (lf 16980074677) (lf 16980074677)) (node (lf 140202833862815) (lf 1135039062526099552) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711704186634747998) (lf 1071933684510752780) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 15235080355) (lf 1008898684836642856) (lf 15235080355) (lf 15235080355)) (node (lf 11953940565910847266882) (lf 1080980469271134236) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1108016365720846502) (lf 990873288056397844) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3358983) (lf 1071934784022380558) (lf 3358983) (lf 3358983)))) (node (node (node (lf 13355835527) (lf 3244369) (lf 122056126218266) (lf 13355835527)) (node (lf 131403384938639) (lf 1026927929907249210) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 9372080988917983051816) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753663541484) (lf 122057803939908) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 117108525670547) (lf 3309953) (lf 8707863092075386617892) (lf 117108525670547)) (node (lf 1564857) (lf 1008923977362178134) (lf 1564857) (lf 1564857)) (node (lf 104576584825608357357961242) (lf 9371846814931498893376) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615723) (lf 6493947545257412608012) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506572230797) (lf 1144000076588236828) (lf 1153030364848504900) (lf 121506572230797)) (node (lf 1135012671697354908) (lf 8265006119719660945432) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 6510338129) (lf 1112470481216372748) (lf 6510338129) (lf 6510338129)) (node (lf 9408965512754617893054) (lf 8117234003248553295886) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 99517413531813) (lf 864785695783780396) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 9150620974244193681436) (lf 1646665) (lf 1646665)) (node (lf 1621361843396739112) (lf 135800021352474) (lf 1621361843396739112) (lf 1621361843396739112)) (node (lf 3227925) (lf 90169885884436) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548883) (lf 3375405) (lf 792714903646765076) (lf 548883)) (node (lf 11745419427) (lf 878307492130979886) (lf 11745419427) (lf 11745419427)) (node (lf 1794243) (lf 9371846796239801221150) (lf 1794243) (lf 1794243)) (node (lf 1639370194860933164) (lf 98417297195044) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1269899) (lf 3211615) (lf 9445624763136495632410) (lf 1269899)) (node (lf 12953460911) (lf 1035935129564659776) (lf 12953460911) (lf 12953460911)) (node (lf 12618104419007622332438) (lf 9298113870836938735660) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859795) (lf 135804450734160) (lf 1859795) (lf 1859795))) (node (node (lf 10671546515) (lf 1008889888743620632) (lf 13288210502) (lf 10671546515)) (node (lf 4362543129) (lf 131956429316192) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441861148) (lf 9298167929425630068808) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329366109) (lf 9395798028) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 105014032031887) (lf 1026907585788018718) (lf 8781641079862801956934) (lf 105014032031887)) (node (lf 12819325087) (lf 9150341751067296202780) (lf 12819325087) (lf 12819325087)) (node (lf 8634112179769926238370) (lf 806225706689396750) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358969537) (lf 96766553096206) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1597603) (lf 3506487) (lf 9445624759837960749076) (lf 1597603)) (node (lf 12416589993) (lf 878304193998700596) (lf 12416589993) (lf 12416589993)) (node (lf 7449731143) (lf 8264925063722461151272) (lf 7449731143) (lf 7449731143)) (node (lf 8855504637150434525356) (lf 655411) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7600842271574514024582) (lf 3309935) (lf 130852890460196) (lf 7600842271574514024582)) (node (lf 417827) (lf 1035937878545055816) (lf 417827) (lf 417827)) (node (lf 15101255833) (lf 9298276000423524368428) (lf 15101255833) (lf 15101255833)) (node (lf 16712114405) (lf 1153043562411065438) (lf 16712114405) (lf 16712114405))) (node (node (lf 32437673631771) (lf 756690508633669660) (lf 130856782774366) (lf 32437673631771)) (node (lf 1414197357364863026) (lf 1144039662764933220) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 53332690001951) (lf 8486511196778003169364) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224653533) (lf 1062926485121695756) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6510092319) (lf 810740301231980584) (lf 9445732885811436437596) (lf 6510092319)) (node (lf 17248559289) (lf 9150422815860589019164) (lf 17248559289) (lf 17248559289)) (node (lf 1099008066820260004) (lf 806234503185203220) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 9482770506747171569856) (lf 78070694838286) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1543626759) (lf 3260741) (lf 738675005847797786) (lf 1543626759)) (node (lf 15906218125) (lf 1116999922052169780) (lf 15906218125) (lf 15906218125)) (node (lf 5839167571) (lf 9150593959243499175976) (lf 5839167571) (lf 5839167571)) (node (lf 131407411994799) (lf 1112510066051481648) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1220629) (lf 3219847) (lf 8191246171619522560036) (lf 1220629)) (node (lf 16443154597) (lf 1026937276360065108) (lf 16443154597) (lf 16443154597)) (node (lf 1117015867253227672) (lf 7084387492795500675124) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2023655) (lf 81373255860236) (lf 2023655) (lf 2023655))) (node (node (lf 6241361947) (lf 1008892087766876188) (lf 1071953475720052784) (lf 6241361947)) (node (lf 12953493677) (lf 1135043458626453624) (lf 12953493677) (lf 12953493677)) (node (lf 140202699514015) (lf 9372081019704308629600) (lf 140202699514015) (lf 140202699514015)) (node (lf 141304358985967) (lf 8781641047976964751372) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 55528357437477) (lf 1035920282600914984) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 1080981568782778396) (lf 1630279) (lf 1630279)) (node (lf 8121016421) (lf 999897533499818004) (lf 8121016421) (lf 8121016421)) (node (lf 3195149) (lf 8707863079980758712334) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384583) (lf 3375445) (lf 792718201376342042) (lf 1384583)) (node (lf 1071953480082833550) (lf 1116994971498381370) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12544308438262509879364) (lf 9371783753541599313964) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140753663541424) (lf 135805658841156) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 117110136316053) (lf 711652313336627224) (lf 9445795905419894161444) (lf 117110136316053)) (node (lf 1564851) (lf 1035945575126450262) (lf 1564851) (lf 1564851)) (node (lf 14832853147) (lf 9371954901322555981888) (lf 14832853147) (lf 14832853147)) (node (lf 8523833403) (lf 8117261023746805940236) (lf 8523833403) (lf 8523833403))) (node (node (lf 14832345237) (lf 774706006654812190) (lf 130849266335812) (lf 14832345237)) (node (lf 1564735) (lf 1080989265095852056) (lf 1564735) (lf 1564735)) (node (lf 8657838173) (lf 9395658764) (lf 8657838173) (lf 8657838173)) (node (lf 70927023841345) (lf 9445399576558056931342) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 125906229502117) (lf 963877534184423468) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416069) (lf 9298275991627431346204) (lf 5436416069) (lf 5436416069)) (node (lf 7315742819) (lf 84667764465690) (lf 7315742819) (lf 7315742819)) (node (lf 3490073) (lf 738671708118220820) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204357) (lf 3440943) (lf 8781442893991406600212) (lf 1204357)) (node (lf 15503515783) (lf 1008913530592428078) (lf 15503515783) (lf 15503515783)) (node (lf 1925259) (lf 9298167906335885885470) (lf 1925259) (lf 1925259)) (node (lf 139104396091627) (lf 1112510065246175268) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1206988891270258698) (lf 3514795) (lf 1071941381092147226) (lf 1206988891270258698)) (node (lf 132503030833321) (lf 1116999922857476160) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134423) (lf 9371909854331165917228) (lf 14430134423) (lf 14430134423)) (node (lf 2007157) (lf 130853897093200) (lf 2007157) (lf 2007157))) (node (node (lf 7895918115861830975622) (lf 1035911486507892760) (lf 130855172161606) (lf 7895918115861830975622)) (node (lf 8120639513) (lf 1135030264486920288) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218709) (lf 9150611991234194735176) (lf 139103322218709) (lf 139103322218709)) (node (lf 14020102025499227553884) (lf 122055186694156) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 122608365592719) (lf 131951999672350) (lf 9445804931310846591046) (lf 122608365592719)) (node (lf 17114325151) (lf 7822194192156302082076) (lf 17114325151) (lf 17114325151)) (node (lf 7315693637) (lf 9529876494) (lf 7315693637) (lf 7315693637)) (node (lf 141304224751857) (lf 120955809267726) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 2483134469) (lf 3440955) (lf 1071938082557263892) (lf 2483134469)) (node (lf 59926672416805) (lf 900827139937992756) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731087) (lf 8265006128515753967656) (lf 7449731087) (lf 7449731087)) (node (lf 1957999) (lf 14764703795) (lf 1957999) (lf 1957999))) (node (node (lf 1450125) (lf 3424627) (lf 8117360116132747804708) (lf 1450125)) (node (lf 1466531) (lf 1117002668079775816) (lf 1466531) (lf 1466531)) (node (lf 15101239497) (lf 9150422825756193669166) (lf 15101239497) (lf 15101239497)) (node (lf 16980549845) (lf 78074720927756) (lf 16980549845) (lf 16980549845))) (node (node (lf 85232590957988797898440714) (lf 783712106397941788) (lf 990888681219326000) (lf 85232590957988797898440714)) (node (lf 16845856923) (lf 1135033559263707238) (lf 16845856923) (lf 16845856923)) (node (lf 105785658228184424664186958) (lf 1117024663211278420) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980549869) (lf 8117459182130410602508) (lf 16980549869) (lf 16980549869))) (node (node (lf 6510092313) (lf 864783496760524840) (lf 6510092313) (lf 6510092313)) (node (lf 1597507) (lf 8265042150715703230492) (lf 1597507) (lf 1597507)) (node (lf 6913024071) (lf 792714901700608020) (lf 6913024071) (lf 6913024071)) (node (lf 3162371) (lf 1071934784022282254) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3227975) (lf 8191093043734633545754) (lf 4765048839)) (node (lf 61026184060943) (lf 1144021519816441908) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 1080989266169593896) (lf 14295916691) (lf 14295916691)) (node (lf 8855513644349823500462) (lf 1112519961656279088) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801187861) (lf 3441021) (lf 999889283538616356) (lf 46732801187861)) (node (lf 516153) (lf 131955624009812) (lf 516153) (lf 516153)) (node (lf 1794139) (lf 1080980471284400186) (lf 1794139) (lf 1794139)) (node (lf 8658034745) (lf 666609716033650700) (lf 8658034745) (lf 8658034745))) (node (node (lf 1946329101) (lf 1035913685531148316) (lf 8707863098672456384560) (lf 1946329101)) (node (lf 16980123821) (lf 1144052856904466556) (lf 16980123821) (lf 16980123821)) (node (lf 9371954918371161129118) (lf 1117024664419237990) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358887615) (lf 9445732841830971326476) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88255274414894044227608610) (lf 1116985075893731368) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217785703672605851654) (lf 9150593952646429409308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121016361) (lf 1112519959777230868) (lf 8121016361) (lf 8121016361)) (node (lf 3326221) (lf 84672327663636) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1384581) (lf 3359063) (lf 8191147086930162090010) (lf 1384581)) (node (lf 1450033) (lf 1144021520219095098) (lf 1450033) (lf 1450033)) (node (lf 14832804051) (lf 9298023798844391161900) (lf 14832804051) (lf 14832804051)) (node (lf 111830139851395718072385586) (lf 108863664291910) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230220957885309074) (lf 774702708119928856) (lf 120958090969136) (lf 7822230220957885309074)) (node (lf 1564823) (lf 1117010368419266646) (lf 1564823) (lf 1564823)) (node (lf 14698569883) (lf 1135039060378615872) (lf 14698569883) (lf 14698569883)) (node (lf 16980599003) (lf 9445426597056309575692) (lf 16980599003) (lf 16980599003))) (node (node (lf 2080595991) (lf 878300893987373086) (lf 1071977664975962180) (lf 2080595991)) (node (lf 8523358271) (lf 1080950782456741916) (lf 8523358271) (lf 8523358271)) (node (lf 17248821471) (lf 98415686483980) (lf 17248821471) (lf 17248821471)) (node (lf 70926889590881) (lf 693632413309550606) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8412490009117514285188) (lf 1026927928967725100) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 647179) (lf 6641602572536254922782) (lf 647179) (lf 647179)) (node (lf 13355992209000642732130) (lf 990890334647713818) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3277083) (lf 8781388850795878055956) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 286725) (lf 3277089) (lf 120956211920916) (lf 286725)) (node (lf 3154452519) (lf 1116987274916986924) (lf 3154452519) (lf 3154452519)) (node (lf 1794253) (lf 1080958479172468766) (lf 1794253) (lf 1794253)) (node (lf 16846282987) (lf 12013830180) (lf 16846282987) (lf 16846282987))) (node (node (lf 13490266265) (lf 3490139) (lf 990876586591420442) (lf 13490266265)) (node (lf 1369121227842879528) (lf 963875882702389312) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16443416725) (lf 1080973873275011116) (lf 16443416725) (lf 16443416725)) (node (lf 2007219) (lf 1112511167039520838) (lf 2007219) (lf 2007219))) (node (node (lf 2080579607) (lf 864774700667502616) (lf 13288128580) (lf 2080579607)) (node (lf 9076653869361316282518) (lf 1026943869671735392) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718605909) (lf 8265096218100487585864) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846119099) (lf 738667310071709708) (lf 16846119099) (lf 16846119099))) (node (node (lf 6375596047) (lf 900827138461597726) (lf 1153052355081388100) (lf 6375596047)) (node (lf 8523341871) (lf 6862945485923151052828) (lf 8523341871) (lf 8523341871)) (node (lf 106993846205060452603936802) (lf 1112510063635562508) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 14167680482238152835136) (lf 738668408778031118) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1335431) (lf 3391797) (lf 1062930883168206868) (lf 1335431)) (node (lf 3825541157) (lf 131953073414190) (lf 3825541157) (lf 3825541157)) (node (lf 129757137707148) (lf 1144046257351671838) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104396091565) (lf 11811577904) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1171471) (lf 3539307) (lf 96768029491236) (lf 1171471)) (node (lf 132504104607913) (lf 954873085252239432) (lf 132504104607913) (lf 132504104607913)) (node (lf 9076798001593970114710) (lf 8486529189186280128556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566565) (lf 999920075568562268) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893333) (lf 1116999920173121560) (lf 15972810832) (lf 10268893333)) (node (lf 12953526441) (lf 131956697292900) (lf 12953526441) (lf 12953526441)) (node (lf 8265136760400524181660) (lf 1117024662405972040) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17249050875) (lf 7305703363693911605260) (lf 17249050875) (lf 17249050875))) (node (node (lf 999903581552427150) (lf 1135014319085289502) (lf 1062971565098647632) (lf 999903581552427150)) (node (lf 8657575993) (lf 9297933718055750565916) (lf 8657575993) (lf 8657575993)) (node (lf 64328208785445) (lf 1112497969141694478) (lf 64328208785445) (lf 64328208785445)) (node (lf 141304224555201) (lf 7305703364793423233038) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1155205) (lf 3408193) (lf 9445723839029763080212) (lf 1155205)) (node (lf 11879686309) (lf 1026919680415924276) (lf 11879686309) (lf 11879686309)) (node (lf 14966972559) (lf 1080973873006575656) (lf 14966972559) (lf 14966972559)) (node (lf 13503584176538449985582) (lf 15839158380) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10134659219) (lf 3408249) (lf 990882084149559332) (lf 10134659219)) (node (lf 11363716797751741530148) (lf 1144024265844047944) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16711852185) (lf 1080980470479093806) (lf 16711852185) (lf 16711852185)) (node (lf 9298276040562678857908) (lf 8117206980551277395980) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8043492070650799079562) (lf 864776899690758172) (lf 8117459201921619902512) (lf 8043492070650799079562)) (node (lf 16980123835) (lf 136355549569144) (lf 16980123835) (lf 16980123835)) (node (lf 140202833862871) (lf 9150621006130030886998) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023726687) (lf 990868890010124300) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1335331) (lf 954870334661230632) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 9298059818845317169180) (lf 1728707) (lf 1728707)) (node (lf 131407143526599) (lf 81369229582356) (lf 131407143526599) (lf 131407143526599)) (node (lf 3449251) (lf 9445624756539425865742) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1630343) (lf 3342667) (lf 108861986488346) (lf 1630343)) (node (lf 131403519221927) (lf 1008908580441292858) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 1135039058768003112) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 16576544836) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 83418980840616371656237060) (lf 3441023) (lf 8707854084876131860516) (lf 83418980840616371656237060)) (node (lf 516119) (lf 1144030862913814612) (lf 516119) (lf 516119)) (node (lf 6376087579) (lf 8265042170506912530496) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315284664) (lf 9445399575458545303564) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361557) (lf 1116999920441557020) (lf 999907975236206660) (lf 10537361557)) (node (lf 16979959965) (lf 1080950782188306456) (lf 16979959965) (lf 16979959965)) (node (lf 70925010329693) (lf 135800021213210) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881521099734106302) (lf 666610814739972110) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 99517145063587) (lf 1144021519011135528) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486430125394151096454) (lf 9298185919634883772444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8120770601) (lf 12013748250) (lf 8120770601) (lf 8120770601)) (node (lf 3293455) (lf 8191048004439824875540) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286727) (lf 3309861) (lf 140747421515796) (lf 286727)) (node (lf 11745435815) (lf 1144008872681259052) (lf 11745435815) (lf 11745435815)) (node (lf 1794255) (lf 8264979101420431556638) (lf 1794255) (lf 1794255)) (node (lf 68726792478765) (lf 891811143516471332) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 221195) (lf 3277149) (lf 891797393983979546) (lf 221195)) (node (lf 106114751783081) (lf 1026926277485690944) (lf 106114751783081) (lf 106114751783081)) (node (lf 52232641470535) (lf 8265096202707324796972) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056419) (lf 1153030368271532102) (lf 2056419) (lf 2056419))) (node (node (lf 10671562903) (lf 954870333587488792) (lf 15838576708) (lf 10671562903)) (node (lf 3825639449) (lf 131956428505099) (lf 3825639449) (lf 3825639449)) (node (lf 68725718556701) (lf 9371909869724328706120) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889607261) (lf 8781388846397831544844) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 86441664369572064459407374) (lf 963877533244899358) (lf 1071965570347958342) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 8412471988117571960860) (lf 12953575583) (lf 12953575583)) (node (lf 15772475619) (lf 1153019920293822476) (lf 15772475619) (lf 15772475619)) (node (lf 141304359002305) (lf 8191093037137563779086) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1597579) (lf 3359031) (lf 8117459186528457113620) (lf 1597579)) (node (lf 11879653543) (lf 1135002772938129454) (lf 11879653543) (lf 11879653543)) (node (lf 7449747535) (lf 1080958479843557416) (lf 7449747535) (lf 7449747535)) (node (lf 130307497500845) (lf 13288128563) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9961593105864873598986) (lf 3260781) (lf 120957285662756) (lf 9961593105864873598986)) (node (lf 1466419) (lf 1026930675532202056) (lf 1466419) (lf 1466419)) (node (lf 14430150809) (lf 1117024660526923820) (lf 14430150809) (lf 14430150809)) (node (lf 7852564533) (lf 1153042462899437660) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 1144021517937393688) (lf 130856648556636) (lf 12416393365)) (node (lf 16711622809) (lf 1135032459752079460) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976408625308) (lf 9372062992111659581512) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224719085) (lf 76971183210508) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509813789) (lf 878296496611885096) (lf 1153052355081388112) (lf 6509813789)) (node (lf 17248559295) (lf 1080959578549895196) (lf 17248559295) (lf 17248559295)) (node (lf 1099008066820260004) (lf 1071955127135223822) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141303419248833) (lf 8707655914397899292686) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 8781713109969049321492) (lf 11074117765)) (node (lf 11611185293) (lf 131953476067380) (lf 11611185293) (lf 11611185293)) (node (lf 184723389923400) (lf 1080980470076440616) (lf 184723389923400) (lf 184723389923400)) (node (lf 132507192058031) (lf 135801497747504) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 3506553) (lf 1153011673150816292) (lf 14161207443)) (node (lf 12416622741) (lf 1008922874092453972) (lf 12416622741) (lf 12416622741)) (node (lf 16711753881) (lf 9371954891426951331886) (lf 16711753881) (lf 16711753881)) (node (lf 974935) (lf 9445372553860781031436) (lf 974935) (lf 974935))) (node (node (lf 1286173) (lf 954848892238331932) (lf 990888681219424304) (lf 1286173)) (node (lf 12550774941) (lf 139654083887171) (lf 12550774941) (lf 12550774941)) (node (lf 140202699612375) (lf 1144046261780856928) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457138711704186634747966) (lf 1152998479011381260) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1017911383462019235) (lf 1008913530189774888) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11953868501719538221060) (lf 9150539909450900865052) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108012517094375590) (lf 990873289868673044) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3383707) (lf 8191345238716696985614) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355901063) (lf 3260753) (lf 129752707727386) (lf 13355901063)) (node (lf 131404458745999) (lf 1035930178205564986) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327672045637) (lf 7822257251347178405932) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153054011731837104) (lf 135804584968260) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 99516339658901) (lf 136352529055755) (lf 8781650068370359042084) (lf 99516339658901)) (node (lf 1515687) (lf 1026938372113596502) (lf 1515687) (lf 1515687)) (node (lf 14967087323) (lf 1080987068756918336) (lf 14967087323) (lf 14967087323)) (node (lf 8389615707) (lf 693631312992616460) (lf 8389615707) (lf 8389615707))) (node (node (lf 14832345243) (lf 1144021518205829148) (lf 120952453726276) (lf 14832345243)) (node (lf 1135012671697289372) (lf 1080973871932833816) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 8657838175) (lf 806229005090111500) (lf 8657838175) (lf 8657838175)) (node (lf 2105473) (lf 8191020979543525720078) (lf 2105473) (lf 2105473))) (node (node (lf 125905692598437) (lf 878307491996762156) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120453701) (lf 1117024659453181980) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621361843262521384) (lf 891797393312735258) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3277077) (lf 6493992585651732906004) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522861) (lf 8117360107336654782484) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 900827139535339566) (lf 15503515811) (lf 15503515811)) (node (lf 1925315) (lf 1080980469405351966) (lf 1925315) (lf 1925315)) (node (lf 1639378441399517228) (lf 135800692539428) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1155085) (lf 3277151) (lf 990876586591518746) (lf 1155085)) (node (lf 132504104607919) (lf 131954281373760) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104422856248573974) (lf 9371900847131911159852) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1859763) (lf 122052099571763) (lf 1859763) (lf 1859763))) (node (node (lf 14429642899) (lf 1008913529116033048) (lf 120959567364166) (lf 14429642899)) (node (lf 8120705081) (lf 1117015862219309152) (lf 8120705081) (lf 8120705081)) (node (lf 12839492372788973043740) (lf 9371954905720602493000) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792889672658419804) (lf 108861046964236) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 122606218076303) (lf 1026927928028200990) (lf 9445723866517553774662) (lf 122606218076303)) (node (lf 17114325179) (lf 9297915703657241051164) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 666610818162524174) (lf 1876069) (lf 1876069)) (node (lf 141304358904033) (lf 9530015758) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 990873288056635412) (lf 7158066364012550996100)) (node (lf 828759099802173604) (lf 864790093830291508) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5302181903) (lf 1080959579355201576) (lf 5302181903) (lf 5302181903)) (node (lf 9298240007368015970476) (lf 1466448) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1171597) (lf 3482023) (lf 140748495257636) (lf 1171597)) (node (lf 417811) (lf 131954817695755) (lf 417811) (lf 417811)) (node (lf 16711868617) (lf 9372062976718496792620) (lf 16711868617) (lf 16711868617)) (node (lf 16712114389) (lf 5460875833932270125068) (lf 16712114389) (lf 16712114389))) (node (node (lf 85231410240267290920763402) (lf 878294296783290396) (lf 140753327095916) (lf 85231410240267290920763402)) (node (lf 11585104751532957909018) (lf 131956831969382) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701855) (lf 1080987070099095636) (lf 69825498701855) (lf 69825498701855)) (node (lf 17249050861) (lf 1071933684510654476) (lf 17249050861) (lf 17249050861))) (node (node (lf 4362313753) (lf 878300894658461736) (lf 8781713150650979549278) (lf 4362313753)) (node (lf 17248559281) (lf 8265006121918684200988) (lf 17248559281) (lf 17248559281)) (node (lf 134156258156708) (lf 1112479277846396948) (lf 134156258156708) (lf 134156258156708)) (node (lf 9482770506746634698944) (lf 990869989521653774) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 2617368583) (lf 3293509) (lf 7305649328194964455450) (lf 2617368583)) (node (lf 1062946280693858444) (lf 1135006071473012788) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107619411) (lf 9298167911833444024360) (lf 6107619411) (lf 6107619411)) (node (lf 140203773452463) (lf 999895880608145456) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004497941) (lf 3375485) (lf 8707755005684329529380) (lf 29139004497941)) (node (lf 16443154581) (lf 1035944471856726100) (lf 16443154581) (lf 16443154581)) (node (lf 1117010369560772760) (lf 8412616116499787612212) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2023639) (lf 6493920523659648335884) (lf 2023639) (lf 2023639))) (node (node (lf 15944730714125) (lf 1008913529384468508) (lf 8191345257408394657840) (lf 15944730714125)) (node (lf 12953493661) (lf 1144050654123114616) (lf 12953493661) (lf 12953493661)) (node (lf 9371954918371161194702) (lf 1080990369707769956) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358985951) (lf 9445723834631716569100) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 55528894308389) (lf 1035935127954047016) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687899719) (lf 9371909845535072895004) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913040457) (lf 1112511163684077588) (lf 6913040457) (lf 6913040457)) (node (lf 3244301) (lf 8781650056275731136526) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646727) (lf 3391829) (lf 7305703371390492999706) (lf 1646727)) (node (lf 1071961176731410574) (lf 1116999922454822970) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12544308438262509879316) (lf 8265006130714777223212) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140753663525040) (lf 140749501890628) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 117110136348821) (lf 878288798956634136) (lf 11811717168) (lf 117110136348821)) (node (lf 1466535) (lf 131955757768790) (lf 1466535) (lf 1466535)) (node (lf 14967070931) (lf 1080989267780206656) (lf 14967070931) (lf 14967070931)) (node (lf 8255266875) (lf 8191048000041778364428) (lf 8255266875) (lf 8255266875))) (node (node (lf 14832345229) (lf 878296495940796446) (lf 140746078945348) (lf 14832345229)) (node (lf 4362592315) (lf 7895918118056491204636) (lf 4362592315) (lf 4362592315)) (node (lf 8657838161) (lf 12013633548) (lf 8657838161) (lf 8657838161)) (node (lf 70927023808609) (lf 6051225688587089690638) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 125906229436549) (lf 1008900883859898412) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646791) (lf 9372062967922403770396) (lf 1646791) (lf 1646791)) (node (lf 8255283307) (lf 98416626106394) (lf 8255283307) (lf 8255283307)) (node (lf 3522841) (lf 8117306064141126238228) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 891794094777991188) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1026916381881040942) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634058124478226382986) (lf 9371954882630858309662) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 139104396091621) (lf 999897534573559844) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887652997285959254020) (lf 3162467) (lf 1153006175592775706) (lf 9887652997285959254020)) (node (lf 12953460909) (lf 1135012668542779456) (lf 12953460909) (lf 12953460909)) (node (lf 14967038151) (lf 1080987067414741036) (lf 14967038151) (lf 14967038151)) (node (lf 8389599349) (lf 135805658841168) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 1035935126880305176) (lf 140750776959046) (lf 1253401)) (node (lf 12953526453) (lf 1144037459983581280) (lf 12953526453) (lf 12953526453)) (node (lf 123709890928797) (lf 9371972920119112007752) (lf 123709890928797) (lf 123709890928797)) (node (lf 14020088513050675347548) (lf 129751768203276) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 855771350710796430) (lf 131954482855966) (lf 999920069864292432) (lf 855771350710796430)) (node (lf 1581121) (lf 8264916049926136627228) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 12013649934) (lf 7315693605) (lf 7315693605)) (node (lf 141304224751841) (lf 122055320911886) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4630618117) (lf 3473723) (lf 1153002877057892372) (lf 4630618117)) (node (lf 59926672416781) (lf 954862086377865268) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972615) (lf 9150449844055423057960) (lf 14966972615) (lf 14966972615)) (node (lf 69826438324271) (lf 14765416540) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11812323468) (lf 3506547) (lf 8707655926492527198244) (lf 11812323468)) (node (lf 1466515) (lf 1117002671837872200) (lf 1466515) (lf 1466515)) (node (lf 16711950549) (lf 8265006131814288850990) (lf 16711950549) (lf 16711950549)) (node (lf 16980549813) (lf 6493893502061884063756) (lf 16980549813) (lf 16980549813))) (node (node (lf 87421711769747) (lf 810733704162213916) (lf 999895880608284720) (lf 87421711769747)) (node (lf 1126004372998078618) (lf 1135033563021803622) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105784551419033653416149022) (lf 1135039061720793172) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980549853) (lf 8191246158425383026700) (lf 16980549853) (lf 16980549853))) (node (node (lf 1297089471254331416) (lf 878307491728326696) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 565315) (lf 8412616103305648078876) (lf 565315) (lf 565315)) (node (lf 6913024039) (lf 98416223354900) (lf 6913024039) (lf 6913024039)) (node (lf 3227907) (lf 1152999578522910734) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9666409167489918418951) (lf 3162443) (lf 8707601877799440515098) (lf 9666409167489918418951)) (node (lf 61027123585039) (lf 864793392365174842) (lf 61027123585039) (lf 61027123585039)) (node (lf 14698602707) (lf 9150611973642008690728) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762365821102) (lf 108856349327411) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 83417800140907063963435012) (lf 3539325) (lf 1062939679261327396) (lf 83417800140907063963435012)) (node (lf 466967) (lf 1117009265149542484) (lf 466967) (lf 466967)) (node (lf 6376104027) (lf 1080987068354265146) (lf 6376104027) (lf 6376104027)) (node (lf 13872528070710259515448) (lf 8117234002149041668108) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6241361941) (lf 1035935127148740636) (lf 8781650074967428808752) (lf 6241361941)) (node (lf 16980123805) (lf 7084252369413516525592) (lf 16980123805) (lf 16980123805)) (node (lf 9371954918370892693662) (lf 1135039062928752742) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 140204578824415) (lf 5682263785514463297550) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 88255274378863047984037892) (lf 1116999921246863400) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023060679) (lf 9371954881531346681884) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912811049) (lf 1153057304226037780) (lf 6912811049) (lf 6912811049)) (node (lf 3162383) (lf 6493947549655459119124) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11342651525) (lf 3408215) (lf 8707655920994969059354) (lf 11342651525)) (node (lf 26941189365801) (lf 900825487919087680) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916693) (lf 9371810775139363586092) (lf 14295916693) (lf 14295916693)) (node (lf 2023669) (lf 135802974240838) (lf 2023669) (lf 2023669))) (node (node (lf 7822230218758660702340) (lf 783709907374686232) (lf 122057602613296) (lf 7822230218758660702340)) (node (lf 2023615) (lf 1135024763170685014) (lf 2023615) (lf 2023615)) (node (lf 16846119067) (lf 1144046259633373248) (lf 16846119067) (lf 16846119067)) (node (lf 16980598971) (lf 90169349013516) (lf 16980598971) (lf 16980598971))) (node (node (lf 2080595983) (lf 837756401438113822) (lf 1153042459476590660) (lf 2080595983)) (node (lf 4228341807) (lf 9150296715071022415900) (lf 4228341807) (lf 4228341807)) (node (lf 17248821469) (lf 135799081828364) (lf 17248821469) (lf 17248821469)) (node (lf 70926889590849) (lf 8707556835206096961550) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8412526037914533249156) (lf 1035922481624170540) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876635) (lf 7822194193255813709854) (lf 876635) (lf 876635)) (node (lf 16040960235) (lf 999883785980239898) (lf 16040960235) (lf 16040960235)) (node (lf 3326235) (lf 96766955749396) (lf 3326235) (lf 3326235)))))))
set_option maxRecDepth 524288 in
private def p40203 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c43e2883b247d49164928b1706ae06e44b2523f86fe0d6490e8b52a4770e4424684c524122af43b5864d0bbe2ce24c4c48d15364834917864d167226244928a37898a177c55e4989837a2c5a488c9dd082600bc01186d1122212344c492292476130c35b84bf07ca28ec3738a4305de0cac2ef8a3714961dec2e88a4f0c9a296a91dd2291312244424686d113ba106c209809501264914521924d0d6a1b9c17682f1065628dc91d877b247e296a926d22914861234017802b08361194368841d005a291c92686e705d60bb41958a3724761dec5278a5b0df21a6c3b3864d0b29493636886810d6648ec52b8773149e296c1c887670c9a17645255245a4521234209802f004613241f28a3b0bbe292c91585e5148d48ae36886b524b20bbc37352298da21ae419286e69313008c00d924d13112b3e33385ca931300b4160801b0da2262437386b503fe1adc359869d0d0227744889229159e48ac5718ad30ee62b6c57383910ece19342ec8ad6a457277448886d113121b9c34e86b50d661adc01682c1003607fc56792290816106c2928681061a1234015922b165e1dcc5938b3307221da490480ff1232496c4f482a1077548ae205841b0a4a123436885e52456133c5608773158e0e44922522b83ae0c34160802b003603fc92d922b07221d9c49085d924c3193448e525b85621b3c08480db05963fdc41285670f9e496a567c40b0836149400d830d05820ac4367802b159e2c1c58d845503ae179455584cf01fe245406d82cb1fee3fc4412870f0b3222e2914c30d056249845678b0703ae0b1c41387c50fe6179455584cf2452042406d8122a4c349843c08b2f037a48a426785e51581498e46d87f2a4c3102c20d852500360b040158a8315162a3c54f81d70a12431c1e58a7f099e03fc91480db1fed22e63e788b90cf9496e43e91cea4a348643f849899222123420d925109861324197832b05e20bb44ee830d0da2104c04a809324b6262491489150ef624b491fc6f9247e1da24c4c30d1312042415886b101b6497e09187f30f8a497641382c8a4b71b3c5418a8b120e115435880db0212048c3f887f30f9e1f1443e8877239e159c23b52598b12173a92bc64d0ba1495646d8826a4a70bc417680950126067a925c7050ed1262617882ed012a024c0d8819f13112a1e3e7882f05d12446368802300362a1c373832f24961b4454386e7065e0cac92984b71221494e3688a870dce494619780230036022291dca570f0228da543c01b00462a1c25b84bb011148ae496877312512c0e01680230ece1da4329864d094248ea543c6b50d661a0436889dd15de2bfc9288aeb0f021dcc5438af716060e442ec87670c9a2bca488ca87122206f457551e78b6616b431181f893bb27743689251139a479c4de922b0d661b9c19781bd11f1479e92889cd13b21b4404a802d00460cac37386810d0e1a7435a86b30d6e1ae44e889e1138a26d43b982b113ca0e443b48767067e14c4329864d1372275410f86f10d9a160c18381050942272422a91e7239d4946011801b2499493e10d864f0ba14936266924b89920222924c6b30dcd491e1c886f9248b48243b452438df21a6a904c41b08260254049802f005a008c00d85592412067a920c6c305b148fe0cf8558a47b0474183523b843e0c1a91cc02b003603fc07d836106ae0ab291bc1611da148d60a981551dbd48ce1eb90328feb1f243fa52318aa606a2917cb170836104c54d920d0f021b4c91751c985764722917cb530df21d943b3839d0ab148b615d86d30e0a1a6a4f4c9e903aa074c52349e993f6075c4f442d985720b62915c9e1137a1e044e65229922a24a43c08906a44f4504389913ca44b008c00d9223825a0222910d0a722020904789521f86fe48763788334a3931c148e4521b8126024405f521991c621f213bc6f90ecd09d613a82fb04ed485e0e4821ea42b21543f7c8b30fdd310627a814698730c5c1888c388b6f1b5410b85910b9916c62d886830b6d30fe6208c3d0eee30fa67dccfb1ac21dd46b152138d8216b21dcc79b07221da21d8c3b907620c1a908c49f07c9228e42b85eb0f871f0c45148ad915a214e4618852892f1b3c24b520f84ca0ba440e88cb10650f9e1e283e6a41b2d5c58b877b1535207e45b881ea417084c2e85209821e04342ac841b006d481e2ed85e713a9481610d85890b992ace4e085dd156527fe4ff85dd1359480e01e823b01360a1c3ea88d510411f0604d87d70f82214c1e852018b3a18528ffc7d923fb22cc44751fb877e169402283d0a3f3085c10a865ca3ef17fc20f51f590ae203e44c880ea3e713dc34d51f184ba02b28f7c4fb083d475e01e91d70137022c04d40ad811a02b28f6c045044a168c0ef51eb86520eea8f4c49323cf19f443f91e591b622ea42dc8d310b5478e174882511c620ba8f0c059015947361ce86f92399477e3e987df91a61f7a8eec8d30ff1476e3fd88d50fc1476645888990fb5475e0ef87d7101b230c40651d58b3e18528e9c5090d521c6a8e8c377066b0acc19a51cf88aa124a8e6c6d30a9a1e343b451cb8daa084c18351c9872e0cfa8e3c449016907ce0f481f3006d471610d85d2a38735742ec8c64a383175c69351bf842617328dec4a70226136a6a3c6cd0d9e351a65ec37706f232f28ddc30b07552dae185831516d5) (ReplayFast.packedGroup 6 0x23363bb8779151522de32982749027204c45b88cc9273281c291872d0e8224e447c89cd037224d249cca2b127224544fb895506ba06dc54549398f0629d41ae8939037223f256fc35906c62b3e4f6878313ed28ae20e802f005a08e451582b906b22b3c545877916222c7c369869b15be0b6417687670c9a16c42ca4adf805a006c0fe85890bba2c2a567c78314eb241c0dc8946945708e4016801b03f228ac529c5e30b622c1a515c5e30b6225640dc8918940f106c205852b102227741ab81a493bb27343be89e09223290c3be8a5690334954463481190222c6c3bf8a8a90231df43c18a9e834b17742f181a50efa2c1c5888a2b161506965a48b2f14562cf2077c02d0036277448880ef14a60ac418688190a0606944088acf162e2b7c2918b530d561e0454d835b068a281c0fc8a7503a61bc416388290f8e237438f86090c2216c45954adf962e249420d840b0a4a0d7c9374acf924a294c1588095012615e4290851f03422d4c56f89a10d56036c083925e957b49c44134811903248d448880ef14a62d4c35589dd061a0ac420d840b1022281c0e982c7104a20ac3e787c910fa21e455e852509062b3a55ec503012a024c2bc84c1099612d40d08adf157a2bec4d086cf08aa042c24a83f108e920460d2834f06b6244491a8b5301de277454d836b0f022c5c5a284cb157a204431185b1246f091c33b5235922220640d280950126148458b835f153648340da89a12463043c8f3c39d033d2b3e2628acf1579069648889651032025404981a523ce2c5c0dc81af037624944d08a9b021e48be1c7819ea3cf008c00d84c116af12f404441a592ca106c2058095012602442938579034226840d692688343068417e81a496730a8c33b4acf8bbe17945a28b39165628ae2c491e6903324440778a53012a024440c8a2b02f2259451b80d7124a130458b8095012215d492d4a37812a024491a92309457206448880ef14a627742438a2b157a2d5c51b8acf0d5e48fc5954a3793ba2444077881916ae106c2098095012600ac00d896501f213042578127162e48dc25784c1245e48345a2864d146e2ce291bd2090aae0684912c1af13414826369924696af294c015801b16a61aac56780f9098212bc0978b170ee61e045ab8b4515361b4c1c8920907761da4150870506e12b3e06a830d0562025404980f1124a0b2441387c50fe6048c0828109020e2bec4d084a9033e0c641c7920c945720644ee891101de294c016802b003612f42628b1701f228ac1ad8a0703f2074c2ba90ae945712f42558ace9033277448880ef244a2d14529830d15be1ac491b80d5056200ac00d8101059220943e7881924da2d4c1af8a9b06ce281c142835314ea0ddc07f84b9099648bc31e920d24f22ce4104865304c628aa91bc095012205e44b280dd246e48c293cc02b003603fc08084cb09720d7c917864d241949b65298adf0d620ac404a80910056006c93c817901aa03fc26584b905922c5c57d882b0a1211543e4887908ed489648880ef012a02449368b5324f248940bc527995be294c015801b12ca040406e850f2461479e016801b23cd49de0df92758faa49ce46a8804a4db27744888abd10221aec91f52658d76187c2d68e458d1e1d0a567cb17153648349178781168a19345a98b390df21af43a1861f0bb22caa18cc39d1c8903be4888095012249944b280ef02f203bc488926512ca2b3c55e8319248a0d941ab84cb0af22d4c54d89250eea2d5c936809501260e740d240ef922249944b2817501dd49c63e287f3024549be0de8a9a81df2444932896501de24941b2835716a62a6c3ba878116ae2c5c2c0854d24db06c44d0484b8f96212a932c3190056006c0a7926524d704b407d5265829e24445678abd0632106c20580930122499429384cb124a06dc934cb451536499e15580bea4cb24445678abd06322b7c04a8091246e48c492dc15d02a23bd2918c095012248c291bc0950122142c58b84cb124a036491ad235246d48c691a8fe4959f24444ee9231124a0c8c5678b170bca2d1459586c3247e2d4c3c0877315362d5c926c2ab07220eea922c41b08160254048817906ca1492567c91113ba48c449283ed004600bc20984b507ca486c2ef85e5168a2ce459586d50b121b0c56785aca47f177c5a28b390c3e48ee2c485aca463006c1f680231313047c044431992222774209802f0046262426084bd0952249455e83e515f6042436785df16720c641a08a750daa2d14927923f14550c6648889dd131212a457d84bd157a104c011802f07ca130449285df16721b5436781090d8a2a6c9188b570eea0df45a28b53249e1474515820705060c643a1861f1023179459543198daa0c6434786ff0b9e29d417782b305d220bc3e787f11022048c11580d503a20b62918c91113ba12a425e8abd0826008c01783e50bbe2ce436a9231247619343b3868f0b9548ee4888b44a4631b5417d92571689262636282b91222277458b898915f61b5c2558459157a48c454d920d0f022d4c37c869b0bbe179459c8589165548c6488898915f612bc4928b1706b22d4c3b98b57072239140d989a09c8b02540498119246126264888b45162e106c209848d13121b4c2ab8b570a6639124c4c911162e27744c4923b16ae1dcc1ac8b52a47748ec922523f85660c64103837f05d2)) (q (ReplayFast.packedGroup 6 0x251c4838a3701b22d5c541482f812202540bc8779125a06dc4b647c7812a024c2bc852103421f1c3bc892d036226a23e3c095012606844a38907035626021dcc91101de1b4c41786f90f8e24742bc8521131a0ee44ce897f128e06ac48348f991f200ac00d835f06b2257248ec0ef122220bc3e3891d0a9a266449e49b1947e27b449f493d8f8e024c0488023003624844ec8a97072223fc4ff80bf011212f41af8359247224f45274999933a25fe0d88920923b1be436983b90ed21d941ba8397073a0e6c31e899d13b22484083831d0d92025448e86bb0e8618b41568a9714e2289c15982070506483c831818d21fd24762f18b2692070a8c12b47c78f8e263437c86d312fe15e429087650c9a240c48e8999036206ac4a3497f8f8e26344bf8903920623e24bfc97f13621d8c2c049b185f61b4c2f385dd0bc619b430f8aaf16460fdc92b497f8f8e263437c86d311fe1d9c3b4864d0ca614c42a389c1063a24e448189c90566297c0d8897e920726f40d889708f8f263437c86d30d92024c04883910772497c47f87670a8e18f432689c1063a24e448189b913622754159837f04160ba441987c7103a098c501c27d017d240e36983b90a8e497c1c888ff0a621d9c32689c112720c744e482af0562240c18f924493931b242ee8a2314de2bcc103837f05d220d43e48883239e179c56b84bd156523c647188c4905f1b4c48880ef145e0e4447888ff0a0615e44c683b90ed61a4c3748a0324be193492d8a1b0d3e20bc4e0c8f9123b177448e482f905e25c44ccc5dd133120be41789b90bba29ba417c107063a1b241598381105e26c44ea820b05d220c441a87c50f9222ec4419207138212f425889c51392115433e85bd092920be18e86c914861f3c41782e90412081c5114a438056008c43a85e70bba2acc25e84b115ae0474579845508ee0c1c06d831f1495280e0778a710566276418d86c91242267408383811406081c17488310f8a20ec19a4a2f81de28bc5a4877f152d28be4888a2f12522a7c0d8898d134928be077877f137a1b4c5a985e70bba1a3c53f8a930c9a0fdc2e54a1b93c2177459e48f1872223c4501c093012227fc9338a2693ff024c14a89f787760bbc13848f1922223c412c80230036022404a8093012212f405f82ab15b648e40bc896113db036451b49b58bce2ae24c6c095012615340d049038da600ac01187670ed22c0c92d854d247923fe04a88fd85761c1419f48f191e20e44490925f11fe23f447c827f0556240a486cf1b02aa3baa481c8fd11f20254049802d00360eec18f925303f2240c47a81d31f0a05fc82948f1922200ac011801b06aa0d6c07c898d120623c451b80dd16ae24324c6c01b00560d541ad80f9122203bc4c68a4f14a625824c6c01b00560d541ad80f906860e4492f82a1131a0eec929893d128725ec0d5893e927b0c7436482b10d4a294c49e89431262081c1bf810705d220bc3e78825059226b606d85e7129e12f44a5498d803600ac4aec0f9136924e6084810713192446077893912ba26b44e6891513ee0c6c4f68aeb13fe204491f925f1436081c58d869f10221b241aa835b068624444aa8a670562035c1bf91e3059127fe4fb89ed122a2734016802b00361be458886270e862b7c56786bb1486255407c81ff160e035c0eb923493db49a458f835d119926b64ae80ef0efa1ddc4f689ad13fe49841ae8a0e935b27841ae89ac93ff27b4077877d12ba24e4364831b13fe282c91f892924be28bc1038a0314ea2bfc3f887cf105e0ba41bf834314f12bfe04a8091024606e406a817912d129d615883551221280e084810715fe0c644d249ff93da25744ff835d140527fe4f683910da61be43b3895d01de19341ae89fe93db03bc3c1895d102227b41b38a7492bb03bc4ae88cd24da49c65518783163d49b6077895d102224e493689cd1622178c9328b06a4df2124464c8cb119149b607788110df21e0c54b924d937a2d4e36985dd0bc62a4c5478aab8c9a16242e682fb0ecd257649c80ef12ba49a4555877d249a48fc934925f145e0e4436989dd063624445a982b10d4a074c4b482c70bba0d144128b3d14f21f3c326837f10721d9c3748334955703bc4ae9269247e277436c926d0bc62aac58384d50d820692936d269249b0c7c9264aab8da6179c2ee85e315562c2c583864d0b120f7c2e54aeb8212041c5758319132149a69308b1f0ee22c6a930c77d0eee2d6a926d24d247d497e0498297116d496e01680230c9a194c10f524785560eea91fcb110efa2d225a9c14f13ba08e4016802b003607e407c891106e2491c91f838b0da61c143b3495d81de24e411c802d00360d7c1ac81f916a62574923c01b005603e4923925f0eee245492d8a42a4bf24b452d925b81ae074c91a524792aa1ddc4b6495d803600ac07c86d307221be43b39247247e17744b0864d12b9491e527864d248b1774525523f83a6177491a80d724c2248291ac09501223fdc7ed815b1da52d4e00d802b12720d7c1ac80f911f226d649a89b514a7035c51b49398836102c49c852702ea03bc49c840b083614942938a53159f0d7c1b38ace94a703bc36c893909aa102c20d85250a4e49141af8741119a294c3c1890715460c6457dc1b31301294e11c802d003607e452989cc94571fd4467493981de11f424284831271) (q (ReplayFast.packedGroup 6 0x1f3c4224829919620a241cc8e3107123d60da88f4923b06c40de8990905b083c13882ed046d209e1cc82708f93056c7f044b981de12e4154921a8f8f0aa405f47c58426173a25cc4b9104e2a5c3e284bf09822d144908779169a47340d8899c8f8b12e44138a97012a024c3e285790a42068448e89608f8b025404887c702f21f1c25c8827152e035456d893d06ca133426584b5149e2d1455c8af706161ac416486c90ef21154416882b169a1f143e491cd10fe21e44ce85af07e211e23e3c4b9104e2a5c015801b12c21f1c07d84cd168a1de45a691cd123b06b44ce4827904e2b6c1af8961012a024c015801b06b2040452780dd0f8e15e40d0891d1339209e1af89610056006c260851d104d24961c68924904f0d6407c87c68cdf3b640a98fe08b5f042c22a8494897303bc2d784b910fa209a25cc5af01de0c9c1af866f0d760c645a2896109721aec1ac835f083a104c049802b00361b4c37c83910ed209dc492865d0426162492c849f241216b407c87410f8d2496107828f04e119be2d780ef06ba006c1ac802d04020c9c33782a5046d233636892488cdf107420982fb0606083c109865d04ee12e49248b448b5f16bc1ac835d01de0a9c193802d003619bc30f8201046e0bec1dd466f81de16bc15386768b5f16bc07782a912d916be07788cd10fa16bc49c82fb073a25ec492861f055219ba4bdc6d30836104c3269257125a25c624f8558927324e4077887d0b5e1be4369876712db03bc43e85af0c9a2334492895d8c3e19da49cc2a901dd24964928783151e17545494925960e175458548cd81de21f404a8093162e23342d78a9b127226841ce819f021e06f44924943853a19da49cc0ef10fa2c5c46681b5153523fe23e869a91e31aec30f8742919b03bc43e8327054e0d7c4b28b1707760e3c912487d8da20cb4924482f87361972413cb11168a1e0c54b46e7810a136a2d7c82f241912e6588877716990ee6368832d0dcd0c6636886e6834b23c443e40ef81de16bc3c18777034a209c1dc88cd09720c644f285dd0bc62d0459985890d7623e630f85ac86330d7c18c44b993b22d344da84b924110c66194841b08161b4c90483910df212bc18c8767077623e429386670e852336466882e8b5f069441380ef005a006c4e688ff162224e42ee85e316162c1c2c486bb0c3e16bc1ae81f8927306941ac88ff81de209c4e681a5105e1be458886d30bba178c5858aab160d233654b86f9249920be4669270902300b400d82d906aa07f20d2c3b9105e03bc41381a5126224e4408923f24d20e4447f925f0da60ca420d8413012a024c01680230776067c150837105720c1c10f925b0ed61d9c2ac868f093e172a49cc1270f8d24c64aa877d12d11f1e3e38a36834b20bc0778827102249a41c883b9065248fc4ee8095012602440bc8357024e067c0d288f98da6106c20986810d0e1da45818558905f03bc413841b081614942418a06904f0ee407780950122132c413812d02f21484417835711f227843bf89bc905f486c41789b513b120be15582a306d620bc3bc877f16b624a61cb88fe905b0ac492e47cb8f9620b2164c2b10591209e1dc84cb01de209c4c08934904f209c1dc84cb01de04b4494492d8da61be43b2482f905e26f2494c095012628dc2bc81a1123a25c42f38984923b0254048891d1dc2054c7f3491d812a024c0c381811ebd23e647c877f105d244646d8876904f0ee44888827126924461dc84cb01de2604413c151012a024c3e38579034200bc26584b50826008c1f2809102ba3bdc75c8ef11de63bbc0c383ef13091f1e04a809112b90ee6077891107721f1c413892d123a1de43b88a9f13c224a449889690836102c571852d13d924c64f0809501260244016801b02f20d5c2bc851f06b6295c0d08ae3141607e406d89a503a63f6c0bf8f60923b209c4f28b5b0efe2a8c48e8ae71262036c06c8a5b06ae25b2498c9e5012a024c048802d003624c40bc83570af20d6c52d81a103f2283c4d481d31ec2061c7fc49318836102c2968a3712d924b607783b90f8e2444015801b125a27945ad877f154624e448e8930927f28ac09149398056006c48e80fe925b03bc3e389110056006c3bc8771153e2784496892901fd24b6015801b125a24c61ab80fa925b2784494c4bd11f3179c560482792521dc449647c78f8e209c4bf8920904f1f1c015801b06be209c1ac80f8904f24443e380ef063a209c1af809501260d6447c8123020a041c49c922f126124e604a80930046006c51b857901120684258893891f324443e380ef06be0ee404a80930122250c0d0857911f224fc4aec15d02a2057c77a493f935a24fa4a1c41b0826250c49f80db129e147425485610b01250e06b897a904f03bc3e389110fe61f14413895d0d460c741af835908ce00ac00d80fb012a024c4cc8579034226344a1497b835625ea4ccc4671362263615880db059125763e3895d15b625fe049809124cd25764ae80ef0f8e24441af84bd12fe26062f3894a92ff12f428e802b00360d6407c8a530bce28ea4aec7c71222271428e88f88f9f1f3c41c8334928f1b5492c491d897a251a3e3c3b9122203bc3e3893d097a24743bc89e5128f179c563491d923a26f249ec02b003603ec1b280fe923b12f4417c5e714fd1f1e3e380950122008c00d8179105e) (ReplayFast.packedGroup 6 0x48d63ee8098a45f168c1f883d10b82213c42d83dca44b1d6c2ab52118186056409c520d8fbe02aa905c7fd0fca02aa904c0c30271481e360848aa40b1c4c30c52038c16145a8f7c44523dd47960338036a3c31c4c30b51cf8b2e077a8e0c8890a2546f641d8846a377072401b4b4d89c604ea475c84111d52c2e0b1803b013d2c0e23380fa95b711c41e94a9ba3ba138c09c801510612a5e27180c3027929c62e083dc946f210419a49a98192051a4c8c44107c925fe221806d016923b606480fa91c709748e248db831a22f411ac00d015508be1178235060d228e1df88a28d131a2458148d9811625fa46ac08f146d22c604588b091a71b5c8de48cb80762642461c42b169923061df8ada90230c7c40847c1877e1f0245fc449161516be36785ae917b023c4d448bb887e48421e7c3bf079d0f4e1df83d2879b0efc1e643d1877e0f42249c6cf0925229e36791ce8dbf1b2436f44958d9e12523a8c6cb0ea11d36365874c8ea71b2c3a9474f8d961d3a09bc08f026d04f6047813c8277023c09d43d987820f621eec3c107b922962ea91c08273023c09c40af811a02ba162c2b105890b1e15882c685970ac416540a9811a02a2055c08d01550f6e1e083da91430ddc8dd40998116026204ec08b0139027e045809e913b2a6c430c42b152d21362228a70908321344204817909a205a3fbc84d0fed210e46588608fa3232c3e847bf91961efa3ffc8430ffd1fa642187e8906b235441a480b91aa202a276c89d09d9220e44e888290f3227443c489f91b622ea42fc8db10bd226646d88d89077236c41d405f91c6017a449c89911d9005e4618016910f230c450485d918621722c3c8d30b0d20c646988308f7b234c3de486591a6224a33ec8c10cf9218e45f867c90c322f433e45fd914e17f242fc8a50bf9161e44f858689db221c276440190c6100241ac861080120ce43284009063217c20042e9906a0ba23e8c83305d11f3641882e880bf1f3402f47bf8fa2017a00bc7bf002d1ef63de8016a38f025404981a0a38b10dc04691e08f8b1b543e242778da609da8dfc6d5249d310604a8c4098730c6c61c51b58daa48128c5c6d52415052604a8148828b02540a2414b812a052a0a6c09502990fae1e283ea87c70f141f1507b8126471a05ac09301691d96369876496d70c5c5b5433f85760cfa3b6c6d30ed91d9e3698766828f02540a34465878e1192052c09101491dae369876a81a70afc06945cf8daa173a829c6d52389174e36a85d28b971b542e54fe78daa46fa2e6c6d50b99174636a85d087d30f141f443e5878a0f922cac3c90b29073e15e81ce894f1b5c2534d478f3a21f2077c76f01dd22ce3648d46912f22cc44b49918116055c0618991013d3ae6220841e968b13cc5a24971887e25c245ac8991169191e3a386468f8300fc12085a50f8131ae0318065060d2d6e1748833119620741314b57915a18525a9c3ef007e113c43587d501312d361f9844e84070ba433e91e5106107ee101801f03f52d260c88306968b13c434d4a9b953610cc21a91a8906f0ba442688368ff723543fd4b41806203fa445d27311152cf6240869a8fab23543ea4b1f878e107a52dc09514b52c6e5468aa50eee2a72447c88f1166215258bc7030ed12c466358c570eee31b2585c75d04de197a581c68f0c0e173c3314aff8aea145257dc2c101fd2bde177827295e7116434d49818af2260245dc8bb0cf92bae026816501920402573c10f0732067a56fc02703f92b6e01f859d0f812b5e2898acf94f221aa455c8ab11aa21aa563c4670a591fae46a87ea81cb03943f6c8c30fd91fe63fc88d3109d220646588809583083c1394ab98ff2234c4014a758eb629d2559c57f0a55202642188089557181c302869a94bf024c52f4aa382f6070254fc2d1060d2a6e54b918f0872462a54bc42f085a466243bd26310ed2a4e019841e95171d6c32f4a8387921a6a53fc5670a29268616880fe87fb0ff41fc89a08fbb210c3ee48079166201a53cc8d5111529d62be855c94e313bc3ad857b0ab929be04a80c91881299e1d4828894bf018405a4a5b819213ec0a34a57904621c2529c6d70da61582527c6d70da6155a525c59d0b4643ca521c2330111228e45183d0947f15dc8da4a3b81f60d5c07f4a3782a6283c06189908ffb22cc3fe47338e4e1ccc34d4a2f84e2198a515c2252405286e50d809a944f10142058a23857e0af401b4a1ba3b2185a411c899104525fe01f897e941f022c01d815d0131282e2b98452916300ec04f91d90c29157e44c88b08ab7157c207855a940f104420c855893ff1944325841e93ef1b4c1cb924a8ed31b4c3b4486790ce10024f6c85110d5279601f89e18136277622689d98fba210c43949d581262492498c93112c925b6138821b0cb124763f0891591aa22aa25cc76f0971241e04a809312d923d647a8a8b123a245247ac9d511ea241a4eac1bd15f5273635b83b893930e443cc83ba938b12d42b049c183a6429a4dec38d13ed26e60b0907a866f0acc09a833693630acc19b49ad85e20bb40cf48e191c623824d4c4e7031a04e24d2c2fd077526860618138933325ec04d485191aa21424c8c139130b47743e9497f92fe02624c0c4850a4d25fe1e7897b8fba210c42c496d873209c4180819e927b217446187e29273224c46988689243)))) (q (q (ReplayFast.packedGroup 6 0xfd4953c03f254d4ff608b8036a7f7171c1f553f98832103c9fbc6d50da6198a9fac6c505b14fce44c88e4a7e31f2c33e53ef8a66229a9f6c431015d4fae218844ea7d327b422753db889e010c9d253d7a7b64f5a8edd07523b6030c80853e78bba2faa670c5dd19c14f9641c88d6a7c700fc4cc83cea7c310ac22753df88623e9a9eec6d50da6196294cc05101f1476e89f8fa5117b4a648ed88bca7b74f6c63285e51ab54f6e2f385e118b94f666358088a7af311c68d85e31a4d0f7e25383df09b54f562f9842f10614f4e0bd848d0a854f460bd8558a79f08d409c53cd82b6138c09c53cb82c64e9c8ffd1ff0a254f269d683ef278f21ac428925aa78b137c2168834a78712b41f253c18fae1f54429886b079e113423385630a5114be02c83dc8a5314a4203852ea77f054c11f809ca7531f543ef93a901314ef601f93668a3347f428c53bb8e8e15029dcc05907b548462719210a76f223c28b53b58ffe22429d9c3cf2763223c28953af93b211429d6c3ef26b14eae09582cf01f14ea600080aaa74f00ec0b18098a74b27b41e753a382b64e8601f8098a4070efc01f847102c602643e987d70fb220c442991fd24060f4a9cfc019004a13d40b6814b014a0d44295539d87ee022425d83e4957b2af4165463ba45207e2319c633081218ea9cdc64f043617329ccc20f046d4e5e27d81488dfb00dc5118215060d1bee37d86fd083d4e561c3874ea7270fbc226534f807a167c9a7478d8df21e343a153918dea26c29c7c6a90a1e1c6a9b8c6eb0e9d348e3548315131909de3c5839b0ca609da68cc64d0ed531263518779188b4dc436f4c439a32312462285d51885346669185e30bba3462691cd230bb234729c6c431089e4d7c056538b8bfe18da9c4c6f90ed129fe26f8a7ea70f13bc222841ea70b00f4120809aa707000404c5381885e113a9bfc59f23ad4df69af91c4a6f71594225537982c24d4c9ac53578afe4d5a9bbc4652515281e5038557073a1d9a985d30b13514dd620c8634a6e713d42935371a4de0eaa9b1c57b26c54dbe026817301494db623e848325154dae27d936982ca26a29b3c16101314d96250811ca6c71114912536189c6144a944c63b0c6a1bec9444017802e1f5a906d20d10d14d7e3f48872a6bb20c4434535b82fe02aa9acc57308994d5e39a8524a6ab2174436535393b202629a8c4470ab14d3e30a91d901354d36461934b93b2026a9a4c4e310694d1e01d809aa68b4a4c34d4a438256290a668c43b030e02ba61bcc370bce33429a1c7df26554d060128088a67f13ec0d3533d8bfe197a52dc19714b54cee20780b313514b9612c92e4a673047c07f5333847a17cc9999300a41f0dfc907533790a20f4299ac5890d354cce2af8832a66320dc468532f842a073a996c0450b4a0f4a995c059086e02aa994c4a307c94c9e2b184da967b122459e52e387a6119c971498189de05cc4c053258a7e12341f2532384ba02ba990c067078a0fdc45d51f1887a47c298fc47124b64c76447923ea63709748e287e310ba29c298cc7130aea146298bc30104e54c562c783eaa627127c2e683eaa62314ac29386bd0df61a6a987c0c325b54c3638283970ecd4c2e1ca814aa4b7010c92d5309a47e4b043f48890a60f22d43f353058ce22eba981c2170b22073a980c5a525f94bfe2bc8524a5fb17cc30a44e189c226c297dc13102520c1a97cc7d5141d4bde2d5928aa5eb119434d528da51a027a979c9c30bc62afa978c26d04de0c1a977c48125154bb627785790a4d4bae0cd819d060d48fe2b4923ea5d305a4973c0c902954b960bd80b4a5c7030400981010582078a970c1eb006d4b7e0c092dd89ce235296dc18125b3139c09c52d78afe14924d0c12f13412d261378a5e80d701a4035830689d706545a444e989d213ac23b92d590f2218a969c455092611dc488887ea5a315f43b352cf89c605fc9058138a59b009c0ff52cb955647ba951c3c525454b260c381be91db04b447652238092488a963c04b011208c405f52c580e20c1a960c43b25814b0e06180e0a583061c05552bf81924af602492bb890a49aa95cc04924d54ade24c8464a56b0574959c3f125514ac602c843702fe054c957c0ab23be0262956c4210e76122429652ab8bfe47be04a91eea55300fc2ce92a7a51a0262952c42504a6013c05252a38bfe3ae2950c97b15b54a7e04c929d8fde1f6294dc23b0135232e0c688caa53310ec0c680aea52f025406480f9252b079c01b529381f21b1407d4cad8b8232b2948c4350b820f62947c03f0476168c04d928d92f60f42945c6032513180434d527d884249f2943c031018207e416080e2a50b0f7412c85b90cb94a0e5a2869b0c06107a940c5e1172949fe41a8894a4fb18d431c87350ce948be21a922ea4f7126c23252798196119249ec03103f9040e1ee893d238903f6081801d01f949b621085ab0b5249b2939c4fd0d352c7e39d8729168a2c7c34d527180a207f401880faa4db2d1429585270e5223fa925c5ff0492492a934c16308e22362933c47101c1498e1f8925ca4c3108492fc7350c6149762d183d0a4b711c41e752598fc21f5404e5257872e1c143b64a71886a29c2927c403082218d2406c80d0fae027a926c5ff2497199c31a44018ffa1002924c5970c694916271813ca47f137c289523990b2) (q (ReplayFast.packedGroup 6 0xa044fd484783522cbc011876f06ee22844ea8a47160e0d940dd89588353008c0d48847151e1e645934847908e2c1c48381bd1231241e4238b070352025404981b52462265247ac1bd036a24645738994908f06a44948a6b06ee008c3b7879312da275459588490d3e1d3646486de835306a4547874d06260c5447a89d08e9b27a4583874d143e06a4547884704fa06d448349e98e9a287c59981a9151e0df437580230ede024c2be896d238e26544ea884511c21d3ca66863d0a7609d4577827d095212cc5698c4916552756011896d0ede024404989e88e9b2ccc0d48a8f06fa008c3b7809101261d344b689d513d3280c1d549d580461dbc42488c9164e1ea4595869f0dbd25b618b83151656133448c474d960e1d340d48a8f037a23d60408918908f008c0d4870b0f6a2c1c5998a8f06fa1dbc47a8ad307562ccc37580230ede211c44c91d291eb106c20984ad098e23d23a6c1a90836104c3a6869f0d522cac56984ad098e12fc47ac55711e91d364e881a9151e0a0c189874d16562ccc1be80230ede025404983ab108a2384a668b270a621ea40d08b070a6e26523a6cb3303522a3c1be80230ede31120d4c74d0352287a3a6cb330dd6008c3b78095012627541c689d112da1eac14b8b2b04ea09c434f831b0c7a0c0436f88c511c21d3c3a683890a6253224b6c38d052a1074209809312da09d20d4cb33164e0e1c37580230ede025404987af0f562c1c595869f13d2274418d86df118a23843a885310a6e14cc4ca8aef071e04640d449e9854e486a011c41d0036008c209802b012627a407784b9165e538459987750ee21dcc5478b2b160e24941939229099a132425f84b3143e291c18c8919155e2b4c07f8aef07ca1a0c06d87c51646198c3209232a9c327a407794e1064e0e441dd89e901de0a94a70c92913d212e459780ef151e1dfc5938b2b243648a414e836aa9ab131c07c5137907248724f4c9e913f6486c1518b26a01f20e441249e9883a102c04a8091005a006c11c8f2320e627a485b820129aa441411f913705a6403c31c54d5847227a4a6a90b693d3025483980911e4608e420e840b0476090488291370c6a18e43a0913102b62564154836513d22742807c365201e055c4ac4907920e2652a6fc39304e1537635582c8a9b71a941634ae7812a024c57354d9a12e055c81b54d7848242b2a23c6a5288d5356016801b29a708c40fe54d191c24dc2a67c39b0ed553363ba94cb8dd61d42a64c1a91329531e44c88c6a98b1ca4a3a54c387da0222a60c52d297f165c23383d2a97b1ce429552f9a5f221aaa5dc2d302f152e637a8750a827199ca0954b786421b0c0f882d8a96b165c953529fa53e04e202ac05500ae1f4247ad1c711e952ce21b9284a9630d8c296529f87f202aa571c7410c6d25a694f80de929f253c285850d15c5253e4a7850912d152be0028138a95b1d142468556a9571ad41dc5481a90214faa54c213046d4aee02493412575529e46193b910d152960b0809ca947012c166823303f14df69be88c2a9430a1c1898288a93f05dca49549d82da0292a48c03d25351cc639894908e7f1cfc34d549b818a041c09c5499894617241835493809e524aa4bc57308a1525620b8662a927093c05254918e4a1a6a521c04b148551c6036887128e222d41ff8642a91f127ca20548d80b229c2a45c11f03892b3e5678514a913105c01b535da6ba112a56fc055030602aa00cc01915bd521e01385b707cd521603383e6a90716242e5548191361fa4055547f89c605fc09d40a982fe070440288030ff61f7c05780a907f2003409c547d85a607e2a3dc16714b551e611681c903f151de063812501fd51d62d585a90d3551ce9d793a6a8e3110c4388869116a21942a0853d02f6123405a83eb04b216e4324546f8aca51b62168450a6eb101c9ba546b86220b2aa34c2b3070220daa33c44900da171c1f35465885e1142549c09509fe0cf454953b9886e4ee2a31c3f527d25012942c0590fbe216c94280aca8c307f40fd81cb05aa1a6aa2fc4e302aa04e29e8c03f079d4c9626f88650fbe15a4960818700a64c929dcc85b0fbe01649dc80ab091a4f4230ec42108321874296545d847e026aa2dc3fb04821852a2cd1e31a45515e0b092358a2a48d44485455930a0262a29c06d11770f1445d54518e6e18caa27c4ef26af10849ab544d885e4032a25c10b114d11ee28486a908f55126375874ca88f0c4436f52c580de4b12a22c03b013227649f0537382da4dcaa21c57708a55106277843f0aad50fe018801f01fd2d060288b41040150f622a8476a87721bc22649dd93ba026275cc3c51d7150e61548676a86f0aac9eb45838b06080aa1ac153274150ce036943188860f92549ca9302954b3600c92cca85f2064165542d82f641eaa15c17f026d50a601881fea84f10dc9dc542587ea113aa11c431089950863a0873f0b59507e0ba80fca83b1a8c36f541b8a3a1af43a154198a9a0e743b55417a82e3e1c2ce8f90a82f168c2cf8fbaa82b108c0bb80a480cb072420a841b0096019401b541384924e2a9fac53525a5044607a93f4821b04440868036a82327b4226540f807e026aa06c7390a51502e1128c5c91b747743ef843b11b550263fe886ea80f1f54435844ea80b1674a01c3f507a15006332938aa3eb0f448fa81e4a7ff) (ReplayFast.packedGroup 6 0x4de2b5844c802f0b6c3a08017084208e401f809b0fa6477415b82b3056238d44c28de502a604dc96d813d1c820fe453f83ef264238ba53fc7d510d64f042268361069e0d6c0da8cd4930b00fc1df808b056a0adc04d87d30f7a014c27a816f263e14ac23393e307da0fbc71784a928610b9653f865e85b7005c56382511b3a0b6ca81898485b7005c12882db2a06384a16dc2db28f60b926ced5031c312b1e05d8e2694ff1d142a04017958e005c6ce480d807e08ec40691ec930b38644c28de0855f03240b3805105a6040202fc4ff24e5005e6dc805f1c6a1d0421085972a1200fc00b8a7f1b7a0fd401f8099029e165c94d874108420f44429886d08a6158c29584f109e6054c1574a7f8b2e1d04210803f02de13d498f852b08ce158c1e9885310da20061fa8452802f0efc04588011bd2054c09b8017254e060402983ed07de29fc72b4801a63e119c24288009b73017c71a8597007e36e46dec7d710a6500a6dcd3bd1c7929fe45d8e5094b715b4a364969885e525a170c3cf01cb27b4229405f80be0b8421087410c7238d42ff80e514b636e47248de502a604dc4b48a0f085e06cc9d74a5b82ea121430e40e58e82108498f8467090a03946dc48019b7a03960ae80e485c30b8471a47bf880e106431c42e1877e022c71e898505ca0b846fd93bd002e1f54029886b275a51bc5058def05c637fa172d3c7077e022c9de81610faa005c4358053275a51bc5058dc31ba60b8e1f688ba85c3059c52d82dba77a1f54435946f1c81063e435946e80bf18cc39b87410e16017c7508e93130a4f1c9de81611bea371c3ec816723fa296c53f8e9680bf1c2c5639529278e261417282db05c60b841df808b277a05842b987d90faa005c40391fd10d614549d684df0f7e017c40087f1031e048c0df55298e8238f2a93d3af01315496010803503f104de15b82b3007e054ca2a8136aa47111c05a5521829e0dcaa8fc2cd03f5547620184110c714be697c8452aa371a0434785b2aa3311f429655178dae0464183551586d605041b955138b4653c26fdc16102a637ea323c4390c8d54461f883d0aa1f1aec2d9550d87a2542e4f68a9eaa1302eca83cac71b39541616981fa92730fec49c4abd861e2af2967c155259d4a5e02892969537023c54d48498d622122423c6a7108d4e7e211939ea75b10ac9d6539d80ce4e72465c4e711954d3e120934ea45f01149175313887e4c4a422c6a7108951fe0aa947ea4d301249d55263808a498a2c3c3bf24d10f0e1e1858695b7010c56d5477809251daa6dc31129b551e60259478a99b0df4a66452f886e14baa5cc383297151ae352946aa7f711049fd539187064e4295bc4f7256d26062118980952f056454b4b5796ae0f42a4fc447033a0e6c05a536f88464dba702c423293d044619181109acf104431b4ac7807e5414563823904a2026c3ed880f056a389c8f68e04958f2b1c2cb803f1ace38d2a73c3d113da4faa563d4e70e82108431c85ff1c92106456394e6aa0b539ca8285ff1c921064563c741084238d41fa94ef10d61f5442893a127a2053c56355058e821084126803f0c7218dc2cb86671c9253c471a4d6788625402157c2af1bc2359ca3a55038b464a6e01f929aaa030fd4a7fd4fb089d2b8e2108ae2a9fb0fc453854fb93da0f42a7cc169257d53de11c85970c71539ea738e3c81cb00fc15b82b101ca4e82a7ac7db101e47b2a79c31f077550263a0931ea5374a6c11d87db101e5022a78c3f507a227b49c054ef87ea4e02a76c0af0c7e1502a75c8650a8124e626f85650c7e51bc49c8540a777159c9dd54e98d8616b2a73ce3529cb0fd4a71c16127421f54a71498582b64e8c4c294e091db012447654e390d62752a70c2b70566491200bc2b7056a00fc00b93a0905f20bc32c54d38096534aa64c049078a02540649487006d3f9e2c48fe6a9031fbc3ec8a0ea8fb0fdc91153c7807e0adc15893a708e24f1aa1dc05128f94a8601f92a1274d502615a82b1007a078a9e3c16301cb03943eb537b877e2362537c16914dd25a615b82b1007625a29b9d3c726b14c0611e9300a5ff13bc97f531f89ea05bc296531b82be4c7a987c56909be4f2a961c05926354aee97d8088a46704b495d5231847e471ea4b89d9294946ee2e088a2989327eca048b06988b10fc20f4b338cc21502597c0eb006d2a7e216937a93f710b44fd495992b22a7a595c4df0a292c9e45c88d70e352c8e11f88c095070f1c5414b0782a24c3a577c2530c712b9e1fc844c95a705449614aaf94f2245428983ff0c292a3e2a6876894d7144c21691fd2875291e21d9324943f108c9b949fb8ada11324f4c187087615a426f948093ab10c49ac49d1809a0292475c3f314e119861c186f5066a23ac3a7465b8cc2104432d4995884a02924b6c0c9028925661e28071237524a62508558924316b4210848a92331bc438d48f58a6a512a424c0dd0a1650f2423c6110e31204636280f5102121160ec82c683530c74a0e402383522cbc011876f11ea2a3c48c8b3312521e245358b2b108e0c5c4248845119220e436f867923a1246601181a9165e1c9c47a8a8f012a24645358353067e25641ca81ad1329246637a88f5151e0df44908846920f1bd419a48f58046024404983b7017d211e1bb89d5160e211c0d48b2f037623d44ac8a1f06ce))) (q (ReplayFast.packedGroup 6 0x2045b781b7035633ac1c78c12aacf446c16293212ace5664216844f10d61f54aca5599a51e43b2acac03f2922026450793bd029e054c7fd90e7257e5662ab3d11b08860fdc03083e5091a4c8471e955b226641bc216856d2ace27ea88dc2c522365654acd90f8ab3b00fca31559b807e55caacac08b229610ac5a99591829e054c0ae816120fe406c95f9158a2370b14591911a960704b4581511ba2365644aca5599a51e417aacbca0f20155656162842b20de4a3ca12886b0faa21449e890b308ce283c157900aab23446cac882c4ab2708ec85955918856022cac7c15316a50b3e16780fc9b7b10e46de53b5ab164ed4908558da4b6223cac5c4e308e205642895411a822496aac4c8ab0c3147a6237846923d1561e1c8876a9fcb11fc7f25551890a55424acc05112b14fa69f491faab0b21ac5055583885a43faac0c9fb22ad146692d847102be146442a557f8b920faa7f2c0cb256d13a66e78dcd09d23f92abec1cb0b2955ee246953aa62f023c98b478587521d1c3c252d588aa4b54a1e557990d6214409246178be6185aabbc42302e614b2abac10100620802973c16525cd55ce2159462aae311541015339837e030499c42c5816e0b12ab7c8b911890b166bd80b705890b4609582d0aadb0d840ff42c5858a3c6298bc4e327a90bf617e9316aad7034c34a85acaad350448fd556790d22194a9d556585720af40ff5563885610b48a4556190d621448fd90a6aabb17cc88155558ae6455aa50c04328c50b1605b82c4a36f4e044fd91b6824b011492e40c78092049406380faa8ef04ac167941ea863230c4f69262a53300041ed5225846608b418342c5858a3c7a68ec239287533a64fd8f2899af122434d4c3582ce052a5b2c285050230d242bc10f060d0b461689298858b3c4c162943116ae3bfa283c08309a90b1616294310b3a141c78b842b1186518c435887110d20004021891510a2208c42d8a71079a0f6c1ee85bd0b8a02c423382591aee3b54790812d04da09bc42b823905a651dca1f94a3060d215e76a8d7508aa1b3c2ce92010c320a24a5085f70d520e8444f88b90f9a2094169810b02120b245b24507858a0184a18850714be41ec214844f28c621a4000885b1e2e29c47904507858a50c428385630aee15b42b98f170856230ca3188690002216c53883db091a3c6c7918f1d1e42111c27792248a0f16741629431077e114c4358869122a214442d8865280a0f34000800300863c5c2158a7107b60f7436784550b7216f442b8613106a1aa43778507287a21d46ba88b890af05ec2f883ff1e421124331865d0e8a19dc2a0875b1e390b1605b885728620b1478680450b46371c9908f58858b215ca1882c51e0247ec429886d2ab92d5e2ce8045047a518c1fd8b56858b215c2d880612862555406a844307ee488c1f38213046e0cb419383210b3a16e41848d1d19d2335cab083a9058a206640c9446aaab215c221806128620fdc99083e70b721674ab08ed32aaa3c2aab0c045044a228a42bc0b710ad557e23383ccaabb27ec9908f2890af215c78f555b888601841fb83e70b920f9425183c525c2012c5a480890466472c2759528aab3154c3da553d809608cca9e5557806207e2aaac0431b8d5546169941eaa5309bc4bf4959812605a453780c9020206440ca895890af0f14970844300c250c41fb932107ca0f9c251849b2aa2215c43884532702113c2b1842d1eb6282c2bb85c71ea23d742ce9405079a010c2338ee1244604b452191cb09b609bc3ae86e112fe1a6c5558b45072a54a2aa8d4310f860fdc221806107ce16e49909550aaa7554c4bf838f073a1ed2aa9c39b071a1ed2aa8cf1d085a1674a3185eb008608849118ed49c7b110c71e554f87ea0fc473f546d87ea51b2904c1512411552e271954aa9630fc473e4aeb95d6059421184f529624dbaaa6c2d306d5552e0aa8512a93b108ca4e554984de067483d554784de09b497d5333877e4ccaaa2c3a90ade0702aa1c0c902ce03ea8e0c4df0ad2057c23891c0aa8315e421184ef02ee149aa9fc24f28752a6ea4b8a9b10d12d2609892fb09d62d22a9ec2d103f154ee0c084e70a7d100604784e708022c1aa9cc83b0f9954ce0af9532aa6f03240b280faaa6b03240b39298aa6711c491f553189ea0522a97c4a90a5954b62bf93b09b7b023c6de552b8b4a08f430a55298e4a1c22a84c16f0a51541e1fa950387e24452a36c3f11e7550c61fa9403816e3c624b6c16512d94f1e1d4828ca76314ac294848316894ba627a92e8a5c3024c030804b14454a6e8d5903f160e427a941c15d02a605847f24ea183ee4b8249ec01d12793a4e15c82bd0401395e53f814b01a24a2a728c4e302b61452724c19720f600940a64e41880e106431b4e3d8daa1b5c03683ea8c3b1084319861d0c7138be23893b124b5389e04f897b079d3866217842d2365384e12687410c6537fe9a5844e9bf715342a984d480d301a40cd84a1024f031c093811c9beb1b541f54def849a2b8a6f4c421250537960b0923e9bc3108431884190a49359e2018d669ba710bc2254dc7a9f627ea6e1d069160e448a6dec4e7106136e627184df213104ee2738181027536762b98577226133562b9856d22552b1e15c82bb06e129fe15f82bb029528fe2b68a3e802f005ca83498587de113a16dc3ef27c1) (q (ReplayFast.packedGroup 6 0x13ec0cb9350ac1f19acb074de18cd63782b08c7410c3937862bf8735084237849b686308e7f108439f560f8e6a18ca44ac181160e139c44a54738ae651cab06d2ff256e1cb2b05c4fb032e051ab04c0c918692bfe271815515fd581e19f836ea4034a2cae447ff8ffe2c1a44dd20114b51ffea9d87ff113558162bb845094e34f849aa8a70ac035804854560387e65112b00c2411e29329e2cf8ca6abff27ac0eb89fc915700f401d8ff0910f22ac97e45eb8bd6221c4364ddb87ea0fc48684dd99bb6376418355fd87ea0fc48c64a9f953e3c6a6bbcd7b1aee0c1aa87c3c9080a105c31b950f0c6957ee0259502aa270114a8948958ff622542a051bb8b4646eaafcc3ff0a8157de42983d2abeb10bc2168f5a994f329c61685dd195557ce31b86330c0216caaf8c6d709a957be0ba92bcabdb1d0421095ec8c3b00fc3ea885101320f441e7814f0c394bb621092ecabdb4c7c25e873eab6f56dc9d655eb8b661b0c360943e8e7f1d0496e472d8e5a1cfaaf4ce3f254236ea51fc573147d579e2ba919eabcb058481b55e3a75e026a95fc2d3257d57160b08e1a988f349c69085dd188d4afe02892be91b32364ae294d7224a00fcaa355dda67e052aaecc36101fd48be02c922e91b32364a6b803f2b8a57740ae95d8abc311f423255a383f624f4ad1557589de25c246cc8d92b8a535c01f95752bbb02643ea886b27d64492abac239029e577211ac17f046a517a95fc3d1079e165c233957491b3236409288590fba168c95394d7257e4ef489652bf829e054c95f4c13890a304a46cd4d72b8a00fc1df95e1013223643ea846710d6437ca71942321ce158c2bb8c1321e95786a6b814f02c2054c95f90e6abbf0b040f055dd846256ca9c9c345029918762cb84670c391bf6215939284331bf410c8306ab9f10843198e412b9e14aaaedc17f015d5766a6b900aabaf019c1fb80890772136aaeac24d2b85369e6d28da70d35574e1269450aba3106429655cf829e52d2ae6c12d25354afe95f906eab970b4ca1d8031025a03e2072c0e507a157263a084210c71571e54f8f8eab8b535c7d055c38e821872ae0c187265551f6033947cab7f0e4432f5285886e111494255bb84ce56eaadec16f02960d4498f55a582ce26a2a6bd4d71181540e15c82bd03f1535e05d94d7007e16741e888590fba283c80295111ec5535ea6b823104721824ad295b2a9af00fc2ce83d110a621b4a8193eb29ad56ee1348306ab73436c2c38ff4ab6f27649de55b582c205747fb4ceb857233aaad9c05105a6567ca1d80310396484c08055b191c21d42162c0c9058956be1db82acab5b29bc82854b187ea52c2585c501083d25ee585897b15b556ae3898616ab53019c1f455a78be6184aad2c14f2551568e1a6814a803f00c400f8100ab4340fc2c391a4ab3f091ca82555b8da21b4c3dc5547886237faa4cc4410f761edc372875d258a0f94a4c83e6aa6b00fca88c43128c5540e3e08f82a9931d143db545580be05329d2d3a5089d04be097848709b523fe24188fea85b058457f540d82a60604aa24aff8e262bfa99cd55103024ce2713c03f0a4a14ac233814f1c4d4c9e36586cd0c854b7627a816f0a554a6e16995349ba738f474149ed93da374a943c01d250d48060a99352967b032497482af2b2a0cf459e4e49887254ea6e1c25928592cae2b48b2a98f313ec7244c1382ea50325b4c03f0b3a544209fcc13027e43ea4d0c37704050f7e242857f07bd0b1602889a0827f0b14609813f224a00fca2e87db0abe08fc2ce92fd224d2d2683485e982a65154aa8413f858a540c609803f012e04fc2f4823f28ba1f4c8ee8b690b62095c09883f7088601841f385c9046e4c842ce8e3d078a024cacf807b1b86288c5a44b69807e51743ec88070fa647743ed855f047e110c1fb806107ca12d425d812d0262047c1f385c909464c8471e83c52ab64b8489183072a8e25fc0bd839d071e56442ce929b0f6a1c2c30c45e9825a0fdc221806107ce17249908e3d1d36469c81d9547169225fc84d817b25b904fe162950308860fdc03083e71826025ca64823f0bd216c42ce813f12fe193c12b8ca8827f0b14a648c132a0617a42ce85b1047e0fdc221806107ce1724a3383e509464c8404b809324024c9c0d183f7078a095c0e78b692b3e08dc03e8327006e31e409f81b71741567e9118c2d044a3fd2993c2ed046e488c80252019826540c99082c5299208fc01f945d0bd216742d887d323ba025c0ae92a11b86095c890816f174117a601f945d0fae214c3e988650fb61f0c2af823f07ee110c03083e70b720f9424693211c7a012caad80890442448c2ce920107a617a41fd906908ce1b64993953aab330ea40e255958792072c01b55918ade0ea40e15503858a53246099502ab070b341835503847e540c46044e58bf61394418556789ea0532aa8c15325b553268928c1387ea304a9a5c6bb0b6946de1668330a2bb04b4aa8511ba6964f82675c31f060d304e162911b182600fc9908ceb2642560cace4ceba2ba56449a989fa98270b145919567058a446c99083f70886018401f91b710d61f54a4880991826283c0a98ffb2992417a609d11b2642559c22183f700c20f9425183c525c20b1471e84430ce2521c609886b236d304e025803f0faa214404d809907a208e42cb81fd244a) (ReplayFast.packedGroup 6 0x35de030907a9adf365415e8d990035299e2e78662904309ec17b82f505d60be46bb801b057a09646be8a6710421f546b787411b3309f404e9491029e57141288ac69afb35bc3a087370e160af413d8d8f1d5e15cc0b094a50fb21f548fe886b0a2a0fe4a4b4d6f85ee006c13e82f504e6096413d82eb05760ae46b7866507760dac1288d7d1c4a28ac6c74d7d9ade0aec15c801b04fa0bd417582f704e619941dd836d029e096415e827b0aee299c41088230faa21c404e845307ea35f26b7cd6f1b2b0bdc17a827b2c7135be15e801b05760ae46b7809d2922053c0a9837104a25714b148de29adf0bdc00d827d05ea09cc2ff8259057a1a5c34382bb05721f6c3ea882310d60a24143839f06d609446b785b30c62108411283f51416386a6b7c2251c15304601f92a70136053c9e042bd84f60bdc17a82eb05f20af46bb4bfd8ae6010c9b9847107f24eca15ec01b04fa08e4563814f057a0ae411d8e071c5600fc9d087d70faa214c4358b6d27020f4472585970bfe57241008e3f00a2496c6dd4b6d87ea38aa13dc0391c5638c413d80b71b3d09ee215805904f62d9e3ef8869130909ee15d82bf258202ac6ca827a96bf10ac9e44ac785ea0bac15d82b906d20dc439b83ba835f06bc0d981ab176d06be5b681af16bd09ee055817f1bcd006e714963f04f6006a4cec3f511b100e60488d6e8037367c5638039003525d68ef93a080fb21ac9d4886880370bd417c801b0266067c563815302fe10c404e87d30faa1f7c8ee88db10d602ac995800d0272137403e844d11b2158c73089711cd901f6563801b02a60274218817f0fa61f7c055805326561f5443588db05ea0be4099819f12ea01f434b868712ea012c2da83ed057226746028bfd17f2075c608499d92ea01ec151829f16ce26742284c119c1e22ec70f499d837a30424bac2bd057e25d4151899d133e00da4bac97712ea288a00dcda90036016456384311b321f4c3ef8daf015536666cc809d029e36826d7cac70036590c6d5c3ef11b136a656380399c8e08e412095fb1c0d006e563801b0fa6366404a8da1029e026404e8039007a08e48f295fb1c1d366670193851bc6091cafd401b88621f7c00d8e311b3202ac960817b1b5236ba6ccc0011b3236a46f595111c0536a615d82bf2acd366617a82f92642069a00dc7df08620aec15f801b01564b040bd8d9902f636a46fe8ac7086236ac6d7d3211c0136ae0bd808d05760afc04a814d2c6a137427d9643240637526d4c2bb057e380cb198eb280372b1c17b82f505d60be40008da900363aac7018161012a0264b1a87d91ce237648fe953326423aca00dcac70862006c6f58e6b012a58d4a398dbe803710c404682bd057236ac6d785a51b6a006c04a8de3046207fa6dad63523ca012c70d8db524064c8426f8e1e9b5f008cb1a95e89b571a5c34385ac9b533a2473094b129ad36666f896331d0936560bd814d09f6390a6c4c869292d35be02391e49ad310c4a4b4ac7817a58ea13dd63f1c520bdc17a82eb05f2591413d8d771b3e054c0bf8ac7047202743e987df11b64cac6cc8e42958f054cafd8e07007a4ac404c8e310fa6236c9908e428d3305d4563427bac8a38a4b1f86991b2a09ec6b48de7141e1f54435817b05760afc0a684fb1ade36a4a378daa9adf10c40c394731d4d35a60bd82bb057e35a46b78187029a13ec6c4427bac761a6413d8de71b430bd417c82bb057e051499f8a7e84f7283c3ea886b0fb2201c3e987df02ba035417b82f5057a0aec15f8179012a09346d0814d082a101c27d92e904f636bc21880ab00a600dc9a1866b147e11429a1c24d1c820d7c03e82aca5d30934333938b0e6e28fc2c08c189b430bd417c81a7141e1f5443592e91b5236849d693211b494ba650787d30fbe10c4995932128e63a026d7c2bb057236a46d78573085e58140e08db1073e1cdc1b54d959c5258fcb22869905ea0be415d82bf1bce13d40a6817b034e38ac6ca8d99a64238c26cacd9f07de010c99587e10fbe1f544288869141e0f3ca1184670aee4d5c6c7469985761a646dd92e91bcd1a666ca86991b760fd46be8deb1cd6590c04a96351b3239849a187d29b330584a528099047200f4afd8e0a8d331a646d04d95ac8e367c6be8e6b086227540b0886b10d21f543ef80990002590c05546998d2e1a4c34386991b2a36646d48d6900920254adb91e51b4d591e17b82f505d60be46bb8d9f29c638fab22c0bd1c51590e15d82bf02f605fc0c38deb2c6639b26fec2bb057e37f4b198ea6ac831f5c42983f5024957ee11895faac7f02ec7144ac78e822b1ab1ec421254558ee17b82f52c730bac17c8d76ac6f1d6c2be87b6a62701b498949dd807627728f2c2bd057e0f148f25635878a0af415f804923c958ce27d814cac6305bcb14562f8d562462b16c255132958ae06192ceac5313d453f557382ee1d0412a8ac6a5fb010cab951d9a3b24bf254dc15515354f56005801127a9589e3e993bcac4b200c0df4c3581920cf461a554d848e5532b11c5730ada3d42a97d52f0a55163e2c785ccac431b0c34d561f87ea535ab0ec15f1e61578624d95e0a317462ca4185b703f9586e0a99086ac33123493c5617881e14b2af0c0d12bc158562ae84a90ac1584e0cb80b4940f10442bc8499140d57deafb87d693db15cc4f6925aa6a3))))) (q (q (q (ReplayFast.packedGroup 6 0x179c5c84b89971217745e04d5d88ca1c2434d48138da60e44675422b863608ac40986de9ab70e3436a821b19d535666238d5d0bbe319269acdad033d2fb65e28b950bbe2fb2690c8a523863482631cd35168d317e3b88c5898b72e242f18bc49887310c62d85d70bca17846314c5b98b6176c2ef8c5e98b7316c2f38d589aaf346c6ab85db1ab5470e2f08d5c990b32ac61685e719093aa65f685d9172936b6aee814497a7085c5e94d358bc6276a62ecc5d2386356a5ebc50f0a1a2b425e9c21d04212e7e287850d1a692e7631b85ac96f3362c7548dad1d3253947374b7796ee2de45e9853b17bd2de629b853517ad2dde5bc8b770a662e02597cb9f174e14245ce421181e62cba106c211041909e610780b104f146f61bc91bca8e320ec40d546187e6230c9aa9426a88305fc46d9624a85b194c13953cb8c0e107a9e1c431264721aca4b530980024c4a8dac15f26112256991931080ab10c41df88950e8e0152475c43b23691ff602c83f30ffa23aa8efd1df258135a6218817f01561f7c4348d68a3a3061c72348338862213c42987df10b621b499594270a6a1132309c83326ba20c42af884f0c2614241e646a18d421b7a106c20d006d46f614091d1237a0eaa9e0c58d006d4ece3808764a75310842778735289e14ac233814f26f547de1699478a3cf11c49e551d98d8a08024b8c3ef29ad0796049844923ed01be2bc84ef093e22ec4b8944100de479a0eed1d9013904564fb839d0342069c58b81150295001e0f2800703b94e662c681ce96171a5434785008b2700d40e786950d1e164c5855383821e4dce2a681a298bb4dcc62e85d518c14dce2f185dd1aad27460b889d0a68710c46da89d4a67f4cac9af86fca64b10ec0b091b49c3f054c70f53238002518a70fc8db0fa650d2575c48515d5241e02c9312910f20e448347fda6aa4faa379c88728c901560bf8431018605442b68b0711b6100444a88bd0ffa200c37983870c7e1f940df93952582048402a88e69c370fd498d4cff89064bfa67ec26f20f52746212825513a11c861078e1a8e3b1c7433c8720993b0e3c0d34c9987024872601c40f08221c22600cc011932300c29d8ca49803327460085331815327629a8537193933ee67e8cfb1c3e33fa989c9fb26be4b02988d2c126be296a67ec74519f933ce3bc8cf2825f1b8c09745958b5216526bec32b1af94c2e064930a85971ac416549078706241a6d7c4251b5d13f627e95e0915700fc45541278cd6574a031c063024d3a6e00d8e9aa5d310e4a385239aaca5182901c41926214786380841ea36b4c944f487d327053c0e43584529d6b1f7c6ca4eb389f6065c53a4eaf807e4ac2755c0c902ca13ec0bd8146820701643ad84450cbe196412c85b902053a9e21d808d0fbe20c400892c09d1f00fc1f7911a840704841014db590d636d44344e8b88623a261fa957928493a1602283f50b460392740c17f16f116560e585c70b2939c605c813e9cdb094c31a41df847a077a726c82f04e1392e32c882f162d391e21e93229c8b193c8da4e43847e564a322c65904e910d62e085f3086a191271fd56d03f938c694790169c57194c1cd87669c4b1aec72285b485270a4c5604cfd99f6387c67e4279873209e270fc7791c3d33f63b88cfc9c3f1dfc6b24e1b8732545a707c77319e133ce3b8877719e5382e01f95f7013d381e01f923907a5380e700910f0b3e3c0a700c59d0b463c326fec293273137c62cb95c88cab195410d858e9bcf37940b09309112200043ee9366986b13fc61a4de382ba49dc5074ab38e6a2aca6ecc4450cc619743ad86769bab165c3194c4589f602541e28c449b770954a0a4db58ff61f7c11a4db1ac2221aa6d7c2551b531cdca004da5847e52943ed87d90abe47f48f083ff2859367e0b594929b330184a914591842e16442e74d9582fe4caa6bec7ab06310b2e18780db059535be6b3865e99f3014416982008b2b18042ca4b6f89864f0a2a5cb6f098234422a2c54b0a8a107a5b6c4210e6a5002563c15b013129d62228a74954715d4acc411788c2045c06948218afe52f23c3c01b1cc91a5e01e8241269e0fec6ff469380da110c1f342f9890a03f215ec5ff08424e1a13dc0bb027d006e00d827d04f61a4c09f8e2a84f709ec00d827d057a02fa171c25106d50af615e87d510d6230c52d82e30d2e0bdc72182f926263a2a17cc2bd0faa21ac5b69380857b365415e801b04fa0274a488d6f029e054cb188ac704a2378a171c8210bfe0b8c33286931aee0be4b1881971ade1f544358a5b1d4e282c1fa8e6c8d27006c13d8a028853029c05f42e3803609f417a82eb05760ae41dd82e30e820db40a78e4d057a365404e87d9100e208413d801b04fa15dc1d481c102f635dc05f42e3803609f417a82eb07760af43438d6f0fb61f54411886b14b635f42188aa308520c6417185770752114c14685e70bca31ec3118cf885c73abc75a8db1141601b41714429954635bc3ea886b1afa10c421485ff10420af400d869305ea197c3a287690f0e3abc6d88a0b1aee01b41f6855307c91e1e3ea886b0fb6224c411857707521e1c22985e705192a8e6ca8d6f0faa21ac6be842b08621f64403882100363a3c7408da50aee0ea40b08aa31aed35f622894970aee3aba17cc2f505f211246bb865f0eb6068a3b6c76d0f61) (q (ReplayFast.packedGroup 6 0xd540e68c5119290736469807b0102073404180791c620d5c4b280bd1796134436b835506ae0d649eb8bbf221e19dc1d78ceb2a4644b43a685a302be3fea5e5c0811c624f5c5ddc7af0ced25967a98f351dc611c40af8bcb179e2eea469c081010638c446983af075a48a4b0b48d391a60c8c03d8081010601e41aa835706b232549eb8c430556259436a8ceb2a4632143a68b8b0c2217942f18d2c990b43f411e90ae91a70c8c03d8081039a020c03c8e3106aa0d5c469932127e648a4a1b83bb071e0e44a448c43190a16440fe8e02a91302942018407138a55fa9f9c35506ae0d641d7857d165e325426886d719d6548c642859d1d5b167c86348d3864601ec04080831c620d5475683af11a6325636886b9192a33aa469c3af076e0c8c03d8081010638c41aa93d718861ebc36a84d119d6548c16c868511a617243384eada45250dcb0b4d4384fe43f2655cd510a16350a647d4c7123130b61c193f2918324649c786eb18e9073604180791c620d541ab8c8f291207340408c2d177e2304653c16102ba408a616d437012e52f488741cd8102020c647943706460d641ab83551c62020c647948905a603cc5df95a901d6025c03c93d7194e0732460c8c10b3a32ac2f38c2c839b0b5c04b8341057202fc33b94bd01260ebcb0d81cd1d5956a659793d70f5e58a2a5ec27b017d52260418c8f29120d5ca5e4be580762f92a5ec081177d522603c8161291208fc040943721f92f3e2f08bcea91301e4718912ca4e71bc419b93e5123134ce1db9228992b548c16c4c8f8d721b441aa8323025a0b6402580812a4633ac628c3af2451313609f91408e9b34cc3a64b2f965e313464a8ca2989b143c2868c8e97173144626850d0a122e2a628cc5118ae142c5cb4eadac1230d49394c4d989a2e3264ac50b192939560bf807c994f1b5472a8d871d5a387411d8ca68d2b0b5c07580f306820d6415c86d519d6085c20d841d0e122a0c90d8bd2883b1074a44441b8836105401b407986aa52f4260835906ae34e47188341064601e400e8025006203ac26684b5099615fc2bc83e5045e4a540a480d30d0a1a5416c94d303fa19dcae85295871e327405d83ba845f13d427880d280f352f425a835906ae52f42609633045e4a542028078a52b0d64a5e84c106ae08bcb19852d082a01e6368868b0cfe0c0c36a8323025a132c16c95a900f2355a117d4bd252a0e44191879b077658ec15c822f10260d5403d95232c694a56a5e8e3106464a5435c82d52c71590e0239414ac7f01eca0a95e8ac770b541918e31297a1ae4b1cc4cb0afe0ae4b1483ad045e50dab00d601221d58a61dd867705f608dc9eb529586b20d5ca5e84c128960d541a08323057258a494a9635825a0b62721ce43244107361e482b919d631ac0e68036ac67102cb1952958d1e0f2434a804b24724a5403c9633883614b2b14cb451ab9589667586d51885585e33b93d6a97b0d5c1ac852902220d5402594bd2bf708b4a9154bd86ae0d642948111009603d41aa84af08fa131c26294bd081e106c20a84f501a601e4afd54bd86ae0d6429480f5098a131c23e84af02220d541a0852b2c2e52f40a556178816100c025835501a64a54afdc0192b2a4a761f28d56a52b10142058079809601e494a4e3186aa0d5c1ac87bf1c62570c21084c10a5538c61ab83552bee38c494e55f7808e2652718c32306b20d041ab83551c621efcb04814b02920e3c675867f05b252f6040893ca7e74fcc3a8529d85720c8c1ac83552a3a1efc7188813253a57dc31994bd055602040418c431ab657a2afbc38f2a2e155c0d155e9817e01cc05a529d86b20d5431987af1c62204c3df951d253a0e3c4e2529d86b20d54319832305562592754c11701a6117426849c5938a1602718c35906aa38c415586329c6302041aa807b2a4604441ac83550c660c8c17d83bb06ae01ec4ca80bf0102548c0418303057231ac3d589650f7e0d04ae1812d09a24a7408b8149032e2efc7548e3102ba57941fa816120453aa6754815f1ea23d1c7988f092bc310b47444ea99dbe3aa476c4e3182c256d40ae8e3120454a7694e8be7006e085c621529d8816107431c50a19ea2054c8504ea99a66168c0af8ed297cf101420b863897cb058c9d3929d01cd2f8622e848a97b3052408b49658f5e0eea3a6cbe7179614245ec433787020cda0f3c74d11b9021e29b8389299501fe191823700fe01e404381f103ce252c5c885e112ce259401b4b9192b6008c01b494b9296253401b4b8f971e3aa45f24b8f97c22e3c2ea8b9097c317742f18be0a92b1034a4a494f929e2552aeec6a30d522fd2ae9c5e10bca3152940c31b28392fb62f28b92977f4a045df4b8997122fb2940d5d30bca4a02ae9cbe50bce2e3aae8c7c51a41355e2e78c4298b713d42924bbf98b62efa6a4cbdd17b2178c5c64d219a42355a69cc4032c2d34ce699850b0a1a34e2699cd330a1e3522ae2c1cb0d355666a379593948e21a2626cc4d0a1e315aabfc403080e1572abcc38f034555b603884412afd559e5f8877117e555963be8bf0aa4707240fe54bd8f5648a2a25c4092ba1356629d944a978b2f243b88bc498c31b4436987b0988f2eec5e38509177926d66ac8c470bb6179c630493592ca26d449a54b197de4f9c5c953778c6e39049bb4bc1871e34d25c4cb890bb6) (ReplayFast.packedGroup 6 0x2e0e5c18b970ee22e625c1cb830bce2f125c9cbef1726559c13f91049737132c15581e69707179c5e341e797de2e4c2f38bc2831701fc26080df06aa0d5c1a083590646079c0c582ab1745062e5c18b9b174e2e941dd839117521dc444388c5031521061c6829507750a5e1c682970775079e06f835506b2079c6188cb50bce132c64441e781be0d540f38841195e2fe425a8c9a97f3037c1aa832300fe0d0463986f11232305c65b8c09066e20f44408d589083079c1aa8341064621046388c2917f2246463a4bf989820d643b886eb17f521060f386a90a1e0d541a083230de22104617891918661dc45fc938f11ae20e44708c3a92330aac4e448418de20acc36486a90a1e0d5418d8bff07020cdc41e884111be24643b885e7180e204c25a82050fa2042c2658c80980f0d542658c8a97ff01fc260835506b20c8c6038bff1815301e03f835506460e445f983bb0556301a605ccb31816305e1c7924697ff1bc43b88bfb982e4e3a0f3c4c101be0d541a083591856324c637831b0de22ffc64b87711846079c5fd883c97ff13041a0835518de0acc06f8c930d9201fc1918813096a2fcc1028c8d17fe0e0419b810b2a71308e260834106aa31bc06f8c930d3e0d6448c8c1791ba2fee464818a97f330a49398bf897e7153494a4beba9a2231237ac079025a52da0f3c155272101fe03f81e70f361ebc3b784c101be0d041ac8bf117d6231441c88e10dea143c6b28c2519c91bd66a08cdd0dea4e44a5c8337026614c4abc8c1697e335842878d3c97d701fc0f3879b0f5e0ebc3b784c106820d6419182b917d62fc46ad8bf30a1e34ec26585db1a112fce3d78d5f0996176c6944bf197e6143c6338cd31aca33948e58bf11abd2fce6278cc71a8233748e58d3b17e319043304beb86b213043b7818a975f1a8c34f8d3e83170c6c26586df0d461a7c2f38d0a80ff1e6c3d783af076e1dbc06f835706820d6419182b917662fbc5f88bf30d3e1bc40c588c500fe2ebc330864117d6472c6348b9280ff0d5c1db87af01be2fbc03c8d5b27ce2e4ca5b820f01d601fa0c5c3830d920acc41c88e111824e44a5c874f175e04cc298863d2af209cc5be8205041e062c5c9831b150d079e3d783570682079c5d981e70f5e1dbc26080df06ae0d645fd884111be2fbc5e68bf10d4624625fdc1e701021ebc06f835706b22fc437888c1175e1a566ad94b083cf1dbc5fd81e719221aa434a86f11232237446b88c91072238419b879b0f5e1dbc06f8cb1184630ec6b14cb18ede31a2460c37f06691a560f38c910d522fec460879b0f5e0ebc1db876f01be01e41a0832319621b546ad8ceb040a087434a924103a232ec1158ce2997709fc65d4cb199c2338a648c7af06820d6467287af0ede324441c88e1184a0d643cd87af1ac930961ac86f5066e4e44a5c81330a6255e46124c9183ce2fec3d7876f01be0d6446292811ac131a618d86de83cf1ebc26083591a7e1ebc260834119ba2fec3d784c101be34f43b7831b0d3e079c48c4bfb81021ebc2608c4f06820d645fd4c3ba72252e409985312af12fee3cd87af0ede15f461d8c69026604d4abc8bfa98d331a49c886f51082237c9c78c6691831e6c3d7876f09820d541ab834106b204b42bf8d07174632442ad813318e232c465988c127ca4e42460c6a91181341e191812d0afa0d541db8079243649040fb86c306ae0d0495280a5016e01cc2028407193a3a840a4956a992b3c6c642d0fd047642ba06fc12d01bd30b64e885b49803586c7984be587221da2322c3c9080a4ddc2da40df80f20d541ab8323248252dc0fb80731a662ddc06f92a5014a02dc201840924521b0c6be86d1075e33ac91d8645242d037e1918079098e133425d8d3316ee1b0c6be835706b214a41a080df24521dbc4088bcd17b62fcc5f88bb317aa1bac8e9853318592dde1c887950775141602c94fc81bf0efc03c8323248252dc26784c7099a12ec0398d3306ae0d6429481f703d61b0c6be86d10b2e0d541a0839f023e0b0415c80bf297a50cc2d48d671c8248a41d7879519d6155c5f280b125e2052444e855b16ee300404593a1007e1f4c3eb87d90faa1fb4429880710d60f4c0e285051aba030406f9425207114162f8841d018220c406f85052081300679f8f511e924f247704be5a42e172c4b2c5ff1add2046653961d1db1156e94189651dea054476f41cd9dde3cc40ac8ed880f3073426381cd02220d5403c83ad01ce08c4262962481cf012cafd4079839a03d4088846700f238c41aa811f010212bc260807b2a46204c64288111e36039c80b90431ba208fc675838f0ab6300482040e7858200ec0ae948101cd20466428355039a03d4040811100f6548c00c8811127a565404184c1095e119c03c8e3106ae0d0408f8be5178250cc6ab4be590260d5c1a082c1028a156c64a8d0717ca4a0c5bb8dd7209233ac6d283af2099341e409855b06ae25945bb8f1c992b156c64a815f16ee2f947944c958ab63b5c80c816116ed32161aa81cd0102044403d95230032204449e9595010612bc1ab80a508064a72628c1551d01311e389857519452f3e0aa815f1fc11d363a68c469797101c201838f072215820e6c12d03992efe756917a92cb057c0aa8ed091a7488411e8efe8e9b1d34287850b1a291d36685850d1a0d0736191807b0102))) (q (ReplayFast.packedGroup 6 0xdc05986d50d161a3406981e7098a248496e84ff045637440ae8b8889ff1b546b68d8702be2e22115c6d502c22e220f3c6d701061342059c0790d2a01cc0f581f7006e020c10883af19d60814191835906820d5c1aa807901be01ec1db80f30d2a0b4c0f581f10d860ae475480d101661a3c2d48b93017e02c497893970ce21db2059cea901a20edc05f869b09fe05241db80b10166079c4e487090c362aac33841e783a21ec43808a93124214a43b781e70dea1d342f38baf1986321c13f822a8e9b14a45c588131e351bd66938c65186e32bc5f88d428a9743dc11f8f1484870f242d940f380f21b0c1aa83570646024402380a500e61014121924101e630b2121c35506ae011c052840500e6505404880790d860b4c7508be106460b4c1aa8357008e0294204834100e601e404884051d4207ac20380830102505405b8211075e01ec06f859706b2134424686d7022e11840a481a72642154c3848b931ab6090c5c5874d1712179c2ef8b9f1955090e88b910b22420fbc215898510d621a4428885b25320f42108c07b01be01e4361835506ae0d04191869505a607dc04180730422024405280bd080a101c1dd8ea1071e253c0a4811709a108460418323108224c434a82d30dea01ec06f807906aa0d5c1a08359170a0eb415580bb12ca090c108881508ce152a40ac529165e2712108c24312ca2e1405d82ab075a0c8c42089310d2a0b4c03c81eb0dea01ec361859706aa0d5c1a08359023e0ae45c38d911dce08440a8815f0b123bf47ab93b11b5a034440a4b87988e2e1c76e8f4702a214a47798467171a3cba5c3c577193d152e15c835700f201ec34a82d312622e144b28b870556020c1ac811f172e3b9c7718d6d0aee49b44088edf07ea152c3a64b9792ca2e1405d82ab075a020c191884112621a5416986f500f6037c03c859706aa0d5c1a08359023e0ae40a8815f138a2e5c936873f1ae12e5e79a8ef9171b010c1e98dad242a4a1a4e2c1eb0d860ae42ad89c51b0e3d4c6d680d11c822e4c9458708970f36147a58edd24da057c7a3424392ca2e14155827d06821a54191884103a201ec1ac8242902b248429442439e463c641218577102a353466f8b87199125965c280bb05560eb41a0869506462104041893105a601e40f586f500f6037c1ab83590572259436982110b122714294926d2425266601f899907a527160f586d30422156c6d680d1172e2e4c0d3875f2642520a4b2cb8501760aac1d683410d2a0c8c4208073010624c4169807903d61bd403d80df06ae0d644b2819f1782069c0a180d1138a2e4c5c68709095e512c409496583d62e646d6807f12c92e665cb855b01a611f42944b9781a2052427f89c517271b0c15c933504212e160398323108224c434a82d300f601e4361835706820d641dd82ff071e0e444b28b85129f11744a780d292cb07dc0f58145083a106c2ad840b0a5524d602180e492630c8c34a82d312621314257807903ee07ac37a807b01be1b0c1ab835900e6259420d8b831d42486c1ab82ab12692e0e1e384050a56122a4aac95712aa3a824b2c34106aa21040fb81eb05a61b0c1ab835905721174069894f077602ec4b28149034e4c845c182110b121a6c5c6875f23152e36601855697071b545c4496588ba13d4245494f871e54c4245493186461a54169807903ee01ec06f835506ae0d044988091014a02f40418073080a101c1dd84d11d420e3c5ec493186461a540e886f500f6037c03c835706b2210404184d10dae25941c783ad12622e0a20ec1f703d61b0c15c841c926314a44a7893122612e1603d80df0106134403c921b17051076750841d083603aa5c1c073017e57a44bf8d99081a129c2308ea092cb0d5c1dd8ceb04fa0aac102896517ba2e342f38bbc92cb0d5c5f7835706b214a45c1956504562e2c898469580f20c8c096924084230ae46758c6b043d03ae3848a8280f7020403d407f82a605746d9407b89820d541ab8359172608440c5832300f22e4c075924104220d541ac8e4109960d5c03f84b503ee1a5403d80df0682156c0a489b517e64a546ad932112ca520a409c1610c8b05748034211972601e436182110b590f860a9815d1fb9084603c84cb01be16244da40eb899603aa079c58d042103ae16980790d862e142c485b500f20c8c03f835906aa1b0c06f84c105a6271432283bb071a2e142c48391071e0bec07580f30572204c4b293990c6e4ddc2e983e10839271636a89b48c8b0d041ab80eb05720d641aa80790d86130416983ad096a27145e0809319d619145cc49c585a601e4361835506b216c4af9881386aa0d647208d6706ae01e426082d3172e01fc2058405138a204c5cccbd317092e5ea258ae30b612e4e096832300fe0a5c03d84c100f20d541ab834106b2490425a81f70d2a2e4c2ad8581182e4e5a5cac4050c6e16d25c9cd390af24a54155963e970b037c4da4695817a505405283bb179616020c5d44b15c501ee06f8357064601fc03d82970d2901ee1ab807b170a062c2658baa83170d5c06f85e7176101ee0c5807f01be0d541ab834106b20c8c03d4b879072487a5c1d5dd0d3e2f4203dc4cb17360eec1ba8391172601ec13f8b95170e2e645c186610c7a19d203dcb93220a2e0c5fa8bb5172a487c103883f103e098413180a70c7a02fc339807b1329) (q (ReplayFast.packedGroup 6 0x212423a8bc906ea20546628c3710ae34942ec8c4a86eb1b8435c8cd90d6634c41c7839519da336c1ba962e902b1b8435a8d1f0d6634c43418ced06ea167438e4683868a323223dc679198a1ae466c82b10d6a347c69886a916e2036c18782c9104a20ac3e5921910f2237c34185850966345c284847b102a167438f458596e21aa42338ac51592343c26986cf08aa04244538495287a158c2c2843309be49fc2a04683a4321ae466c830f05621a0c63481b31a4a345c2598d0f0d9e16bc05983d5040a173a350c10702162dc425d8d0e8cf30e3419589310d061ad433c8c4b051f0a3c1dd46799a3e1764695939b1a490dd619784cd119a345c3c08d3084af02c405f41119a5e095c66c8111118a20e46768d1706ea34c40dd8bc90696336c1bb921c86eb0d941ba411199da345c08881bd16e1044667683171a2e1e0c3508c4b0222322c2f18d1f062e1b7c33c869f0bba34ac6988d25069a391466d91bd19891a8667683170f06507468680f5296e1a8468f42579a5e345c6768783288e33b468b825706eb06ec5e4425791a2212c69781bd16e21e0c18b8257190206d41d588a1198a30541ba8cdb021e323a12bcd2f062e1a944639255058e07440de8b7104fa02046258c7f03a634ac68f8c8b0c46028412b4c8f828202c40cf4111a83a178c6868d1f03ea0442646d21f19b532260bc80b7033d32061bc83aa98ff178c6974c7d854a312a63dd4ab0c6531e635a8d7c98eb13bc2954c73a80e0272638c555226e209261fd2c507d51c0635b89308cdf1b3c1748883092d01ae03580b48aab0c3ca6e455381ba03644824551a3c65372051c2ab0f32028c12a867681470e44155879907760bbc05180bf0aa2561c1398d988aa3194c6bb40a386b60d0c3cc839105560eec17892530aa6155469a8c9d006615444ff80a3017d15562a9865307220aac3cc83bb24a60c9c17891eb06ba0d6c1a183550aaa1da42a8854d18f230fc3808c708c9719bc0ae864a98e319344ff852b0066008407c8c7112be177449b4c718ab609547388c4f979e408c0a89086987f0e443cc82ab06b647ac1dd82f10aa615543b4854d0aa2494c1958c3f13fe249c4b381b9163130fe3cc82ab0e01192e0a88eee8aab1944325875f187e068a2a9c39105561e641dd832b23d60d741ad83552b0e1d9ca0c85550aa2154c34080330042313a61fca930e0318a433b45558e021c0c1c882ab0f320eec92995870aaa30fa634c6cd18d131be155832b139131a610580b298cf2324a234c65820e51a2627c0f917061352623c5e3164930fe20f86290ce530ee2558c42986f1b5410d83069867196410d865e986316442e783c9006d30be2188db508a130b639a84210cd609246f086371c8216ac945847d26ad30ae11d8f1497b343dc12e911091a7234c7218f1e91a7390c4694bd397b22f4a4e6c4d3139a1362614c5ff084211249ee8a83168a0792037d45300dd215e1078856984b09443194c2387da4a3a0c5c7410315305e128920083172b8c5c2818a98170b4c00f8ba6981310c4af14c079a9635343bf8cee8b8f0fdc2e3948498070fc49f14bffa75e52425fdc42d0ad62fe69d7945c8d1b119c3464bf78fbe17cc418801123e12fd611291ba97e71b5c36a83e297e3058c0ab906a97c308ec6ff4bdf9aa635543bf8cf497bb03741644bd997b231f43b88c7a97b31de43ba8cb497a732e463f877f196d2f463a0818a9797576407d4bc782e2524a5e2c59729fd2ef620b840504aa2ed65cf863697632e7c12a8be6975f53c45d5c00114e12ea65cf825117cd2e9e1288cf8974b0fc49474ba3899a0222397c7230e5e2a0a5cfc72b0e7a2a0a5cdc4230149161635386ed0b0a19f2573c43101564d7c4ea451190aa214c8fe886d15ce1442446c471077e144c444888d1062214c2f8924915b52e66000920c8c270efc3094b9789f6051a535c56509be29aa5c9c5f3269d2e363ea95849717150412c87450cbd29c61f98a7097134cac9af88c2916f02c445b4a9787de213c42993b910da158c37e47f9952e1fe456d4051819601440ba82d3090204025c3cb8717ee1dec5ee4b878ef21e0c5ef4b8588324ab497745c98c3a21aa2bdc57b275101c603885c907cd2b5e56b844a96470fd45914b2f8b2e4982555c5ff0cce37ba545c3f129ad27162b8845292cb1cac34d4955888a1994545494f85620dec8f188e8834b1a8c6ac81a50dbd24c6195831892430e4458b489f8d46115444f48578732215a474c6ab058d219e22a80db08f1205633c867b08ed1db629d83891ab2532c44188e8864b1ae419282d88237046c9fe410d821a01e23a6c10902451c6e084845501b6125492881228deb1aa4164882b0f9621e446f84770cf61c6a34ad3b3125a18da347c2d301fd1a362cb89988d1717cc21e88668c37214493144ff9b0600e473e4335898612f43dd422b8fae214ca024211987e2c443ba877f0f02354a0fbc7710ee6332a0f5c33527ca1c6a0f3c01b1c6d03ce2ed8b2c81bf154c1ce81190ed21a4425340b3870a041c543407b8cba1d9a03cc07b01be01e41ab834106b208441db80f30d2a01cc0f3921b0165079e0f882d30ede1b0c0198405082a20845c1814b0ab625544a8896712d6251449b95dd2502142464740b380e61a54169807903ee07ac0f880f300f6037c361835706b2) (ReplayFast.packedGroup 6 0x338e3ba8a9c99c326fc3bf89de99bb2cec3bf8a9499b72cfc66ccb550bba278a669c9c319672afc655c5dd1569323e5408abf0efe2b0a601c1e7152d2ef65a88b470ef22a625a9c5750aee45ba56bcb4b168e1dfc54c4ac9962a2d2c3be8b46937b1be45a88779168d26165a8877516950f3e1e283cf223d20ce2158b52879f44a421589bd003620cc20b8405004200cc56b8f391b220fbc1e78f57177a15cc9d68ee710d621a40968c0314f21fec42887df1dfa2b2411a84e31d9e144c28a827b08ce1c2c31c868f0b2e3c4402283d0879f44a44de8ad71e720fbc21580332bde3b9c1e7886b13090f3e4de8f390086364400d8405079200cc3fd8851079e119cb068cd91eba2c1c77e4ad78066323caf7912915ae56dc647808b0856006c7588c032b1e428a56bcc8f225210ac00d8021006639e4655812d18064234af7917f0ae6138c659803d219e1a3c23383f315ad32ce04c87d52645323e89483f32252323c8158cab2889323e89495b707de00fc045842b0036105420283c9078e4e945a98467029e05748238ddf1965300e0108033025a059c61a929315052da6193884090672da44de88331eae0f147a29113004200cc6018bbd19a63b9a601c46722262da44de88331eae0f147a28d911b1e3d3c5de85731dce4eb4243886b150629e461a8efd15924d825decb5f1e9d20ce4de8b6910663b3c7a783c51e8a444c13d825128623c42419c3c5137a2da47a291131e9e0fbc5de81751dce010c6c88d8f080a0f24019805910664c4c1e78f5d08ce58325dec3c9078e26f45b48d911b1e1cb420a84050a5614b41e28f4522262ef477e84bd090a3d3c77383ef02a225325dec3c9078e26f45b48d911b1e1cb420a84050a5a105c2068c8e96d31054202803316d2300c23395bd16d2300c2338cdd177a444c67083ef19b64692670d11316d2300c2338cdd177a08e474795a099bb105401080332c12059c1a4810099b310141e483c70e5a4c7a5b4cb69177a08e4889940f0faa21ac16d909e9807444c11c8c0296d32da4889823908ce300e6018bbc96d3054c5de911319b233746708bbd16d208e4889940f0faa21ac20a840519c60d9c29285630dfa336411c9113281e1f4c8ee8405079200cc7528ea3207e2c1cb0691aa99c71054202852d0e8209ea670cbbd0472444ca0787d510d60b6c8d24cdd937a140cadb817912a2336e238903e99b300840198cd3825a2f2a665d58b15a72b4c0d99210991f2a4c47f4b69977a08e4889940f0fae214c6478b6904a2498c7c94b69991e08e4889940f0fae214c5b48fd8991f08e4889940f0fa61f7c01f92b1265605ec8398415191d2ec65d88993037a260a655c9bd1e7239e473b840502c2054c0ae8ccb22fe42348158a831956122498f4ccb937a3ce420b8405081a053c0a98a932119331e3e289be998b084c2e94cc387ea45b265dc6bf03fd26f64de91289973176455a4cb782fe2e224dec9bd017a44125d8c1b303622a324ded113137a09f45d88676945f1b5417f83030da628ba5dec3c5223d2ec600d8021078a36ec4e8962d02d62ef45d88597197232dc05b8fc6997310ac1f7898529fe010c8238feb016e36d47ba4bbd99723a424dec01b00420f144de8dbb177a27447488e7919733ac45af8dde937b32e455d827d222604fc042808313b6248c65d80a1140a0a1413f8a99137a28a265dc405004200cc0528963035606dc4cf8a9906860bc45e04cb99972444a617c573185d32e61e283ef223d32de218817702d6465c84a8cb59b6a525a659c72d0a5932c621b808b16a532be4359422976b243c4c581b115092a5e20b8405049a2ed2419c3c51e8a10542068833152e3d72655c3c9078e39dc73c872c99371aec2d64c978b82257a15fc013001e47743ef82be934b111c04984f9279524fe084831d127e1b7a178c2f11349324e7798edd02b23d1a648c09509ea58f2647c033028e0d3c0a64c8d8fc221441e94c8ba95618ea5f8c48508423f94a6292fe857f05fc94f40d1857e0344a3a4137885a04da3e4cbf10f92408a640cd870a3235b263fc161254d31f661989470cb1305636a8c1498db13dca3a4c6989f251d2625d47511fe4ada61bc6d109a1305636889b4979312dc2324b7185f6173c4174ac99eae055477e475d87924f022e6c2fb0eba1732562c067043a173a47ad1df141d0b9e29988e12432532c17393ee8aab036c2aa4877864e0a9c4e448578d6a16b2424ca310efe28b2422d53d00620b4240ac77f0ef231b223cc4550e9a21dc23c46a18d3e1df436f428f871a0a3a341c7a1126119e61ba8d7d1a5516161ca847b82820cfa1bac6b71a1a1acc37083750b0a11ec67645858d7233641ba8b71061e1adc68680db05621ad468f86b31a6206c4691882510561f2c90c88790b0a12cc68b85090f021bd21bac4cd1a2e0dd460a8679036a33b233cc6b71a1a1ae466c8375182a1acc69886e1099a345c28484bb1a1e1a7435093f501ba2f2447a887f107619e43418cc486eb1b8437186b51a3e1ae466c86b71a1a1acc698869d06ea2054676838f077621141868c7c908b21145ee8c8b06b62f2240ac6b71a1a0dd43598d310d72336435a8d1f061623a40eb808118950dd608784bb1a1e11543598d31099a345c28486e30d6a347c35c8cd90d3a1a1c368882510561f2c41c887911be)))) (q (q (ReplayFast.packedGroup 6 0x2c626b2c3c9078a193c82941d5abfe074c0ea8a489ac735845ae877b163935863c087751641357e3c0878316a91b6e36d8b550f062c726aec417080a0f2431b863104a234326adc4bd15b935665ac877516a9355e05a8bd899a70f3c36d877f0eea50645ac4bd997b23e5a5e0c9db064e2a62416c77d15191b6e3bf878116310dd6493877f1211076e3849475175101ee5e083c9078a01ec0ed83750db6189c30f8d3f19a620b42f185e11aa72ad43e289c29a7f0f2401a8021078a2cec5968a090b961f1432789df03fa28b40ea827f217120b60ed86db00f62f041e483c519a6178c4168d3f1a8719342e54d3f810a275a416c61f0c4e079c1e78d310ef2331c41689d71a7e525433a4d3f864e00d40108359040237f2698c3c9078a2d0c3e289e6998f0f241e28cc71529334e30f81e7164a20b636a8b9e8db70dd40ed807b17820f3c1e483c5105a1b6c2e585cf0c9a334c69885e316621dc459a4d3185f60bbc1e78b5516b21dd41dd8a9c9a1317942f38b2c99a70f141e48bc100f6076c1ba882d0db6172c32786230b9e19341e78cd31a4e34c45e94cd385f60bbc1dd46db879e2cec66e8b3f0dba1b6c2f387710efa2ad45a18b0d0722132c25e84b1123e2b6457a84790776036c18f8a4c905b0dd40ed807b17820f3c4168b3b19ba2cfc4eb8771064e27245a1482d87920f1441685ca98070f241e28b250f8a274a416c3c9078a1f1432689df13c61dc44f3437583b62f041e783c9078a20b42e587c50b9e4e6c326922b05de0bec466831906ea0eec55089bf15222a942f28773150213245464375a452008401a81ff079e300c1ba8b3114620a0c85c81d714b10dd61e787810eea2c8459a84c90bca0dd2601c9e30eea279a416c6d103ce2e7c914807b149a0f3c59f86ab105a2d0c3b98b0d099a12fc259891f15b2334c57a482d80f62cfc0ed8bc1082e10144168a9518f2028c31c482da45229341e7802100661e0458684cd097e247c07f8ad901b60ea48084687882e0f2420683c516e1076e03d8bc107920f1459b87c50b9e0bbc17d868718c620b41dd8a9880f7076c6018d3f1a86076c6848c031a7e33b42dc8bc116522d1c54c832700f61e1c5cf407b879e105c202840d0c6e2d2c0f787712a3608dc5a882fb041e01ea684c417081a4f746844ced99da2d1a69fc68706562a62601c1db079e354c368922905d61a1c69f86e31806355459489db0c5a177c5a58abb0f02132458a4d558bb2276a6a9c1db105a350e2ea8b46905b20b45a34d3f865a1a1a416c39f079e0f1c36c877915ae2ca45a8862d0da61be4a87878728e90a3e36986f91505076e147882d03b62f9c43e8d3e9a832a742ea8a9083b709440ed48e9861623a20edc82d051e076c69fc08501e534ee20b840d1a1721dc19382970cc503ce68580f31561342e2eb8d0a83b72f04416828f082e10146a38639065a08dc17d8dfd07721adc340869d1a8e48a42dc83cf080a0084014840d00660f1433a94950ed24bfc0428d3d03b6292469f8bcb123634cc69d80df016934fe2668b531611076e2eb8a3d03b6242c2668b531559076e11c802100660f1408f80db17963fc480f90211a76076c2158dff016e3b6269ecaa70bae2b5269dc3c5061e036c80f90211ece11e4a304d3394922b5448d8af119a70c3c699482d851e20b43138cd30bb217742ef8b31165a2ac491484c314922b5418686ab096e133c5788d331235334e4e985d70baa270c4ef84c3245226dc4e389e3082a101401080330992133c29289cf179623ec28480db204520b614781e7178200d40108be703fa20b466989d30baa277c69cc6d1173d334e2ec85dd165a48a44668a490656074c5488285217120b64fe85d9135d0a3e31185b9051e343c675861f17820f2401080330cea20b42d9951b0d3a1b0c3608cd30bba347c52a8ae10106074c49380ff1a6b036c7f84cd38b720f3c4f189df19c226dc4e387710efa176c36e89e7139e334c1c887690a8e020c4e588fb1a67036c23c4d1f8bba177c55f482d8c4616e41478d0f19d6187c5e083cf105a525468f8ce11a4e34c613f90f69a3f54945e0831f1391338e2848956905b0a3c31195251a1e187c1e7865319c60d044164ce399c217745aa8ce316b120b60178029006638b420e428f8c3e188c2dc8417081a52ac68f882d0b5607c4698828f0cc534c61e483c7245a21dc1b5428f879e021469785db04662d545ac8775051e2a72672c3c5220d20b61e291071782347ca55861f0c4616e41e7882d22120fcc0428abf15861dfc43b8a80905b105c2068663105a37f405b832717a602146978ce507e630ac89d4d2f957e2b0c3b88aca9a5b0f1473185c11ce9349e4248a149a4b0f148a185c12271338667089e29a3f0f1488385c12221343e1e48035004218ec686c6b50b65342e2ea8abe9a130f141e485cb1cc639d42e08b36991700d40108c8a9a0f52ac0fc4cf5968e2cdc676c5dd13b5300e20283c9078e54942d992888d0f105c20288cd06321ad431842eb85d61a1c18c4bc1879e105c2068c03178239d433393dc97830f1473186d30da20c1436a8415081a00cc2e08b3b16861dc43bc8747167e2a54737834706be294c05d8bc099bb337459f4ce5878a43141f990c29807300c33380bb19c933ae5048a010bba26ba672c3c51f2e444488487fd220d) (q (ReplayFast.packedGroup 6 0x9dc3c6807b079e0f240108033078a240c2708c8b128a2cc452489d30f022c243e2851f099212cc59284cd15aa2ac4578891b01fe2af2645c5b116621dfc596490387921484721934b16121e0c59644e185aa09dc281878d00f60f3c2708b3114921dfc3c086ab16522cb4584851f09662b54578845508ea241443d81d50f9623a2270c07b0b610b5603d82d50b620ecc1e483c5152213844818aa1191626fc3e28d471a822a52645c3b31522240c550807b221e079c16a82770f1a0f241e3836719161cb40ea8e0c9abf1ddc5524903876601ec27082d504ee1e34887861113de05dc48142d589c21e3401a82d500420ecc548807b221e322c91b820099170d941b08aa10c2227ba457ca91079200d401083c503fe1f1445749bd90f211d2457c5d515290b5603d82d5048e19dc27042d58f1a09dc0b783b300f60f2445789bd05aa16b24decaa1079e00d4010836b03f252ac54e877123922a92457c3c9284109de3c683b3006a008413b88af15420d941b389bd0402499454c49bd876622bc550807b06ce27bc1b28a391c4a38b454848af876601ec1e788af0b622a445df8713221d22be45783cf00f61c2c1d98ad7153a1dc45528d43152a177467082310ced22be03d83c910ae01ec2709229006a008471f8943040113861d98a9884ef138413b460d87ae2cda270c3cf00f6443c389910a84ef1e3403d83cf006a008430684e106ca0d9c457827704021aec93289bd0e8509de03d8367079e00a42068c8b2c0228243c1877913f2284450291cd04ee02d43e34c8b80f60d9c64594391409322e854910f14f708f45e548af89c21e3403d8367006a0d94306802103f238946e89601115e00d401081f9136e38b44e948af850a075405e90b889c318343c683b300f60f3c6af8ad716aa443c6458a0d1b0e0a8c11c81d1006a00841b0834f049e38fc52c8a7b0b2e536c1bb8619104a22bc41c91fd075244f479285151ca213826c3cb5507920f140f787c51662175466e4a0d879e2d543bc8b5d07662b5c5068d351b0e2124140823121ed361e1cd8653052534d603d83c9006a00846c381fc99170f3c5aa877916ba01ec1d98ad713d619ce506867310920a04b008bcb817a43da4fec6c30b6919ce03d8653053219ca4f5c3cf07662b5c03d89058142240a306c78d0c1a24141b0829d14b227f44f583b8957b036c1eb901e93d701ec4a28b31004200cc35b8ae5157a24ac4f58bcb01b6167c8134abd87920f1426787c515862a6e2eb8b3e93fb296403d894516621abc4f181d7218e27f41e784cd0aea2c724fec3c7125627ac25686b709162c0406a8109157927ae495802100662b945e58d34928b0f244f5429d80f60f2442b8035004248a40ff8b4b053a363a482c035004224146459229040124163068a0d0f1a01ec1e48945120a27ae35a85b4928b0c940b89600920b18345988a0d1c5a2962306c78d00f600d401083c70d660d941b3894516a608043068b2914922c244fe8d47099a58044e9891b02e2074c2458ff101b62b52306c36506ce00d401086b316a608041e28da5148a29444f584cd221e351cb00860d120a26dc0b581d520aa430c86390c5036210ac54d4da586ca0d9c01a80210d662d4c1008e2d140a351c6d289ae9c5b07648544b53879216b24a2cb53079d1e361d9807b079e25247168e3112ce1e343c0877b12d625bc35986f90e851e3671889670f1a48a44a0478d92ae38c44b38e2d0766252403d8021078e00cc160830b1cee23cc07c8e7912d61acc24587430f1a254437f896f0d6226344a28887104939e61608e3112ce38b41d9894900f60f3c1e483c70e161dd44b7836d221e48b438986b72046036c4a84e779c6213344b34e319c5a0ecc4a483cf006a008401480330efe1e0c3bc896b12ae25bc4b191cd0df223c44998b91036223cc26585e1129938b61d98949079e0f241e38e2d1c62259c3bc896f1c8b1b4c71b4e4387920f1c3688e3783ce1cb2718c3b3129238b436883c9078e1e1c3964e2d879e1054202852b12d614b43bf84bf12cd380e5a38b510ee22d2a6fec777168d378620a86b7170536fe6df872c997700d401086bb1975377e1c695be9baf1014010829f014937465048db5935e178c4fe4db38a9a27da6d6c64b1ae3008401980f9098204026a1c3c9078a350a343c6b512610ece03d8029081a0ecc1ad835f1ae236b419383bb108219dc3434dad80f6366488786771aad36960ea90a89afb278c56185e5166135c615582a51b32443c6abca05165218445a543b380f610542028021006635c40528d7d1aae0aac1d982a51b32318c9148931119a1adc080852d1021318e6318b289b330f2401a80210b62361e2d682d503f1355e6b88029081a361c6c78d9107762104343c38f0d0e355c5144d9187920f1417783270b9e33d26c7c07b0ced361e914832b119a360e1b8838b077535f620280211ae2029403d893b0f920aac4b14d7180f635c459c89629ae301ec14f8033082a0d0c0a5835d06aa10140108d7116722d2c5288d7d01f2248c32580d729263fc481385b10b3e2ca26bec3cf099a47ac5a383910ee22d426b8c033082a0d0c0a5835d053e0d541e78405004214ac62780f90202131c8f583911add1f262a5910e839b1f240e64d6f9ade35c45908771163935c63bb877d16b935be5aa8b590ee6) (ReplayFast.packedGroup 6 0x40452c8ae501ba40022cdc59b04ee053c0ab84e1004200cc07c86af0e1b1054202852b097e14b2357c3cf04ee13840a783b300f60dcc408824b0752489a2cdc277029e1384010803301f224ac52c851d81ae4002270d22902ad0b565a587811629055e13b83b300f60f3c357878d0b36055c56b8b55221e1c3416a8857165a184459c8a0885ab1b6c019814f082a052c6d641578f1a09dc357859b14ee1474019814f082a052c1e782d5239a268c09a8deb051e055c35f84e08b371e3428e882d0b36241415c86bf051d20b63c683cf0efe14740198277029e1054357814b076601ec56b86db1a861c3466e85d51662215c6d6478d8a3a00cc13b814f082a1abc0a583b300f60f3c1e48a9d0f1a2b5c550910f1a861c4c3be8cdd151a35644c1839d0a9a1da434085ad1a811e361d98a9d0a3a079c14786bb1522178c2ea8cc68b3709dc0a78021006628344f5451d806609dc0a784150d5e052c1d983cf0b362a7454c8aa50ee22a84386878d0a3a26f40e6451d8766166c3c68a39153a0f3c552877115422a6c13b814f004200cc28e810110f51e361e783b30b362a643868a9d154a1dc45508a0d179d1c3613b814f00f610140108b390149166e1e78d070b361de40f3870d07920f1c39694210daa2cd42ea8b428e1b1c344de89048e1b00cc13b814f082a1abc0a58c8b141a07322cdc3cf1a0e0ecc54d803304ee053c20a86af029601ec202802103ce055c27083630b3635fa270c14f078e138435e8d710915055e13b814f079200841e3803302ae14743968a5502022b8406e8dc08d5f09dc0a783b300f60f3c0108033105a2a6c3578d070dfe0d34a0d8101120a2b8452a8b4701ba1e3438646af879e0ecc4168a9b04ee053c03d802100662a7454c8aa50ee22a8437f834d283628e40808a8510f603744788351115e2a4435789ee95372a6c58d482d87660f3c1e483c7245a357c6c386db153a20b45504d8784ee053c20a8405004200cc1a686bd0202149c1a880a5102135fe05281cc9abf09dc0a78d3523913566530814f082a101409a90870a5a06ac26089089a6b1054019814b1b66051a683cd590efe1de45ae4c8b829e1014010836301492f3e0198277029e10541a6814b0c95283603d8277029e0ecc1e7840500420d8c1698a0d014a58043bc89ee941b0ae435f828f080a00841b182d3014a580450849eb820212144dec277029e008401981010d7a0ecc03d83cf0e8635c437c8a9b1abe2a3243dc3cf076609dc0f3887b154a1ddc546851d150a03743c6487b8da621ea482c3cf07920f1c3bc89050d7a122c28e8a9b0da61be44a1c1e711fd241613b814f082a10140108033120a204405283510296313a482c27707920f1c3c68e4510932ba406e8a5c8f1b0f241e38dc11b7d055e1e7827707662a7416a851d15c2053c03d841507920f1c01982b9069a052c3c68157124e03646e0872c82af1afc15c814f080a0f241e3832305b21cb4a498ded1b82055c6bf478d829e166e202802106c60b4c052859a89c32b840a780210066295408080dd09c11c36570807b04ee053c01a802100661d0c47886bf165a295408080dd09c20d441008a090d5f07647f844e1a046053c20a803302962f3a16ac14f082a1014010803315362c6436986f903ce2a0c35e86bf0a4e04045708a550a160a7606e902284ef1abc14e84e103a20b5413b878d076601ec1e783c9120a16b434086bb15ae443c4a18a5516aa356438688e91c5620944248839118229dc1cb816f067d250e03d83cf053a0ecc48283c90b5a1aec56b82d509c21dfc59c8a0c920b1abc2708035004208043c6836709c20084357803503fe0a7410083b300f60f3c4a18ad690af0f24a7446af8f1a1abc27083611a691abe03d83cf053a1e3416a8365221e13840f881ed141a1dfc59686111411147e1e48856853b0a743c684e100f60f2401a802110ae38fa14ec4e1245219cc123807b0cee52ac16a83cf0f1a26f427092290ce60a743c081d104ee140c5288b1516521abc474851f096620ac56e8af910f2115423a4673806a0084683820089c309dc3c684e10ce605d4192467389c20b543c683b300f60f3c482877f0ef20d9456b83610ce62d72482c4e104ee1e3403d817706c2166eb008a0889c31e341d9807b079e13842cd8c8b15ae443c4f58b550c22241450449eb8b3613842cb8c8b0f1a09dc1e782d50db6147c36383b307920f1c3bf877916ba48b44f5836a9ac32c543c18b4699170f3c16a859b0f1a09dc2908a9b0da60f241e38e36957b178c4e74a9b95362c843bc8b1895371e0c3bd8b588b3726f42cd49f196a21dec58a49bd8da209dc481c3c9078e0bac396487b87920f1c396459b89c2165c2cd887b1afa21ec56183c9078a1f1454d487b84ee105420284c3099214922cdc4e105aa09dc3c683cf082a10142cd887b1206358429285d90bca350c2618ab4920701ec88784e10c221e342648903120a27c2481c5e509c121ee35387810a06294458a84b303ae147c57c88e915ba11544de882a8b37138435382d5079e1e0413b85030f1a166c5288b150966147c57c8add08aa11d443d87cb1a461334491459b89c21a9c16a83cf0f0209dc281878d00f6443c3868903136e273c158851f0966271c4e586cf08aa11d443a887b11721f2c2cd88e8920701eca1c44e185aa))) (q (ReplayFast.packedGroup 6 0x3743a287751022341c4c284c9097e0ef45618ae507962cc206ec0dd02ae2d541e7839f04ca323c1b685e719c10de656b8209040e33746b28d2686db2d541e78c8f07920f143e282d58bb63372132c0dd02ae2d541e7839f15ae2d746a18cdd0bba0214670415781ba055c1de8b4a82af0374598807b02ae2c742648ac3079612fc572415781ba037c56184cf037a24aa06fcb3100f60fb41e58ae50d6e0ee46be40dd879e1e0406e815701be09946b182d51c561a041dc83a684cb037c06e815700f612fc1b683790992359414e84b30736194c71594190ed61a0437487050a6213341dc83b304ca0dec28789c715b2243c56684e914c9143e1e589d3164a246c5788a6d09d30c4c104810907ae0acc33743b393862a9c558890b1552298c55a831304121aa408486cf08aa0acc1bb858286f30db403d832307650db61e783c9078e0f14a5586b5245613341de898515ba276c4918b37096648b435483130d9a082457c8a7302120acc1bb8a87104a2634083d22914a1037e06e8157079e01ec08380df097e0db41bc898509920ef414e437980f6105c20683c5283213241bc922b077a19721bcc3791576270c558864d19710de6191864d06f20f2c270c9d30bbe2c921bccd3d15b10db603d94ab09920a741b6868107710a765658b3507962ba206fc3cf0f0201ec1e483c51ac6287406f837915da1b3c14e94ab24520ee43e28b09148a1adc58682b106162b4410583cb155a133c48b810928b10a761e782d5074e358a083c0dd02ae0f3c3c081071ac60b5450e8993053a0e9e1d38b09077b0dd427043a7939e350c2ec8b0c853b0de41e7878100f60f241e294ab24520ee43e28b09148a1adc58682b106162b44366820b07962ab426784e9122d041e06e815700f60f241e283bd09920e9c11c84e117ce12fc14e92290f8a133428786112bfa285c4c38ab5147a242c366820b06160764083894e8a1f2b545108997164a292448d83790d9a082c158830b09d3348c08391e2853b037414e815689c352ac68743bd82ae267c26681b112450ece2648aba874f03740ab807b006a0084014803309920e9c49d894d06ea2e441e584bf12a10e9e06e81570052103405a829d29561f1c15480a117ce19da1bac6230a3d0a762648293804200a45d14265932e0f2c4c5426187920f146a94157879e1dfc1cf8029081a259c56b86db1a0e055c4d1829d04c229dc38289f7072e38ac2a387671a4e02d457e864d02163374105826514120a8c05080be84cb0e7c68383970e0a2b5c3bf833f069605ac52a830b129e074c3e38ce084c3055c1e7839f0efe1bc41328375074e0f3c1d986db073e341c14e8261079e0e7c56b82990ce909861d982b313460dec1cf8ad7079210341e28d270526282414088c1107a20fc40f8261040a082c2e98cdc84c31f440c182608767268c1bd8d07073e2b5c206863d0c9a194c66e8d2704160a4c5048281118251c4131429385460284af4426585660e7c1e7877f0db6341c14e815713460dec56b8315020e09943e882930c9a194c66e820b1a4d0a4e10283cf15ae0f241e285d319ba082c1048d2719c20e6c149429d879e2b5c1e483c50d9a1b3c66e8afd0c9a174c2a382fb0ed509961e7877f02ae268c1bd883d2439055e1e78d070db60e7c56b877f078a0e746698db30a9a037c68c863d0ca629dc57e8cdd1166349c65e82b30de2082c0ab83cf073e2b5c36d8d070a9a0e7468c8cdd04160ecc0878133034e26c4053883f0102207c670828304c9055e493831502121f3441d921e81bb03740a780210066055c14e922929a90a7614e815687670e749c1436d873a2a3a0abc14f004200cc93540dd829e0f3c3c0877f073e01ec20a8405077a0f1406e815715ae1b6c68388ef1a6a0a742968ae10a1e1aa46a18dcd205e373c66e83f10b7a323c81b84b1085613a457e935d0dda4b5214ec3cf0efe0a7436d432396520f2c56e415781ba01ec1e2815709920c8c175c3f107ea40b20abc2eb2452053c3868157079e1e041cf8bd706da1b4403d83cf07920f1c6b1922d0d6a2c242ce85a320862ea47fb4323879e1e0455684cd036e242a06ec0dd2452053c1e7877f073e01ec36d8d071a6a0ecc2708ae101b20dd419186c3165a0f2c2658c8e86470c8c0a7840505b2524c2ad44e1878e1b1424543b3829e0f3c36d8415080a14b414ec4c1036e249a06ec14f079e1e0414e815704ee133452280dd15a10a763bf839f0db6295406b80dd06ea130457042778aa6290406b890e82af12fc6f0407b879e01ec1d98277029e055c14e84e10b361d0c3868811221e14745ae8713204612fc424451d879e1d0c41682770b3613843ba8a5910f61474495487b82ae0f3c14e874307661334408482d84ee053c0ab87430b361c3427083b300f60f3c5508a39221e1c4c81180d701ba24242638a849023358c5528aa10ee62a323c6c9f115311d0e3a181570da2240a3a1c1570d66166c13b814f00f6105c202840d0e862a4c627459b89c2055c13b814f004200cc2cd429d82ae48a40ab8277029e0084019829d0b375354080429d87661e342cd8a391542055c13b814f07920f1c386836d245a1adc542850f05391e360ab86b30d5f0bac147459b82ae09dc0a78415080a008401984e10b36131c29681010d5e09dc0a7802109c200cc0ab859b098e) (q (ReplayFast.packedGroup 6 0x20ac90c8879097a2b7422a80db114e11dc298870f17ca0b2c34085ad16510ca62aa8d5a8647055c06f810716a20e446c883ba85d3041c5a341d9820e07641748b46861b0e44382833f068a34d2174c1d915760ba42f389da85d3055c55d82a502ae037c5a8839101ba0eec2f38bc083b3041c0ab80df079e0f241e281d910ee1f145ac8d2f0bb62d0a0ecc10703b2350c17489df13860c262ed89d685d3350c6598d430bce177c59d42a18a9a160214ec9c905de0e44a1641d9820e037c1e78b591a5e179c4f34107820e132414e41d583aa274c4db81d9135d0a7608384bf02ae037c03d83c505420db433c829d15d22974a55922b096613344f38b43160a24bc18683b88543055c083832b16ee0a94149410782ae1c0415081071576055c19580df16a22ddc36881e7152e105420280350a4a0ba44a28247295650ec33986b5082a0f241e38033245a0d5c0a58dd70ab6258a174c32300f5041e26784c30542041c1508b150d562b7449185090aaa036c4158879096e50f457c42a182ae037c1e78415080a0084206803305420ba41608c6f164219e426784c3125e12dc2928ae901fe036c2ab85090ade4102174c15706560ba406f922914b90a860ab832b07da0a8448c83bd03ce1b440ab80df00f6105c20a829d14ba1adc1d342e99232055a150c3ed02ae0ef406f807b0542119c1e5829d10ee350c27042a182ae037c49882c107da0ef4195807b006a00841e286b7053a272443b82a103fe271c0ea8dda85ab081c1048a2482af037c06e8aa505aa2a641de8d4315222a542eb80dd05aa0f3c0ab8a8d15320c24484832914721054202802100662a042618a850a4a03fc28480db0aee40da0abc2d501ba2a6425f8a8502ae01ea16ac0dd153a0f3c06f8aa5065228e43558ad706221df454682e906f20b546474379896216045448503099612f44848a8501b62634a1e887910550ba606e83cf153a1df4546832914720c4435582b101be2a9429885470a9a2a244c1810b05d22984378838312120de46478497114e0eca24bc0dd153a0c4443f9255131a0ece25e8a8486f3037454e82b106220ba4530810b0d920f3c1d9888528d20de42ed8cc68767042c03d83f1092d0ba608580dd153a1b241e78ad701be2a941e483c70e0a48b49868e2b0c9a349c66e838504160ba444185d5114e2a443608a848707037406f8aa5079e2a743be8a8d0a8e2a242a68983021614c41948a3906221b2456b82b109822a14453887f110a227ca348d430b7e3372194d22901ba0f3c56b80df154a0ca43618d431a823372194c6d305722a0c56b8a9d1a8633746a0951b03e2177467042d59a860b52184c3bd152201ec2638a850796133c5404297878e1adc24541db83de16c209ac39111f9037e06e83cf0e8a037c6b78e0303b61dc454e83b3079e1dc415586eb026a0e2c52a86ab080a00d4010803307760d0c1a2832706522824052896713be07e449380f909d2074c06b87cb1fde3b4c46f8161047e1c7a09ac3cf0ee2295437586cb082a0f2401983c514ee0e0c155830906b6259c0a5854913be0c9c3e28d3b052e0eec59d8a2d071e19044d1813520e1152617886ab05620c342a98a2d040e15241dd838f13460cdc41e88290fa206ac5ee810b124e2b842578afc8a930ac41768329124e035ca6e8825016615245434553861a0ac41c68d65052e2cec1948209124e035ca6e882510722a1c19b85498212268c57e854903450c261e7877114ee0aac1788a5507061aac15886eb0d960f1c1e28a090aa628b41c68d65052e2cec1778309064e0ca4274827313be249c412863d041223843a98a870a6204242538afc8aa70f3c3b88a0914ee0aac52a83830d561bac20a83c900660f1490f883d107620a447284e907760e3c4d1814d0a3a1f1469d8b3b0c821d4c0c090708a3b282452a80350042277c0fc850f84fe2702274c309064e0b1c0e989de8767037c06e83cf03b61dc454e87451c060d5c18f83cf0ee2259c15583bb05e20e3c03c89a30356249a153c341083903ae20b841505fe0e2c07541db81ba2a841e780df0e8a380c15383b303b50a9e2748b3f01be33620edc0dd15420f3c06f87451c06079c20b8415078e0c9c15382370cee0eec17f838b03b513a606f80dd15420f3c3a28e0307920f142e783b385f60bbc923437b93c609962f18b3081bf1d1413280df06db0ae41d940df879e037c1b684bf15ba01ec1e28a51096613242668af91576248c191830f24560ee459b436d96961dcc58a40df8e8a0f3c20a840500421034019836d01be133c26484c3125612dc58e922915ca1494580855714b203fc29980db0aea410206fc3bd06da037c561436d877a079c1328745079e1dcc1b68b09076613341de8a49099212fc56a891b061e2ac42598af106f6300c1dcc3d70e350dee0108029044202221b6c6eb079e1dcc365807b0d4e0dec26784c90986245c25b922915a22bb41b68a4486f70f3c3b9826506f60ee4274870115a113a625f83c9078a17944e387c50bae2b621dccaad097e2a9a1bdc6eb079e1dcc365807b07960dec55643b38da2105c20a86b9074f2a0c1a0870886f701ec1e586a7099a48a4259890b147a2aa41b6c45505970ac42d1859927e20b2a132c74501ba01ec1e78811097e2a645428157877a132454883cb1501037603d83cf073e) (ReplayFast.packedGroup 6 0x1bac8e98aa7037a131c4854087a99a021c2988533130e046455440f5852603d4089838907221e3c8f581e7051e1af435984da871303d41498aad15962aec3d283cf0eee0ee455f42df880a00841af835d0e6e098605294bc82270aac55d40f59586028c07a8799157503d656180a3052603d44e1826102262ad2130c2611586028c16f8acb155a2aa42998ac30dd6028c3b78abf0f620c6c6b286a1142e23141c395b084c32b0c56586eb01461dbc5568261156a0b7c55f87b1063635943508a17118a0e1c4708751010e14c408c898685bf1eac3e642619586028c089cd1f0f562aea07acac315961bac051876f05262ab411083271576079c3d58261157e1a7c07a8113118a23842c18087142e1c844c34113a88e16fc51e890b022601e207acabf0d3e028c3b78aa90a660e2447388c911021a84a2385bf05be03cc51e890b27de52dc07a8aa687131bac051876f0b060e24a248a17130e18f413c429385262aea1d5c1ef0c6d0e261c4853b29950a4e46f89c305262afc18d88b30ede1ebc3d1879715022b0c565837d0d3e1b7c468884b25e62ac446083aa9167237c4e18293157e028c56188b30bc62ac246fc8df157e1ea46a380a31585237e11082610db21d3c0518ac3116603ca3a7c22104c21dbc3d787a30f2e2a045618acb062e1a7c375837d0dbe231447094cd0e9e160c31e8a1704f2261c29d8aa9096a06c448548c191662b0c05187af15020a0c50b8d65195522de30492129167079c20287a30d76187c2da83cf051e2b2c3bc8a8105560d7ca4994bc915f2a746a08a910bc6331a44fc3c911f1220e15c86bf0d3521fe36895f090f703c443cd4470dbe1a8c5204849941228444f9897713ea20fe18b81a49077234c6e845b58792187c2da48399ac22a62419c6d10da62a6a416ca890a662a923c0c78113cd20a66fe8b14903f1acc14740f181e21af440f48258d7a0a3a40fc3c70a46122a408ca5503ae2cb23e8c3c9078e33d463186d50f9a1aec92147cd87920f1438785ca8c832d443208b368f031e0429b89728f972cb42ee8b248bab273c2ec8b08858f26fc4f189df0b8e0c5c2ea86df13a6231c2d8885724aa074416389b68f0314c4299811913951dce5188d65167d1d9e8a285c122a91d4e4ef85d513a51c360fa870c8e8700fc94646118d4a184238dc35b0e27105c20286371b311c3e20b8021005e00a42068033078a30cc61886588e1b0f244fe470187920f1c15c96208cdf242451c8a9d151219bc54246f58da21b4c3d946db968e2be44918a510cde2b72362cb47166e17545944683a0f245547d49151031a25e433cd0fb04ba3e6a339c3c9078a3312337c0db127d1846188942f288d177e051876f16322b8452a850906161bd208cc3c7078a046425345c787921a7434f86a70b5a2cb22dfc31d0dbd166e18e8315153916668b583f322e916360798c03156a178459d45838c824e522aac0dd078e0f1408c84a70afa556206ec0dd01462a8206fc0a301be2d722a9c417080a0f242a486b503de2e7229ac535160915361bb83aa8a930f24686437f89e20dfa2a3c08b106503ae1c880ea857f054c15f42e78ee60b9a28ec299116d0c3e187898c8a1f109457744e98bae470a272c03f07a1021e3b9808689c311042e3449786562dda23bc5792ae90f2e026953684f30a4413c43b98d661a0a038c44100e1028e38580a28767054c99c43a7aab65262081c43702050e0e278951886ff1a4450343798812480a194c15f17f90c8e217960485970fd44f6429d8b1a57aa0ecc43909c9055e20c8e56822b028c06e8aa105562d2a083c3c9078a1f12051c157079e041c08a8ac9055600d4051802102ae0f3c0838115159235bc43b89c9063e07e41778391285a0a7432681d913be28245168a55163209fc0e9857721750a761e78107022a35bc564815707222724177942d063e028c43b83c9078a174c18681d98efa273c2ee8b0c8147055c1e78107022a35bc0518ac8826b052c2ad411583b2132c0ab80df026a045449782cb068a0a72165c0df02ae04d408a892f03b229f41c081ab12de0d5c52e892f18e212f406d8ae8853b06ac4b74115822a055c0518157022a041c155829d13920c7c43b82cb061b147451642cb82ae041c0ec8115055600d414e830d13920c7c010887703f212f46a182a119d60b2c2ee8a248597008401980ff0596177452642cb84fe074c2ee8fef123e036c56c42a191f626ec4d989b7138e0dfc06d8c70826b04540ab813505960aac69a835710ee0a741ad816f05420aca165c13503b204540ab80df00f626ac155838f05d22eec01082cb2c5a02fa174c13f032e57b42c04135822a055c06f807b004200cc09a89ab071e0aac17883bb033e068c09f82cb063e58b44b780f90af2156a165c0df02ae0eec19389e705de041c5ac8417080a0f141ad8639128e17745a14135822a055c09a82ab07220d5c43b82f1053a0d6c9b982b3806a00840fc897312ee25e4287897c826b055c08a81350556272418f80a306e104560ec815701be2d4425882e90d922be4191827d059629441a0835714e6258c15984cb12460c7408481ab133e50642a6863d022a029c13582a51452276c103920e8597076416584cb12450b2e17481d9079e037c5a884b115f20c8c369807b03ce055c54b869f0d920f240848329104a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x79c0eb80f507da1c2c01983cf1536020c155835901f20b640ea8705173e15dc104433783ce34e2187c1d701ea0c3c19b83cf07721e3219bc6d103ce1cba187c1d701ea14ec39b83ce85b31dbc29d87410ced075e0eb888309920d8c0eb8033061e220c2658021097a03ec1ac80f506d22ef41e782d9080a029415c856307da1c2c20a83c9078e0d3439c873302960cdc2cb855b254e320219bc03500420cda16cc3590d7e0ae41e483c7064a0b645de82f311c90da601984cb004212f407d8359080a029435f82b9082a0f2401a83c70f46132444f83cf0f1e02140fe82d9069a0bcc0a5872d0ab50cde04281fc861f0d940eb430b8bc62cd2174c28504fe285215dca9d050a277a104cdb70a3238720ebc883010a0aec26580f5099212f425881e706be075c51c8a5d061629520ebc2b105d2231446388cf24aa1fd40eb820901b624bc493890906171de41e787a30fa10826574890f150a271c56685d30d960df42cd8109079e2a1c3d182090f9a2b620ebc1d70b36048c18581091599075e4978927121223ec3bc946b03ae0f3c288891a86171ac418742e9866e1ac4174859b01b60c2c3f9925505910ba6497892705d2242219bcae10ba6511a185c30b153a242454483110e990c2e5b583030e9a24bc174892686072c1457e82e98ef2511a15dc88309961e9c15d84bd12a225044a488f30d620c2c18780db10561fd43a684b112a50aee15d82e90e4e0f3a174c6a3110600cc01080f9097a09dc15d86ff0dd20ba43d3856301ea0f143bb83030992174c19b836920263f7c99f81551eca405c394813e86d30a8c1b44777a02a0da415183028d471e9c3bb827d11061e9c3d184c9079e0ea44ae88ae866f20ec54e8a3914c224243518337201e0c3a41dcb6b10761de40d8892e9077295453b86b10592403c19b430389922ef215dc883004200cc15d84cb01f212f4181827700363722181c033004203e44a8894111e6006c06d8dc885771e9c07a882506060f3c5de82bb11820da22e9cae915c21de4542430381ea1e8c38788250ba60c0c54186bb0f46220c0428c628ba70f241e285d30f4620942da88828a231aec1e487370b590aee1748511079e0aec1e483c7067e0bfc39945118576209417487a701ea220c1f6870b080a0f2401083c700521034019878f177a20ec151829905520294a92833f05fe0e545418b9f0e5a02d435e86bb11b204040ea8c931e121444769483b81ea0aec41287a7177a1dbc1748883080a008446080a50576209419f82ff010a2a0c5cf95250d7620ea174c4150066052c1a8841514fe0f241e382e90e66105401982e90f4629fc0a586ff104a220c36a85b5810a33d2174c4050042029420a8a7f0066052c37f8825028e05ec3d3856301ea220c1e78bbd11de16d417480be8b6b19fc1e282a92a4a16d40ea8e111c2e4cfc05d8d9a91df1e9c07a83cf082a29fc019814b0dfe20945de878f080a0084052814711060fb41e48035078e2a0c35e86bb020208045cf872d297a160415484cb032e075413b88d91da5209636886b315051e9e20a80330f4e0d1c0a547a7880a00843d3835d014a079c2b1888307da1c2c20b8825173e1d0417982ff077635c41558c810ab652d431a48258ac6220c1f6840500420294a5e82a52a4a20940ea80bb297a0f1446c8f071e0a3aec774817f267d239639983ce904b0f249a5478b947226dc1418a128a2311c492d85710a211c16adc8f068d5f006c70a40f58da61be4382888307da008401980850106079c541882501ea32ec07f86af0f1623040ea88df973e0f1413d8677017a23647868f051da64bf478348c18c4e2ce2357c883010a1abc0f380f518c51abe35987890d5d22ce20a840d0eae155a456c6d1082e101401a8021005e00a4019863703f21e441a5841c9143105c202840d1526156a443c2a3055219ac6cc4883810e21ee1e29506909705acb16477b86861dea0d2c9c713be272c4f389731872069241cc9c7150a0a0c50c4829810e207e2ed8b46854f00bc0148033054e54923d2c6bb113d1e3e4b789670ef225222f0c2f305fe0eea29dc82916a114de41c87b9079d03ce1e483c51a1203cc2c68c030f8a17844ef45358a6e2c8429a89aa8a6f14dc4c98533131d14de29b853b15d91dee1a280a48eef2a640db89228ea32a4448d81b712b51c161e483c71105176e1e483c50bce176c38289da8e4311c456d815f26391c163e28b368d431e6c0518391053e0d6c8f582f112d634d449581ab26e6269a2a6c4150d822e0a23dd32d115a54aa1c4c0a129790d4e0de8926852702840ea428f843e4bea07ac6bb051d021e1498aad01ea2a0455d8389010e2afc3c183cf06a61e2c5618a81157e0c5c3c18035004200a401981bb036a252c4c3839d0d422344425854d14c61c1423d435395022ab40438abf0f060f3c18b8035004200a401987b5037606f44a5890b06ca0d4c51e887b14c649bc4504087950214740438aca8a3b079c3c8881f01b90e2614980f5157603c45408aad022606d44c3808113860a0c1c44113955a044c54043898a3a285a078ca81155a2b2c3bd83cf010e2afc3da80f1022706f448540f1955a2b2c01a8021005200cc0898aa701e206ec4a54113862e1dec01a8021005200cca0e81bb118a252c1a9888714c5021e3bd83cf0f3a2b0c04388e51132) (ReplayFast.packedGroup 6 0xa4e44183ed01ea028c06e80df082a101496b8597082e00842068033078a1b443708b53099e12dc264829303ce14743328a830aae227416c80fb043e4a94549830d1e8e3b7c19bc04329fd0c3601f92a729fe536216cc0f501460a4c06e86e111062d4c042837511590b568d491b31fae4d0c852429381ea028c06e86e101ef35745a940df8792484c30486c101ea028c06e803500420f1c44184c5010a12f426187b50f76350c916862303f2037c07b848b0a060a4c07a80a301ba1dbc38e88dd11920a7c58c835315390a7e07a80a301ba1dbc34f85bf0dbe0c5c484429381ea336a06fc0f506de028e07a83c9006a008406f829f061a220c04280a30d82484c2d9862303f20d5ca1d854c81470c3416a80a3110602141f68799053e037c2338415006a008420684ab0aae0b640a7835726f607fc19b83691e920a4c86e4369866e00d418682d50146220c042802101be0b641ab81ff08ce0fb414f84150f3210341e284ab0aae0ee486a836908560ebc9d2848500863fe21dcc33701be119c16a80a3061a220c1f682d9029e4dec1ab829f082a1e6420684ab0aae02140ea9513069a02843328f5a866f0c3416a80a30f56220c04280df09561e6414f833685b30b54051830d0f56220c06f84ab053e02143cc82d9066f14d419b829f082a0b54051830d0f32103444180df078a12ac2ab82ab0792173c2e583010cca04fc64e42d9853e105407a84050a560b641d7c2d501460c34441829f082a1e6420680df0956155c89542d9853e0b54051830d0f56220c0428035004200a401982d90a1a259c5c883898bc624da1b4c2d501460c343d5888301be12ac26283ed0ede0a7c194857316322bb448b869f127d0c36441830d06ce037c1b480f506b6105c20283c90c6e484a1b4c0df053e220c26280f5004200cc1b486c10a9a03e420b83c906aa0b4c5ca436991060d9c186c4c301bd0b5606f80f505aa2d54261888285ab03d406f888305aa02144f1830d04ca02141e48035078e484c31186c10b6650ec245430d81be105414f80f5080a14ac1ab888305aa02144f183c90906178c59885ad0c4654942d942d581ea2d2a14fc0df097a220a06bc0d712cd04d64a8827711e6036c4a0411589aa37ec08c41059b320d9a06fc0df06d2020c44140df820a037c07a81150f36028c09a8b4a822b041406f80f5022a1e643ca8829053e1e543cc8367010a1c6a10fc21f15ca25ac2858b1c853f037c08281150f32258c06f8105022a1e543cc882901ea1054202852500660a7c2d894930ab6052c1a182b3810a366214fc0df020a04543ca879906cd087e5eb8ce312a1045607a83cf026a2b2408a8496826b0aac33b410581ea041420b840505560a7c31b410581be03d420b8405092e220c042810504aa04d431b410581be125c07a8105026b1e646a180a319b5041606f80f5082e105420286310c6e1a842928355082a0084019871b0686040409a896281bf03d406f81050f5a1ebc44180850f9a33d2082c883010603d420a838910fe037c3d882ab010a079c20b810515061c241a080f5082e101401a802106860ee40fc94bd048618e2082c0f501be10141c487b10556105c01081050d860d5c1aa80a50c7252f2082c0f5082a0e241e280df0f621b1c26a867f055602140f383c7081a0ed408294bd017e1994a41821f01620a862ae82fd094d087e01a8029081a02d410f92eb023104161da83af078a03d436384d50b2e19fc155808503ce0fb43b78415006a0084014840d016e0ee41de962d1b5e188c2d5816b290609d410f830d060e545c364810512520acc44e82a106360b5428c887929fe2344021804528d2184451a451984ea1a0c112851885430a844f14519878a438486892c31f150ef62d8824f1b310e2607a80df0dc20fb407a80df0f5602141b683890da2105c20a8d5d297a0ee438481e715050ee620280210ef50e2607a8417080a00d4010829f017a02ec31b851f0402355c0ea88d91e190da6010803314750d9e1e483c50d8a1f14631435d81b6184214cc933061e06cc47942098792326a0ebc1bd123d03d601a80210066220c1f680f503ae0a6410483cf15361e344198d47077a130c0f39229118207fc04181d501fe237a104c29903ae0824aad83c9078e079c39942098412220c1e4803500420f1c0f380850f4a0d9c1b28e3f0e660754704434d85460e2219bc2d90f020b7e3e585e30bb22cea16ccb09157a2c6214cc35f0411098604288828413075c07a820904c20a6429b83b703ae03d410482990a6e0b7c130429984c21e8410481d705322c540dd8a98853308244b142618412075c07a8883082a10140108033079e14ec3c686d10d660d740f38a830986133c052852701f622844b14209841203d420683c503ce0984359879d104a0c64336867705de0a6434442618412075c07a840500420b641e78a9b06ba0aac13042d983ce0f241e382d90e650c3e4ab8917036e2a3216cc20903ae03d4441867f113e0b6439c841503ae103452782ff060a1b5c10480f5080a00840198363069a02940a594bd034602ec29a8b7885b310542068a4f05fe0c1436b8085006a00841e281ff05b239c40d385351d323a1ca188e2085b300d4010808503fe0fb4a5e82a30176075446c8d7284131cdc19b8883061e02143138021006a187c0fe8405014a)) (q (ReplayFast.packedGroup 6 0x840148089080a06a4043807b082e0f2473281f5090e2a0c07a92130b661c8c1d54293804200cc1aa835b01f103d60438e65035207d42438a83004200a404482610ce603d459484ad09d10986043826100f507d60fa8021005202240d480871cca0a5c03d841707920f1c14985530d8215343dd848b06b62b8c9094293810e399414b8417080a18c41499172852f021c03d83c70d7a122c3928a828527021c8108e6500f610141e48d57052645bca96835b0f7612b408380f48527355c043807b0a06057c14b87bb06b6258a0fac08700f60f1c25f857f03ea122c132c6c101e507d6043807b0f0e06a42438a8303ea09863aa870e83eb12a425f8029244619cc0fa85db15f907d61eb85db167506a604383c51cc62aec1f98e6681eb183457c40df8f0e021e130808681bb10ac37e80a3a6aa0f72043c0df035221ec04380a30992318a051c0f5014603740d486f501be0f241e287bb0f6e1b840de85cf0b960bdc3aa8a82837b2ca46aa8b368353028c0fa8265035206e40de8948835303d405180dd03521ea413281f5023e0c3a132c0f5082e105405181a90a3a079c36880dd11061b8454187090f52103425b8557080a07d406f8bb10282068405d813f069e18e20fac0f5014603740d487a90a3a037c3b78883099e12dc261892b122e24bc48d8913121e1aa428482e70dd6235c2ce87168353037c4418085010607d405180df115e220c04281a9014603d406e87b51a86037c0de85d5161906a64418083010a037c0d481f5924e246c2f188fa8353220c07a808501be06a44f1826516a906a644184bd010a037c0d48ad515c2178c4e341a98146166c4418085078a020c07a80dd0f2e12f4258857f03ea05ec2b180df0ede105c2028035004206a454e8b2d16b22bf4149829f0e9a11c406d8a5506c218e40fe827b0b3a0a648c9429f8dd60df41e483c50fe21fcc470889926e2211c31e8a090b960a8c0508b3b04ae160c5164293836e259a0d4c0df014622bc44180850962037c0d489cb0bc62bc20d4c883010612f40d488c7036e226446292190d5203d405180dd010a037c3b78455021224fc24a80d508e20a4c1c487508527220c042808301ea028c06e8797097a12c42bf81f502f615f42b183ed01be1dbc20b8405006a0084149863903fa09ec0d08299254e05ac1a94299a82e167499f91a085270d34304871c83eb037c0fa829303620a620d4c0f5014603743b781a9053e2b9214cc0f5014603743b78a8515122a843b68aa48527265c4d185e312e507d607a80a301ba1dbc4878927121224bc489883f11ed06962278b99274904569ad905c81bf03d405180dd0ede0f2406f85490b66220c34e86c10d8604543dd84cb09621b6a08ac0df0a92220c1f683c90b661b0c360869d2a3616c42cb80f5014603743b7802100660f1444380850cca188ca41808301fe045444e836b06e6495c3da84b10cde16140d2884903ea0a14a7f8043008a3fba0fac0f5014603743b783c5034a212414290bb0ece074c52641158792037c2d986c301ea028c2d8862306e6037c2a4888307da165c0a792a701ea028c06e85b1079216cc36083c5010615f436180850f6a0454019802101fe188c3329483082a101496b888706d60ccc0fa8ceb192a0a647698edd2a263b920fac033004203fc20a840d078a02dc0b5829305aa51340fa844f008a21a47b093b91fe50b561e28f6b202a40b4961903c85270f1402181f505260b548d191892586453a16ac0a3053311c45da42939efa1fe47e441f5878a53fc217842b08623f1206fc0f5014603741e380df11060a4c0fa81e7110e0a642be808310fe1ed43ad875728ea19c20fac293110603d405180dd01be0f243dd84cb0962021438981f504a216b20fac1f501ea028c06e876f0d3a1b6a14cc883078a03d405180dd010a0a6416c80a11b321994a4185ab016e020c14983ed01be0f1444e8035004202840fc80f5014603744438415080a4b5c2cb83c9078e00cc67583690f6a135408a922d091a129c0a682fd05d20b541d791a31f9a463c02c89e8875f00d41e294ff089e0004021886910b60f6ca1d903285d30f1444e80a3006a0ba4a7f844f0002010c4348a710fbe50ec1e2901323e23da2174c6830cf20ba44d9436981ea028c06e8597005e00a401985630f2e0d2c0b8816b083a0da41d78e951b9656346fc43af878a0394000804314e237121b4ce9f126a377216cc88307da165c14c814f254e020c04280f501460374443829301be105420b803500420da4332862305b207e41d7879706961c221d7c0f5014603741e38029081a0f143da84d5022a129c17e80b5017d0da607a80a301ba221ca5e430d95c214245aa42d981ea028c06e81e70b2e0f1c1e2866528ea21fc6c28d8d1b02158c5d580e48533220c041808501ea028c06e888705260fb406f8415080a4b5c01a8021006603ec14c84b1061a0b64a5e862303f20ebc450870102c20da21d7c0f5014603743b789512bba254c4b388f308e224fa1b4cd6d2636362a186c0f50146037406f888307da0a4c44380830532158c019802101f6079c20a840525ae165c186949306a73d1c49a8ede861b165c04b803f254e52f407288a10b563a5454142998066008407d80f50146037420a840525ae1ed408a829905b31014a494299882a00cc0a3855b0531) (q (ReplayFast.packedGroup 6 0x3ac0418021010e021401a81b913be0d6c1aa829301ae07fc4088ff0837303ac042837b01d6020c043807b010a1dbc34f81b90dbe16fc18d88fa83730414043807b0f5e03cc0898d65004200cc01480eb005e0f1461880f50792172c04183010c7a350c0dc830b1a6106e646288e1010e01ec3b783c7078a1baca2493950a62287448084a70a6606e41ad8bac81e704140898021006600a4075802f078a30c407a8085010e443c03d83c90b9619a40a081d301e636d469f41d3810e443c0758085004208e411e80f32a4642a20a0c0eb07da021c01a83c5227244ec215844f10d621a43ea885b0a5e0f747d28001016e3c9450793851bfe404468e90b88227021c08280eb01ea0fb41e2811314020a8c0a09139227610ac227886910b614bc1ee8fa5000202dc88d8f24828303d459d8141167e1a7c082811301d602144eb831b0d92021c1f6807b0ede105420283c503a60e7c3d78799161a2d0c12b895f0a5614348b2916f1cd210ac227887110d2208c42d828907ba1b7c103838700b64cc212bc11306b628020e9c0f5028204140898a01054603ac04289d7152a0a0c51281d30ca619c20e9c0f5152a03ac043807b0f6a132c48f81b701d6132c48f8a010546257c05082570362266a0a0c10501ea2cec075808513ae1e94623411381d60214043910f006a008411c80f304f104160a08113020905060a081d283b702ec89c41d381d6020c042808700f61dbc1e48c630b62484c5a38a5112462b740e8835c82831c341b340f581ea021c0ed910e81eb074c07a85b901d60504042862319d5040607580210066040426280f884ef105c20286bd0d8218c209ac2770269035e52a80d7124d076e2dc80f503b6074c07587a5010e01ec443860901e60f24909885701060a642d6869d0b620744042876f058e17745aa8a9d14aa2b84493831311d206c406d92551346177c23c88c70aaa1e5c1814299810e01ec20a8405078a4b5c3048671082e10341cf87af0f32198c12c835b043e44f48b2916f0512295c46141db83a6182407a8a0503b633b214bc9e305062a82148c9e705062a92147c0eb07da021c1e2916b20523cdc8ba815d288903d607a81d284f307f4121c0872c0229ec85441d38b7203ac16f80850ea503d611c808700f6105c20a84050792090c11080f504f20a3c31b9401110e349415d87af16320a442d986c10d864d5c1868a5503a6431a148c417080a08e431b808700f61e64a008d2d054d0a3e12182210f4a33b213cc5dd04850996043873700f5090e075808700f61dbc1e480f50282079c04287a50cca278c4ef8d2d01061a7c47d85bf063a231c92a8899048616cc36086c3138e26dc06d94dc84871824043807b0ede0f1ca3a82098dd21c620a0cced0227021407540f5847203ce15980ea81e31b8454140eb81d6021c03d8141022603cc3d587a901e103ce07583c9078a03cc3e282210b1a1e9407980eb02822afc043807b0e9e050455f80f304420f241e287c50b1a03d451e831115861a7c0898acb0dd6021c03d876f0dbe231c44c80810e3222dc26d4113828203ac079808700f61e643cb80810225050613283f3010e339207ac6c303e2090a079c26501d6021c03d80290282082407983f32446144413c8d4301e909e610482790bce347c59d42798612277a07ac087078a01ec075820901e6221c89c901f0ede105420283c91aca520c31e86651b32215c90992d701ea4592104c0eb010e01ec3b783c513862afc68f85e3156a2ac46b28d432906285c565863d0cca0e1c1048857158628f49b88c6711cd0506075808700f61eac28e87a901e2021c03d80eb0f521eac28e879d0da209940f38417082a10140108029081a0f141f980890dc2488c09484c709762a0c96b85570e1245948b3821f0a6a05041ca8c8881eb057c07a89df136e279c4f189b3288e1bac46288e1272903d62f38967145a0d6c07a4265810e44220fac177104106a65ec91c48233277c51680f585062a72075cabb103e0a840758abb010e01ec20b8415004200a401986d10dc21b9426684b30f261e7c54187cd0e1e1c240448265052e083c13c8393247903ae07a808700f60a7c150829905aa1b8454181190eb203ac3db411987920f1407a829f081a0a8414c808700f60b543708a8304c2172c55d8265004200a40d482970eae0a3c26980890232154c0fa80b505222f645144291810e0f1414d8231017a355cb008cad22d10a3e01a802901020a3a0d4c0f5053e0a84043807b05aa1b845418261004200a40d492fb01120a4456041a9854203d414f808700f60b543708a8307920f1414c82610b960084014820f011235742d681a885b305e4050836a85ab207c55d42a19576021c1e28e6107e6399214fc6d7186d0a6655d82991506209435d80f285330f1c043807b07921cbc2068abb01ea10540108029078a1a0437c85ad0e1e1f340d484d30112099414b827905220a8214bc6411451099604383c50b3106a604081bc81eb2aec13283c5010e03d473081a90792008401484bf098203cc04486c1242607d45414265878a021c07a85db1cc206a403d9163168e1adc2568a831166459c2b68b1481eb0f241e280f5098e020413282610b9626d2132c1a9010e03d43c384c704ca2a0a07ac3f301e907d6043807b082e10141e487230c6e18c40f785b281eb) (ReplayFast.packedGroup 6 0x13d4082411987ea2712089d13f027e3eb2082c0c9009a4b9c0a3930b034e043c1a480f881f7041407d90ac820f0d8ca0f410582f605fcad640fb930242c42b680fa820303240b290ad020a0404a7c90ae820b05ec0c38b97216104062b980fba67e42a207bc059086e4b3c00292b081e305ec5378fed215210c407880431dfe011c6dd9463216503c6856803f01e242d41fa80fb29ae02ec8598f83084210c407b8239178a493207bc03f1bfd03c685680f101ee0fd485640fb807e025c85683f501f6234c13d95471f0503ee01f84210bfe03ec11c8b6d216e57243a08597254e03940a785630ad631d485840fb804210846ff9547085a3e0c85884ef03c903de01f8097085e4e046ff886b0472584446940f5a6be4742079d43520a200fc9b390af141e3fb406493a1029e4af2078d0a907ea02ec7c180f1215200fc21893eb10d61f5446c94ff2742165c0a795d481e302ec7c1843108ce03c407993a5215103ce1fa90a881e300fc85440eba6a60c8a06fca5f017d035e0108217043a00da051c021162e47843b440878b3e17ac461407b8856028c4614035a7ae251c4da403382a649646ca402f82a626e2014c43715be4cac8e2818516b500861e28021006a101420a8417010e01ec07580d70da200a434e802f03ce0214264879d0f222a0c38484c30a4a00cc28f83750a9219948c580f703f100ce014803316621ab4572403380521aa43538ad4805f00a434e80d70da203ac043807b0f0e2a0c0178b2916a61c8c2618b4b0d522b72017c02901ae03ac35684c315b900a606b808700f600a401787a10f3a2a62017c02901ae03ac043807b082e1014017803301e61eb43ca84c306da03c41ad863701bd03ce0148aa10066035c36880eb010e01ec20a840507920f1c1e284c309921b8425b8525150a2a343db8a8908aa142491686cf08ea45947358e6914c221d454186f1117209842de85cb152900ce06b80eb010e01ec20a8405081a13243d58791151a2a8426184b70a4a2a1441685570a1245e2017c0d7099e03aa014c0eb00520c4c18a808501ae03ac26788fa805300a4043807b01ae1e74019878901d61f34017403381ae1acc1328b528053035c36880eb010e01ec20b8415080a0f241e2802905721ae454180f309921e4438484c30a4a00cc88786650b9603d42a480f785a60d2ca49833d043e0a3c0e68c9722c903d620a84170572035c36886b915061c2420283490c7100ce06b80eb099e130c04286090a3e0d2406b8035004200cc0fe834b01f60c92079c0290572035c36886b915061ba41cf80eb010e01ec1e483c7099212dc3db88b304c248b407580d70986132425b80f30d9e0f241e285cb082a1014292808701ea45f48b58e732302123c2488569161a29a42e285bd134103d607580d70986132425b80f30d9e0f241e285cb082a101429284cf010e2cdc2e085bb0b86397c8b391650ad229a448b8ad106ee0424ab840f387920f142e58415080a14940438b01159a2bb457a850922ca17048be402981ae03ac01484b701e500a606b80290d6a03da014c0eb010a00a40de40f381d6035c264808700f6020c26180f1082e10543c881e70da21b845418709080a14942068557010a0d3ca9285491a6618e40ea910f177e090c86290c90aca27e2078c033004203fc20a84050a4a021c08c40df8052035c075808700f61b845a9802f810a06f2014c0d70da2021c03d83c9004200bc0148033078a1f3461885cb05ee1d5407840d781d6041408080f3010e01ec08387b309620f1407a8405082e035c31884bd01be1b54a41875515061a74265876f0e021b6a083c0f501ae021c03d83c9078a19942e5410581ea0404079808700f61eec6a187b481eb03cc07a80eb152a0414586808303ad041607a8b3b01e62a5418b8101167e1a7c06b8609010e01ec3b781070f2e2d0c36f86eb0209041e07a8b3b01e62a5418b8101167e1a7c06b8609010e01ec3b78417080a18c437a86df118e226408382090e01041e07a8b3b01e62a5418b808700f61dbc0808b3f0d3e03ac265891f09622bd436f88c71222293443384bd15b1040613280d681e7021c03d80f30e6e035a079c0eb010e01ec08987990b6a044c202841701ae021c03d87990c6203cc3cd86d301d610541e48021005e00a401983c5020e172c618875505ee2a0c13b85250e36087c0809023010604d2089c0eb0106035c043807b07920f1408985cb0cca1f32089c0d70c1203d4043807b0ede2cec59f8b43123e1a7c37585bf020b231c44c871881e7105c20283550c6d035e075808700f6105420283c9004200cc082808301e6035c3d2870d242603fc96b81130f5e0d6c08cc135043e408a089c10501d6044c06b85b103a20f2490980f30e1a1e9407a8085010e443c1e2807b0b9619a40a080830c7a350c6b2876f02321e2c41c94470c22231406d88e1125606e448040d7810e044c03d83c90daa079c1e3873301ea04140758085010e443c1e2811300f60f242e586690282035c0e982970ee5074e08c80f5020a03ac0428087221e0f14089807b0792172c33481410c7a350c6b2876f0b8e074c47388c90dbe0c5c45741d3810e01ec3b781b9146628541be93708373021c03d876f05221bac9ca411981ea04140758085010e443c1e2811300f60f242e586690282359408c40d781e6)))) (q (q (ReplayFast.packedGroup 6 0x41aa264c7370ce911d609d80b7196e3e721e8c869288504ee09d906502764d0c0854355847a0d5209dc13b0992142a1e5c5ff099a111431c82b506ca1cf427b95c5040104ee05e8b5f00ca144429983cb027614aa1e5c3cb0a2210ac9ac886b10a22d7c2b9806507821424538800107a2165c05b8f5f08ea3dc2284c06507962d7c21593590a2214cc439880910d2216c3ef886b0ff629e42b983c1016e3d7c6cb8d930a123dc42718155011e552c23a85150b2e1bb46d794ff1eea00040028aa300f60f6c96d949b0b7a47a2299c0b71ec914465af806526863f721e5c53300ca10ac2888043079614cc21594ff0b4602dc7c643cb8a6610aca18905b07965092299c06508564d645af886b10a2498c7ed9343016e3d8228ec42b29421472295c0651fb9149e05b8f628a3f40246ec900c8a3b019480345119d123fda286ce891fb503ee74490ae80cb0fcc0328aeb01f5133e2f882d481f703ec08580fb0856113c43487df072f365483243558856113c43887c3104621ac405835481f701942118bc700ca50c41cb8e7101f50e5e032804d1b7503ee07d8f828623213c92d406587e60192168c0bb1f2d040694d906480cb0404032810a8593167c11280070bde0a34352831105920ea440c410b816e3e5a032c4cf0202042c02c8a71171251849be807b02f612342dc806304b2016400d9313268641944b6816501922e5c4d482d100ca4604737840f08320c1c1cb86628217274408080bd02150d562cf850d04c1042e02c8a7101aa443c4618b8928c24df403d886b10e205ec08583850d9e09642dc85c5122a202c41187c326264d0c1aa85110a3308f487b45118b3e186430a85f10a1a450c6ec913e8a1b089414680070bde0c5c158855087bb17fc33394b3088a4222080c10107ba09ec7ce8101099d0f7608083dd0a1702dc7ce43dd884a02f40808059262650c41ee92a502ca1326215942510d21f7c6ca906a87bb029c215821321ca509418488691d6a416a080c0bd020227442158e8926b221ac428850b099216741e6846707ba132e0b882d3010203f2264c1710202274413d842b1d12142c9ac886b14f215cc26582d300ea020407e82b90991142e13d8f82820302f402c8a7113a210ac2b9935915ce4d0c98980dd10d621a40bd85b910a21f7c93191c504b204045e3840708124da48368dd920e1133622284cc89f313e415a45099ee636547f444e9888e584a269c27f197d12ae128950487bb02dc7ca8b5f016e04ec2558f62827710ac9ac886910b621ac42887fb14f215cc1e0815529c2138c047954b027614542fa85f70c160f44000800507ba0f6ca2f86cd02fa47a2255c4ab1ef1133e02c93130856113c43487df225636549958eab20d5133627c86070569132e0b882d3095654fc00f84c9869e3dfa262c13f22f512ae0b2824f052d125e9528f6302ca3de224ad00d02ca41c2248c27b1e691206a3d8eea88f310948bd447594f24a940a7808f09c617c428a870b0a1d115618282ff033e294a20fc093057a09ea20bd4ad0c8510560bd8ee914de3b4a206c0b71f0d10162ff925e85b701641f7931321da13bc2228579277221a416d43d7a1660af485841f5884607d21e7ceb5109d0f2e9af8d948793011c6dd43c782e648ca1e2c4ef088e0ad21ded36d0a490ee62bb856d23710ebe39d8cfe87570ad41bf928a872715dc2b690f0871302ec7bb438782be3b52172c17b05c90df6854810180b235a45af905102023fb2167c5a5059d0dee7c380bb217104ee1e0842b0ae6114443584df10e6202443488650ff6055498b8181027655145994377a19209ec7c743759eee09ec82a436d84e2196a1a9c0590ae6432c1f78b5f267e4c4c9a1817b06a50da67dd80bb22810d9e887827b1f410d867c8827b21950d7621583ef27d10d567f8905526d643221a9cffb20be4dac876434f88ce552a1a6c01d26810b3e1f793ad008a53ea095c0c7060e04ac1674213a1d242f41098f8c86972da41dd838f1aed0cf622293dd064b47cc15a431da60600da0d4c1a91f790ace00d806905650c6e7ce8cd502063672189c7f10245023e0479348853f08c414f430f87ea4972186c03f07ea37fa185c33902990ace97882b2804300844d2421980420862086c0210219046e010811a841b008410641e580420792184c02125550c0e0108544857b008415e42fd80423a8217bc02125c10ba60108de885cf008451142df80421bea16ac021270d0b1e01092ca857700848f742b980424a5a15bc02113fd07ce01081f2856b008420f4037804200da159c01b25d635da153c30100f251e2150c4fb27262e5a148c74105210a7eacf8597254e053c14b4299849a08c414bc0492b950a4e4228d8306e50a4614882391d1d0a4630e886b05b50a3ea3084812c310a0e2d194fe84f317fc1f7842b05b653fc43482778b2e493ca5942658b22198a109c43104250986461859f2b11095e12e938c849728dc2fe424380860fd49d2421f88e2144a10ec467025a0f2a081c5ff0cca040a10bd20b1699084e5b388e2841301145fa41ff88c651d20ebc24b282907562bc93b880d74bac03541d389de4d8a0e6cba7037250ea0dec2b5056e1ef20dcc213128d06d639a84212b9e08e47138c1108322cba0d7c1af036a06c40d68b6082831b04579413589c62352082c17326de) (q (ReplayFast.packedGroup 6 0x17402d848f278a07642fc8f1505c211bc33e88b9102e20dc462822903d5098e2108665080909869ed8d6c84b7001c215844f10d6214492d8f14826704cc79a424b827e3c52122c01d2851089e30184f884271804abe418580863b8206bc0d7186100a60c28029000e3bfa105c25b0e9619220f5c5ed0dbe0c5c122828c83c3029c00380be837b001c79041a9837a19940d48f38837b1124615828704b20b9483d41ad800e3c520d4cc2b278d06160148007118621ac42892631e29060e05d8ecc827b02ec75e40f3918621a442d8871116a0fcc21585c10be629c494886430a724f5204cc8c310d61fec3ea83f308560f040ad84e3011e2b1c000800500f64f3409e85bd0dee0e04125402980520264461886b0faa03ca090c66528a10266854802988560fcc0c18099005206140908099017610ac1f9803d26f2060c34b81a91f6e3f4c931885310da0c6c22641a99b560da20c2c121030a10ac1f9803d000e4de464a418588560fcc0c1803d013627843eb885324c615cc89e4183807a2f82090c185024209f404c802987e60164989803d0d2e022c21583c111864df4a30807b10d2082c36785bd0fbe06f40148adf05ba060a0c2c121007a0fcc215828305a1060e131881d10362204249867b08ae217c4184121800e048411d90f70276234a090c03d269902661f987fd270229c443580010faa0264507936702a606a4090818301760e24a7c8f6082430fcc9c0886b0faa29c40009367085637fc0038c9503520fcc9c0886b0faa29c4000809902a6283c2158dff0ffa06140d6813b024106b682a94f91fe106a61f9938110d61f5453880010132054c9b38a0f0ffa544ca4882d1031f41d480894f922790616ace823f06f5060e05d8f8c82770fbc1484133827e3b2a090c13f1f2103c69e2818e81c715cc0b09526815b53e41ba40658bfe2552020c23f1bfd001e05e83f3000e38142958007024205b402c8041254a02b40328a71044d02b6003812102da01049528065258642d4a18911080cb0104090800708460c240b692a50c120164989800701224434a1883d68083001c7028065085602b407190bf2282406c020828281c74b0c07181eb21e5038e0719431221d038e00382db219502b6003812102da011c5cd823900b2108c032809108562e244618a7126fa4c4c1c2818310d621a4a30807b122a1fac40585c5015a03c4a5080e3217103c67f7901d2032133c8ea40ad800e04840b684f5171205ec0a380c1118621c4411886b0fd605240238b9b084602b411c80f106a20104112931f051a119c0d681b101c102b6003805900f61714a3086cf1712060c9be838502420d540784007817a001c056850a81bb13147e840ad87e6001c02c80ad01ba29c48ad40dda58644ba056c3f308ea02b4212800706120164989912a815b02b4003912c815b02b4003851c815b442c003c0bd07e603740038065085604ec09980ad016e4d6419488690fbe216c0c284971ee1061603295c1291a402c9528425026612541849008815b04ec06e842b26b221a43ef810b0856029cae08059221e02b421282cf17b103760038065085615cc1f9813b030a0ca4a3180011b3e037420485b90a4e230c4348a710fbe182403295c126fa096428f41858216230c434885b0fbe0fcc05395c126fa14bc12c85b917b218248868dd90812367a003c3f3000d021e26f8565159e51ba003c007030a142a003c0bd024210ac0439359000e21ac4289263008e212c887400788564d64435885124c6001c87b408780ca10ac9ac886b10a242a492d8508800f167c2b988c310e21f0c411886b10162454164823d044a48140af826123aa021c14680070bde2abc38a87110bea1b341d282b108d655bc36f4185830a06a40f080bd014e084ca18913d258645f2109c213218d07860c281a903c20164090943108f245ec184931322f107860c281a90242439c48390e5084a0c220d4c0bd08564d6443487df10d6214402c8a71014e01940f082c324c606a2161d0cd16be3ff20f0c42b26b221ac428805914e24c4c09082c324c6078421282cf86124432161c42b26b221ac4288059262604840328353084a0c24161925b21910b0e7fe8ffb06123fe20c2c05900ca10ac4618b89262629c44358869271a518403d8185030624543f5880b04b216e42e282cf06fa0d748be917920460b0c13e80e286fb3fdca5090c6859f02f402c807b0b724e3412c88c310d62454538931306fa0b3c8869111058718246ec85f10a324752113d0c10a6e450a0f5d43123090786461886b10a242cc931910e824302f40f540e38d9e1f7c02c808d078201042cf81bd04c600a440e81210586089c44081e10026229c07141eb83d614d4831453b827e43da29bd513220514ce7c295131f6114462d18dc68a1b186c3f0440d989a3eba164c42b089e21c43e1882310d6202c11e82c883d714cc215853708ea1434a5090650856528422788710f86208c435880b0ff6245428180c302a232dc206823d0b3e08948ea8261000e17bc14683ff0bee1aac3bf83a103d604f2286c42b089e21a43ef80650a1a365405b85108a6f14d483780b70a6e3de496190708a6f11d404882bd1ef20164989906c8a1b14347f04535996e14ac299ce0508e914ae05b8f8328623e5a288cf6128623d9a284cfed2862400223ac13b08ea) (ReplayFast.packedGroup 6 0x2c03d815d205104ce04c810302fa053c099417d801604f60b0815d2089040e01482490bfe199c571814f020604ce14c8028820700a4005866702c205740818249194e00fc13c4103829e092405d8231052e3db204cc0bb013204cc081800a827709243a082d302ea0dcc155818a8267002c2a38fbc820732c48884099805202ec00581030842492c2cb813302760fcc65880592626443404c84ef088a11545f8413b8052040c33384212496165c09994130e520fcc0058cb100b200a4989813b02fa409209dd603001504ce05d800b07e64a9c7cb4103801604cc658813b00b2199c2ff83f3262604f48bc8445020652cc1e8917e827b002c07b80590cce17fc4ea931315ce21a40bd83dd2966103cad2413b8266002c65880590cce17fc09d902307e6283c47a87d3250a45e209dc6670bfe0fcc2b9800b1962016421589d5262627744349285204904ce05d8f9d0176002cadb8f9681e703cc9274101970e2eda06ec7c92949018e06e910f01ba018c00d88c310d621a43ea87df02024cac0bd800b141e0e5c53790008203002c0148a0f02024574814410184a21d0421085ff280204842d585a902020b4c0ba8292820310846e08f67168a079206ec06301ba01ec0058cb1029e00fc1f780290856230c186886b0472214495f800b118621ac3ea959681bb018c03d80dc813317fc21082bb026501ee09d800a80c70264080910b001601641f9931308564d0c2b989d515ce0584435886910e605ec4ee87d50fbe20248e2900100f641d4031913e80f7002ca5281610ae60a04a45807a8203002cadb912d07de016a079c4c92a39037609f8fa08133002c003842b01320374adb87c9238d02661f9805b07e6002c9f0886b0faa283c800812d221601ee00580290132040202dc00b27c221ac3ea8a0f10a200a49e895b709ca4e842338597200e053c605400b827a1ff40038ebd00b6001c00581891e66001c03d80f31e6d0626304827a801706b405d80070922002c014915d027a062421583ef001601ec00d8029000e070c39a825102421efc301860126ae119c13088fe838719d40dec741184906262cb8bae827b01ec0de41238842502202dc00b0af2016c00383f3001613bc03d842b118621c443488b510b6048c7608ecd1756518a091c6090856111c091827b1e6d048e2e085f3082e4a4202dc00707e614c403d800b0a06006c21581231d963b0476694ef14e221a402d885b252204f400094ff274a1684969413d88424f6c233874125fd048e2bc84ef012612442238421075e293c15a928b06fe11f4a27405180a20abc61a8cd680f7048c02c83f300f6002c003842b027a06245c4931302f605fc7998ef7294229bc7704189a6263d6209ec12307e6111400584ef0af2529a091c0071d7a02ec0038ebd000e092c03dc3f300f601640058421003600a4003842b2626048c333924b282616ac2d4872902fa362c09e8b4528ea0a3c770417d8b5217fc22282bd27ba00ac625413d8b2e0cdc799412383c201ee0058421003600a4003842b07e601ec33382492496504c5b685970b5616a43948c291ad63b047679475168a510c2bb886b10d20394428885b0002010c1e683db1d6e119cb0c407b8052002c091800700f604cc05f8029001610840f284f30e8205d412882d306e20dcc1c5833e8267108427a816914de0794087d30b034e043c94d4123800e002c1f9807b0856113c43587fb1e3a048c76a8b071dd5048e21084f503ca3af2090c2512b9101ee21084ef00bb079405f400b800e3c6c005805907e6001c9a18ae7262605ec02e8f1d1dd6018e27d95a480bb0fcc003825b1da9002e0038ebd000e3c6c005805d07e6001c03d83f308564d64434885b10d61fec53c85730052012c298800700c604b4240954b08ce1a3c060945f02fa05542718515248a326441e8f211102229c9484063800e3b5202ec42b07e64d644358a79001600a4003805d00c601ee1948f1480c715cc05d8ed5025a04cc6bd848104a20b4caa5947908ce0acca1f94a28017001c78e83f313f6002c0038ebd000e0176304827b1e29002e003800b1e35003612881208017001c09e800700163c7c439880907e600a40038f131d7a3c5498d8ed5025a0034791805d2a8a4a6c486405d83020622006c00707e600a478a931b1daa01842248d7b0bfe137c434886510b615b400d842b0cca22fc02e800d00f60f6c2dc848d0cb21d142a0817b0246018c25e92252445003600383f326363b54096886910b615b400d80290856000400682e101ca119c0e18123091a12c425988a507b1070e43587fb28be062694d8eea824701842248d7b02f6060403180b51dd60b14978405d8cca17fc45f800707e63c5498d8ed5089235ec2b6801b085634440428c5300ba01ec1ed85b90bba123432e8d4b04da02c43728063060d0176003931b1daa15b4014800101ca165c255400b8ada0fcc2298007001603cc790400b800e002c2c08f1b000e04f4439880910d615b41f98007078219d45878d11278a02147908f131af235d42fc85fb18a629c478a822900b9002e003813d0015017698d856d0002017402d82e108de11a433e87f7106e048c0c483a10385002e0038f1b0ede001c434885b10e21f0c45a882310d615b41f9802903a210ac1e08f211e2635e46ba85c114e24a4410580010016))) (q (ReplayFast.packedGroup 6 0x3e6416e90aa85cb10c48a38cb520ed0b762188e89220d0b6e01e8e0b03c6119c57d42bb85763c5a125c24b0a02117cab642d9807e52443eb885305b1087e56d888f043d0b662d183d3224211c480242d18b460fd4a7d8136859300fc21883f5059253dca7f42cf992a0c32164c03f07ea551a141c3f5086200fc14142c58fae214c18742c3928e196a15dc23b21f10ace2b384df1c5d0ac61318b6d0b2e08e43a140cf98d6033c01b42af841a08da14cc2512a3d09e6395850080f7108427a81e480b701ec33385ff1bde016a10bc43700b2085a03dc07b00b505f6023884a80f701ec1e4817c83d70954571407b84f2025c05f805b00f60a6400381eb05ee10840f284f309e217fc0908e3b28e907ae1ea8ddb03d50aae210874102461a343184299974a01ea149c8272c290a3e266833c84ef0ea42ba81c083a300f4958405b80b60a4a039c0072009016e13b81d100e6016c003910907e2199c2ff96270fbe52cc995840f088a05ecad28059000e4b046ca909884ef0744039805b000e02f479783f10cce17fc147884f24c609dc783428f80b2001c3ef94b3258211147a44277800e02f479783f100b210dc11882992b3e059c2cb8ef31b2a4b3c3f08005266d07460e8807300b6199c003824d221217fc00383f101a657949d092a704ee1f4a0e8c07300b6199c2ff8007017a3cbc76e83f124b6074442a844523fa54cc7a4421782fe085a03dc00721f501ce003807321f5016e147805b00e601ec15541cd8b220732155c00722760fc415590bb0b4631fa155c16126f64a9c2338597025a09b2147c05b000e01cc1479005000e034c05d8fb4851f001c80a913b01a70fc42c34073800e4484039817d01a609e41f881ea84f3001c88441eb800e09e2069c1eb00e605f4003828f000e44242c39005025a4a6c07b906880e7001c147807301a607ac2ff80072212001c02c90ad024a213c3ef94b32582111489140d380e6034a149c0072241034e003828f04a610942ff863527164a940f580a704fa001c1ea89d106ca51e44a381c3088a034a148c3a90aea33ba039c1eb000e0a3c03941eb83d6001c147c3f1221107ae003805b03d6442413cd28f215907ae0039121000e3e6c00382792212016c00381eb0b2e003213cc05b000e44a4224857500c209e40b094a50fb61f644118807051509b6128826c85170ea414492e5038109e611c910902c2161c0f5937b200a165c233812d04db0b4c5a04261847642b20cec191032a039c13084ea833706740cd80e725d60986912951e83d7139442c87dd277a4482039c07303d506260428081139901ce0398047084a17fc0488445056a1374003825513a258b431c814f0e160622105d51b0415096e5e982851a02383c681424786ae0e34a3c827080e701cc0f5c9d1000e034e891912122124c6c8024073884a011c31195f7029e199412381e7012217fc00384450612133415a84f704b651d44e892650b2e001c1ea80d30cc609648e287e70fc61f0c42e9427091a01cc36c8c79245217bc16c82250666436c86290590ff23fd2069c591128e162456280370602034a039d20724ca165c02c8437000e09648e287e10fce214441187c304c207ac26b812900e6034c3ae932f083507ae2cb808503d6089414588150bdd09868d2917715b640fa12dcdf91d2a3a949fc857507520964054424b8a02164c2318036848f091c0488425056e13740038255084a17fcafb8639029e1c2c4e88189a24244240c49004848f024421282b70e0619940f380470c4657dc11482471096082a123c5ff0cca091c0f382b704524994311870306121d8c27b854f04c2096c26884d900e6092a130d26500ee020c12584d504b731e4914833f06d5092e36085b3091603b43ae41eba1b64164b1592cf1fea03040f5424786061602114c7030da651d42d584f708b6117c3b4858105da0c6428384d084172c2c28086850b6507ae024807701060a7401b41e1812a032401b41d1a9660c420e1ce4d0cb906b60318b16831311c41f893b724b501ee05d807a82fb001c78c41338892024c32980a3073a037a04cc1e5004231b203dc0071f35018e17d8947105d016e00394031f3500a630188fe8017091cad9400780c601ec005805b000e25c401482310c12091cacf943b03962e24909817f055e419203dc0990016016c00389712c064002031c00b00b6001c4b882d0800f0784031805b001610acace8fa500c2018c02d842b00165674727921b1c5201ec014804b000e05840a9913d167a41d2003c05b0856002cace83f3000e152c639406380f604cc03180070052002c02d823f1d1e04ee096915d25363002099c42b001648c402d410386761c22031c05b0856002c1f9806280f7016c005807b0206404401d800b000e10ac1f9854b1bfd040e02d800b0856040c01d83f30081040e03d9000813301ec005815d200101ee02d959b0015018e11f8c7280b7002c02d80630176040a031c05b00c601ec02d83f300c64e0443487df11c60d9a03dc7fd0819016e014807b22ba0fcc04c805b00160584885407b801602640ae813300f64002099c0990266057400541338132002c0b090068133018c00583f314e24e040009352803f007ca1d406380c6002c05d801b0132040e6d5910e813300a404c8103026605f403d8e75027505f609980990206) (q (ReplayFast.packedGroup 6 0xfc406801316910aee16e820b00ca06a416781c7058a00fc2ad93a10fa61f5c3ec91dd0fda47f415d90db20b20b647fa42bba7421f4c8ee82bb212e40dc583837c85b311c466542c5807e018405d8449012642ec8a790790b464a8480a804926420fdc8a894850bd2030418e41c785ba0b3c0d48065041602ec16282d90192071c86d93bd0fb247f41a9837e838f01841aa81c7047653d4a4843538092379423383f728fa04b407f8071066f0c8411b42d985ba0b1416781a900ca082c03082d921b63fd438293bd07da1f644c891fd093e54cc86e42c5859e0b740d48065041602ec85d914f0b464a84162901485bb019478c42cf80ca442215dc23b0b4625ec80242b1817643ea0d4c05b222a019610580b700ca082c04985ff057642a41fa81a900f60af416782dd20ba054ca1a82b10faa0e4c78142dd885a0cda167c01b012658f427882bd00f642a41fa8e3d00c211247748f0b085a27ec2b68c4910d23b4c432953b091a50cc9fd82e909120b5c041941e8353019415d820b21520fd403082cf0352049482d94350fa61f54432886b06a64c8487241a987ea01847848ee90ae6282c434886526420fdc78581a913210b3e05d82dd26420fd409290e5085a0b3a16ec3f51e120ca476982c580c20d541fb84e100e2073a15dc05b00ca42aa0d4c42d2af504965c693bc80cb082c05b820b0176024c0d48125007a019416282ba8497120c2ff8665117e15fc0d1824a857700f42d183f5254e371c0178153057a41f2032c125041601940d482bb29221f5443587db104608ec03083f71322128c99084491456089412c8a5b278e25fc0d1839d267a19948c142bb80ca082c092803d01760aec216856d2a4e05840ae8153031d0aee990913e849701846bb8cfd25e24bec37184da824b01949908f15041601940d483f5024a092c429886d109e219403080bb1dda0d4c794424b808a168c1fa8225114616e41fb869280cb092c032804505760b1616294908577082c05d824b00ca06a402d90772c8250d2125c0650416016c125841f06e63cf2125d5e11e7d0196105824b00b602ec78b913929221f6c411823b00b628ac11293c704b201948b6424b80b6092c10541a98416016c0d482dd264202ec15d8045061e21643ee809b1e2d0b760d4820b00f601142d183f5061e216442987dd10da0b749478dc714163d4216ec3f5017656049b383f5017633a20d4c20b0176016c0d481971aee09649908f2d145644e20d4c20b00c202ec87b81a929220b6e3ea886b14b644320d4c07b21ee08942ff8f311e6615cc21684df28de21c4434882310ca06a215fc39f2991092e0ed8f2d29221f544358a5b22cd082e12580471b76082a125c2dd2642092c7cd82dd0496082c15f8c911e3241a470f9122857f092c884420b85ba4c8416d82dd057e011c033820a85b705f415fc37504960b7416d82bf1f923d1c84b8e1f06fb4c848cf42bf85b60dd412582dd06fa0afc82c8f8b1c3e0dfe99090dc857f4c842d18161007e110495092a726ce0fb43ed87d30fae1f6440791dd10a6201c1e98467057e3df47e58f6b25b615a4024947d00260ecc11095de857f4d9c3e991dd0fb6203c5239099207205fc15f93cd009204b4a3e80c10442577c07f437d84963c6216dc24b22420b7499082da8667073c1aa42db86ea092c16e844105b63c1c7c590dd007e0ccc9b342db86ea092c16e8067008a168c1be8ec51f9605849b392a109be15a43ed8f6b246a203c02480c906aa1c2c096947d038e0a7416d87c7047218ca1bec3750b46011412582dd0882019c1be814f02c2057c7a48edd030e137c2b4804901920d541bf884f16060f4a1bfc43b0bfe1f7c43280af0a8209643a293030cc50df61ba85a3008a092c16e844100ce0df49b392a1254e1f6c3e987d707da203c4298a4707a640e4233812d28fa0124064835501fe08840e395de86fb0dd42d1824b05ba110403385ff1e92137c2b480bf043e199c76e835523f213840e7437584960b742ff83750122109405e8eb922763ed48b784dd02fa42140bf815513a236bc810917724122ae413b437584960b747978fb5218a45bc220803d26ce0ccc990917086670ccc3e943738ae63a121a8c3f51f0a0d447d64369900a200c3fd87df279d082e212809104aa082a1aec3f713210cce1fb8a4685bf0fdca42424b86660f2416e8333084a0244023806704aa05f4990820b8bfe3ae4220820b0c720b7c1254353885a15b44fd953b07da12344c84337807e37fca7f82391be10cce1998aab017d0cce16e9321066e0ccc1a9803f06d23e341ae8fce86d300fc9de87d70faa214c43583f5061e571a1a9c333066e3aecaf08ec886a30114288431b808a0c6a19bcf9706670b7499082dd066e0d4c1b484310036110403383f507ee1384a42899117e6126c19990e5030e387c4fd807d20b6053c1a895b486670fd401f85a31b8e4a9c850815d066641021b4cf092bc23d421aec5a307ea371a1a9c33705ba53941a94355809207821a9c44107ee0fd44ea886b10d2214452381251e150cde16e9321066e442a1a8c049025a032461a9344866f110403383f71322123419b833d82c223ac886433788820cda199c04906650cdeacc8f3286674c0c0f0431b87ea542c1874317a612371a188c1871bc50c0e7418c2f1be50b7602d911500b6) (ReplayFast.packedGroup 6 0xfb402e82cd0b52040c2ff836b04de02fa03cc039059a0194081805b0bfe0b14128938b06da11242c083a5039a0b7403c82f90372342a0e6c1cd038f46448cb8f45024a45b203cc06100ca012c0448039059a16040f2805b02060b1412885ab0b5217fc16e82f50422017c911812900f205e40e3837086db040c05f433ba32e3d148b692a1206903b623080ec85eb553c73142dd99864642166c5ff0806188463e42c58b56012c915922929560c6417782ed02620224013806103f2188c1b642bb83ca38cc5a2427992420ada137c1e500be071a12dc2cd06d5073668b8d150ee2344a0e3c44913ee1c1c19f82fb04de299a02ecd811cc639fc741805d1d0d040e01c806500b617fc33382492826359c31984250842165c2d5806318fa1da44fb8691009608c42c083a50206071c14a865d0b5216442e781f9060201e425384d5039a481a0e3cc072322465c7a2916d233600fc1fa950c820748a4498836a81db046c253405d807e543201cc1e701da110403382e900ca00e421085950bfe048470285ab168a0172076c0390842019422085ff0cce492c9ee80650b5610842ca84410bfe504c0f38729163e2d14a3a88ff005649ea01cd321007103a61288e93084a0f2c95240398bfe019401c80ed038e0f4400683a50b0211044208103046203a40f8c38f01bd071e952835f0a1d040e00682510bfe07ec255893d24520d641a083570a1e1efc0a5855b1a9103b601c80ed02060194118806704a211040428081290a26440f8845f038e096c31292a303ca0244963425b80ce01942ff863505ba109496341c780ca0944319864f038d07c6032804b04a23a4c220806705d216541ed864f07b2071e032804b04a23a4c220806705d217fc28780bf01be067412d836b29760dba081c44101da00e4033839700ca094402584411d26019c17485950bfe0fdca42849b07b648e4326872b06761efc38440ed80ca00e402582511d26039c22082c504660e22074c06500960944749844100ce0ba49128233046216542ff8085290a264415d84a507b6193c06f8091084a367c2878279254500e699080650b2a16ac0258103038e09446d484410bfe160401c8931075a08c40f8823303d20bc41dd82f507160e446ef861f06e216ac220806705d2012c2ff83f71322126ca3a870908363aa407480ed2bad0eb62ff844100720b146ef861f071e54a41c6839107160eb40328251020636a41d285ab12620e7c2c085950096071c033863d07ee022406f811f254a053c1d943a5874a15dc2b795e687670fbc60f8c0f076619821f7c3dd07de098c7e5817f21310fbe0e2880710de20021eec3dd1f7205fc84443dd830e06047bd43b3983e30743b88c1a858b0194128804b2a0607fe220806705d20fdc03892ba807301941288103058a08c40f881e900720ecc90d81fe87671cac19d836a807301941188039045a08cc2208388807300e417b80be858b019408185950b56012c0e3806504a2012ca81844100ce0ba41fb947d00e22644044849b022e4beca3a82c50e561d8419d921b083a0daa1c4c06705d20fdc1d942a1832e0a821c0cd4b07023532081c0650712012c0338a270c56101c22082e90bfe0fdc03883b31322126ca3a876102050e261c48064850b33bc64f828518a50e2617682ef0096019c513840b08820ba41fb838887b717fc9ee863307b31cf44b243d789ee31a21e8c32705310e565ed8bef0f062ee212dc3952a5108465e982f904220f4412d828519e61df468243d187a2159c2b8915087a3455c2b5914e878315b4aaa434582f20d14a2a43b3a58a4ca418343a5947e44a21ccc0810dcd0a063298280872f0fdc1f241ff8882019c174804b23ca00dc0ff92a287134bec220806705d2012c044899103d2046c91241c78882019c174809523ca071a1c2c01d2aad0e063b88d4e838f02540e342bb80e20aea1bfc45f08b61352140cce7050233021bec117006d0b7622082dd2a510dd61f584b107cd07de66681f7199d0dce5888c5f18a90d4e24380fc863b065467e42f997be33cc6a8877519e10ba636b8df485bb0e741cc865e85b34a9c1e68f47263a3d22167cd4f1a961de467742c58cce09a499e839105590aeea8b92c513210ac61b8836f063e4902131c1871f35092e8a49013189241da0d4c1a91879082e02681651329071e02f92a28353315c3ba8c58825f123429e407b88621f7c4328b8b27d9019610580b700ca082c05d8449012606a471e81c700f60af416e8263007e092c357905921ba17a4061812f1fe9092e1058093038e0af4032912305ba0ac4131820b038e06a403294910fa647743ed880f104608ec049963d09e20af403d8e3d00c21124112928f278e47b41f68013132201c4a3395511bee427c17484a304950ac610580650561098e16e81c70416024c15e807b00ca02ec8429171227643140a98181007a08ec112809f0fb61f4c411880f23ba4f1c96c91770026473c131412fac7a13c41fb84e128fa04b403882e9046e0c84097851b05f1071e0d48065041602ec16782dd038e0aec16290db20b24ef43e987d923ba47f4990831d21b90b1616e820b00ca06a416781c7058a00fc11d94910fb6203c16c909723da004c2f4837c85b301940d482d92642448a16cc2cf05ba082c03281a9038e0b64162431d86a60304aa842d982c2))))) (q (q (q (ReplayFast.packedGroup 6 0x4b1c01381f9245200d203cc581074a3442031c01b1cf9003601c80650bfe01e422280630cca1d6c63e800c80c701942ff8063011203fa031c0650112504c03180790146018404c954905e60eea051c0650112504c03c8229017d0226031807900ca028c04480b101a30184aa480cf87a20eea058c0650146022421280be81471084212840b00ca012c0318079088a00e42ff85a90b560b3431786210da61d8c3af9475019e028ca7980df070a018406b865d05420cfc1b880b11fca0d12051c065081601e401c82cd0ec61b4c3af9475019e018c2d589310c4218bc2d485970842109402584450a62016c2ff80bb052a19742c88947158a035c0fc810d06020814068845d08c2032c1a08357033e156c19d8bef0d921b745ea8bb3179a2df45b18109114e319444240898cce0924319406380f2018c332963680c701e40518065011217fc031803900b603bc07f84071c6608b411980612a921114912806b25d61284329856081df01942ff806301de03fe128863881df01e405180650bfe018c04480612a921114203862901de4fdc0588a5281df039c97d893d00c2066c14c9365060d028e03280630bfe143c0fb808980ca3094031c0790072019402d808900c6091c0309549012616ac2d484450bfe4f7463e828f0ebe18bca3a80cf0346024c0309549088a17fc9ee8c7d0ebe51d406784990b5216ac147862f07ae06a415e80830146084417e40a381260e14198811c80c700e4044807900b617fc03186210452028c137808501dd018e03c8445007201942ff93dd18fa018c3af947503de01e403285a90b5606a401c805b0bfe03fc317819d051d03fe0328079088a17fc9ee803918fa1d7ca3a85a90b5606a404481a3017e4e2c210840b088a17fc9ee8c7d0ebe51d424c83d70b5216ac0d4806300960ab404180ff025246dc06884bd0432064c2ac41a3a452130c1c292b6811301e401c806500b6068c04482478c4238cc04c408980f2068c030954901260af403285ab0b52012c22280390bfe4f7463e81a9051e0f5c3af862f28ea033c04492fb039200dc24c821188ba04a20d1c079034618841088229861201942d585a9088a00e402d85ff01220af415a84cd09ee0f5c6d383031cfd08460d181f78cce02fa051c0650b5616a403c84450072016c2ff82b5099a13dc05183d6834701942d585a900f2111401c85ff27ba31f4031875f28ea06a40d181ef83de033c205938a835317fc0488425051d068e05f806500f211142ff93dd0072018c0258249055a099c97d92c727b2009ca51419d81de09ba03cc06504a201e20bcd59525e904c617d8391071a0b0a06fd479042101e603280790cca18cca00840b0bfe359c9ee803900c60b343aa9475019e012c0ce842501be1e543cd83b5026202fc08e803101da117426a411da7ba018c0258c6b05fa035ca3c865d060e02c424e811c82630a9c97d40cf809608cc0f480cf2449037e03280790cca17fc6b393dd0c6600e4a0082cd0eaa51d403184251c822db406f8335025212c425b87ba825349e423280d102f2581a06fc0650096067403c86650bfe359c9ee863300725004166875528ea018c2128e41017e018404481290f76130425a813101bd04a605f806528ea0cbc26384bb01bf119409480d125e2068c06f419d80ca01e433285ff1ace4f74118804b0c6600e4a0082cd0eaa51d40318425081639045b683b72b5e099c07f80d1033a08c4ad78267076e4bec8db8c6b2b760bf424e9515023906760ce84c31791067697d86e527b103fe19f836f2a9a05e203cc07900ca381407f4103a28a44e41fa824a81ff03fc128806481ff01e4210803900ca016c2ff86390b5216ac15d836c8147369c6c08e63059239fa03cc1030072019402d85ff00f2024421292a504a6143c05b85812716165c1d280ff014631e41788d9f13a2091c0ce827903ee06a41b9827f194632943b88ca08353021403a8ea903e506768a282e51f4d03fe1d2919122da466c7e382dd01ca000498840a380f201941d285ff0a1e16ac952814f04a610949c58581016e0244081803900b6028c17c8229056d028e025922929560c64a3c863b070a0bb4197802704e202241f684c301fe06740d48651014506a61628265035106768a3913922920acc809407980ca09441b6806100f2040c032819d07a221041dd838f20f5067602d8039020601e41b6806500c218cc12d86d313ee194c83d82e306de0674a5d425b838e0e942c082f9245207ec0429521052e096a162cca518ee1dd46514297a20e0ea488a83f519cd09965b284d284b7451479391392ac600fca9341cd8bfe0804492826480f301942d48103007217fc03c81cd0c5e188c05f809308922dc405141cd80f227dc03285ab0b52165c02581030072016c2ff81cd06da11240308581074a071c12d8b71180e1da41dd91eb05e21a44119831f094e02241b883ed029e135423382c484b7188409941c785ba071a108c9470bfe100c31081c2839b0c64498825a80f3019412881cd00f2020c042806500720fb416685970206016c1b681e50b020dfc0e3821105e2129c26a8467240e0a5c0a782c5a20e381c16c8f3f14d63cf2137d1911e8a45b41648fc6839b01942d58103007217fc915831905de0bb40e6862318fa196c2248270839b01942d589312452016c01c859700f2) (q (ReplayFast.packedGroup 6 0x219412c85b912fe4f4c1f540ff849a00e206fc083012e10b42b580df017e03b6126803f08a2549c435814f10a203a206fc08301be025c05f8747084210b42b5876f001a1d041268def1ace1a542f88d4f169e001c228886b10e221a43ea88b51b7a283c32185b901da3dec077d4f91ecd03b6988805306ea441a06fc42d0ad6003406f803f01da3ec472e95271812057411c8039203903b601f842d0ad61144a93886b029e1f54428940f047203a670994bf17a1037e2168fbd1cea1144988818700fa00040ae8c092052035e11c8038810715ac3b7800d0b02020c042c7471a9e561c4968085180d020e006808301ae00fc216856b2a4e058489740d78176450a041c76f0b02003406b803f0ad600341fa813705a23444435885109ca4f442cb846725f2049482290e9010609b206bc42d1f7a45f4a37818702c201f2068c46727b5033e221806d0ad610e43a3887110d24ba445a88650b72191c1f583ff025d033600391068163001c89c40a38e82114443587d5281e08e41fa861c8133353cac38cee81130fe4a268e1923ce57d2042c76b0eca0bb4340831880f3103c725407782aa085a028d63100a101d62178dfe80731a6401c406b803a03b2032c6d70281018e2108ab280bf10841d7405d8b52084a02ac56d00a9016e0468bf6809f01148fa403982ea062a01ac00d1bb100b671e8958804f003493e4021811a1a2a00ccbe317da2f0a006c05b0072018c006873700b600e4031800d00ca0064010835f2549008600c805b0072018c00680650042024c016802700be0342013c06500b600e4031800d003200840168035009e009c193834a809f11242ff8ddf019d009e3138026806b187c3158034805b112404985ff0cce09241358ddf06b2197c152938900be07ea010c01900b600e4031800d00ca0084222805d009600b4035822d009e189c1ac8877039901ae016804b00d6189c312807880d7094403b402d8c5a187c098805f005a528c1dd405f8bfe16a42d5861f0c560a3a02ec021088a006402d803900c6003403285ff0cce09240258231052a0d6432e859103f1013e128835900e9008605f801900b600e4031800d00ca09241188021004f0d640fd402180ca08c402582490cce006402d803900c60034098938906b207e42c882950cb5006601080b70032008421285ff088a0244032804f004e492c51780e88043016c01c8063001a1d0400c8445004e016c01c8063001a01942ff804b00ba024c030805f2a92022404286250042079427b822d0466018c04c873d00d502667318e7f1ba6553c0928d8080d701ac34d91bf2af90216116823300c2552402f8093009611142ff93dd244a4bac03580851a42164432b811b0ac209449ba40898112189c31281fb127a0c24255836501ae156c5c7408998ba164412881fc80f311142ff81fb03fa1afc517802d0396089c192405d80ba02fa02fc8cd10fa0a6202ec0270072019433382490462534c0fd85912452317200cc06500ba4a9402d803900c6003400c887d00be148c290839880bf019402e83a50032021402d803900c6003438592a5029e17fc013807901461094925805f0b02013c129887d0e7a1cac1b282010396026404482811905028e8c8919b010e465a02ec05b0072018c00687410b020174030801900ca08cc025805b0072018c006872b0e7a447c049887d014618940f283a50162037c01b84630a0203340a18d771c664bc206fc05b0072018c006806510fa072c044c08501320222051c3a501620b3a04cc081010a0bd434d818908b2136a044cd1319ce1de4088405d80ba02fa03ad24f0bfe08042c881c280bb006411880648033016c032803900c60034013805d0c4e07ec00c83652549017e8a29149010e451a00cc065004e016c01c8063001a01743138019127a189403a85ff0112024c0f28133009656540fd92290d7e018c09084ab06ca071c2c083a50202156c719805e80bb009c02d803900c6003403285ff0132017405140b1a7120e741cd8d76814701e4128812109564dd40fd81c70b020d94ad1855b0729017622480930bfe019402d803900c6003491488cd048a4b34176805c813317fc032802700f2022603a80be80f310947364077809617fc9278635127a006420580e701ae070a03ac02700b600e4031800d00ca17fc333824924960ab4927893d0032102c134805da712196402580d6804f016c01c8063001a01942ff85a90b56187c3158027088a0a3c049805d037219741078231038501762ff805b0072018c006861f0c5601942d485ab004e0a3c04981a9017e019402d803900c60034025862d0bfe187c31585a90b56009c147802d03f20c240d4802d155650ec1b2855b12c1009e02d803900c60034315861f00ca012c013803500ba21f40f48077017e02449528075010a02040f9807901da148426c407783d221f402583ed05ba12e405f92a500ea02040f980ed09b214842c0405d8072016c031800d0c3e18ac01a802700ca18ac30f862d0e8216041d280bf1b3e27441428102806b17fc22481e5035a31f2013c05b0072018c006862d0c3e019411882ad04d2099c2ff938918fa103c013807707da104c05e804b0b56165c555872b0b020e9402e8035059e45b47a2829f067500d691484c3096e0e140bc40278c5a187c11880bb017a012c0318c1525f6) (ReplayFast.packedGroup 6 0x8949bf4089a40e47642454083800e446203fc57f182501963f48020805b00b4891807f00ca020c03f8065005a1dbc006858102fa02642bb84250ede095434a8d4f13a22c3c2178089075233bc191886b1626028c664863f2256023c8364089a0fa44fc8ab81550112406204cd1b3016e05f47eb8c2f21490226271888c80ff00b4891800d005a44d403f874101120c8c43587d510a203a478e4089805a443203fc0650ede16042bb800d005a01fc04480bf085e0434191886b0faa214404c816701924cec93480d71e523d4414883bb108207c206bd3bd2255026604c80d71ea2057c77040d7a77a283c82040998aee03b45ed8f291ea23b841488adb06b60d7c6ea40898aee46047ad91b3007e0584a938bdb02ce022203fc065001a00b403f910d01ae3c7203fc76f0b0246048af8f5b23660a44adb80bf05e24664221806d2af2028c05a4065817a00b48918099005a01fc0f38741049a37bc70981230232359c301860100ca1b54af683e3000e3a1a08cc1e7049a046a076c03f01d501fe04c842103ce00b43a0824d1bde384c076814f17a20e0c360928b090a01fc6c540ed801a00b404c824d02320474217857701da3c7208ece130b2e4ffc7ad41199e6639bc8c090890072054c812803b01d504469d087d510d653ba05cc4210e8209346f78e410779026605e802d224600b478e802d0ede0e942c080b9001a0264217810d007e03ac0b0912a821b3ccc8bc947302c240940b38bda82130fd468840b9801a00b43b78581074a02e48b8919f1e9236e40b0803f02121dbc0069587049a2f6c1af86330d0e0e02084c00d049a04340b08cef0eea48d205cc0990172035c7a88ef7185e02ec76440d7807e03ac0b090a0817345e48448c2f01763ee204cd1811eb646cc01f93670faa21ac08c402d813202e401680838e8255cc08486d1024100b604180b9013200b406b874102461cfc25f81110472048478c9631023904863b782f305fe1b4c1dd8cfa82231cfc091876f097e58c43a08421001a1a5408d85e119f5035e01680990172020c0888f1908721d1c87d80d720d1044600691551d3a3a7c7a68111213a046c11c811d82464db4155411b88421d04091816f15c618cc1c186c125150446a0692752869035e2b7940d09ce0604a7588028173026401680b90105033e24685b907d102e60f38741049a37bc7098603019e27440848e0503ae05dc18282ff056202e400e81a718820cfa067c0bb0ede00340f380cf0e8e37bc30086030842093434a87411ace035c09195ed11fe34ac5f9954e81af098c0d08c26819f37bc3008603049a079c0068e9f1e9a00e481e88ff02464b7c84e4099805a1dbc2c080d7001a044406787470ade02641d490fa819f15bc00691a322aa137c1d4811b1e9a058406791e7277a1c2c81e87d9100e503413b8aa3213a05ec08f8167019256940d781450686390208dc4df001a3a7c21289d104aa40f40af9533043e22242cb91dd0c6618d4583873d213a05ac0ab8347176d04462b7876f227645d41d487470131035e3b785810ade00b4006824d021a1d1c8d1917501ae02f47a640d78e8e15bc0b08bdb01ae137c70f91e7213a059c81e410d8ede02646a7839f125a533c6038c7b0559035e05d8fcc819f00fca2b4083a21200b63b7800d005a020c3a380d7019d040e71e8e8c8107020c05b802c814721041c68af68107020c1d4802d04fa15ac3b780a301af0f242c040a3801a33bc178817d193a30640c081871f0100b6041827d0ad6035c00380bf005a296c43588710faa214444980a302021e143858f1701d3108401f940f274208e40a786331c825302051ca5b10d2219413e83a9017e001c216856b001a028c7a180e9084200343a083f728661234254953b263e3bea074c76f013233bc3a287410e7e0e0477d832b03020eec1c78c18805b020c13e80d7001a02fc00d802d000e296c0809106805b024c0038421085a15ac79b916b1cea2ffc2218a5b219a21ac43987d51012283ca069029211613d40b4802d170a0ad206bc76f001a160452d80cf10d61d1c3ea91111e4202169de912e8107020c04280d70792003479580bf085a15ac003845102023c9a06bc0bb017a040c04280830ad61dbc00680d70e8e03a2067c56b0ede033a074c421001a1d041268def1ace1a542f88d4f085a001c2288871116a190c2dc80e905be3b0a074d31100a60dd478b40d7885a15ac7668451262221ac00088511b1a0efc1268def01d200e42f8816f01ad040e042808302060f24792410983d605dc12a936d17a1040e04180df817a3c5206bcee508023bea042c0830ad61dbc0068581010a037c06b80b71e55037e2b5876f01ae02e4053818281af1d1c067cd4f01321dac92b95870eca24b41d1839d19be1ba460380df183102162b5876f019e021406b40df830206c44d8800716e620f425d84c7110235142d78d3681af15ac06f915b1e563ec40c380d681bf02f479040cf8ad61dbc04280ce81af27440be901d276a4202067cf37017a450a041c42d0ad6003404180df019e00fc05d810301d6001c228815d10d604043ea8e5301ae404a081c03f1cba1144a93886b02ba1f5480e80d781ae503a080c44300da1d1c216856b0201033e06f842d0ad6003405d91430e8e001c228913910d201b422180ce820321a4067c0cf25d2))) (q (ReplayFast.packedGroup 6 0x549a0e5d2f91ec101ee36b807a8203040419141c78fbe061c0e381b6826b05fc09a41c792724fb20dcc0071f3106de26f8ea6836b4c340a641b3801a443a0d8d3850faa21ac3ed855f0b3e516ca4b41af9726430a0d6d301123a391a00fc2d302e2132c00f41ab808a4b8a040c24f008e05c41698cf903f600c404080f8821f043cad241a988564f7a0adc4e302b647fc9d141a7801a14ca0d2d4ef07ea17220d1c00722c906760228eba809f1694027419b8cee003433a41938b2e381a0c5c3f10411062600391168307001c7824179886210b4764416984ba44ba0abc0071f8104ae00393211e2d0386061921103660382086c3e5290e0df2078c2d706a502c60038f42810f46cc82583f524b5020e1fa81b480ab020c0049105010e02c40789153081a001c8a591410ada10b472c8e5b00fe406c086907f00aa1ffc0ab9160821b01fc80d857f2282287c233824281e345648a9840d2282001c8a58e1b203603c483f83f5268503c60338047012251f409681650192083407c82b9066d031e0b480c68163002404394bd2281021e0418009220a021c05890fb01e244f42b680b71f4a061c05b857f02560432078c13f0106002488280b121f610b4078807f023252847b24157891a0372078c1191f5502c6004853b0106002404380b121f644140ab81791f4a4c4400880f082f304647ca40f1811a55740784157888210b40f3806707ee037427082e909361ccc0ab8fa5148e36220abc42d09be04641fa83510b3a34a455b824f0c26183c64340dd80ce0d72058c00901ba055c09f80b082af03740418009000e44e408c8fa6810f002478980830012441406e8087017d05160ae803b2a4d021e09f842d0ada1144001886b227a1f5403f8a0f2021000e0b0856d085a471ca9380870c1e000a094c9d92709037600490fa80f71b541f4406582323afa004c065221e01ec0048e0500f603740418065001215b405f81291e2a10b4228886b0faa08fc04e915d0c9504a6003813100c2024c2b6804b00a23c54216845110d61f540949000826338f47314129847e4d1a085d22503fd01ee03d80b701ba0194041842d0ada3c545ff90a880f702fc00480dd00ca020cb218239021606841ee807b17b209d4606407b8252103c20c84dd0ada10b4228886900f63e5a085d643047213d4094810b025713d40fa412988460244216856d000e1144883886b1d7224542f891d52151042e7df80f5230d0146064959500a103768848065821604fc7d0800901ba0192084c11f0ada0c42032c10b00ca04a4032808302160024216812b07ee15fc2b6810881eb15b407a412b800e3a2486b41299d1643d2085d4bd00ca04fc0048083021604a42b68e851c0a3e4a094c10b00ca0024041813f0ada001c2bf810907ee3e62085c0830232019207dc0071d85019689280830012019489440ed8be611ea063c9a92616031c0d3406580ca037670294bc80cb04fca5e84230b3a16c42bf873925ba06841318c208013020c032800922e603b47dd917322f61594216845110d61f5405b80dd1e6903b6003916922f6159421684df030e03d48c2844108a221a407d8ea680130194896806506ce002404180ed00ca042c1fb842d297a04aca128869148e1104094412b87ee10b4a128869148e100c5e3410b830e001c21683f529c64c6c9a181a51e8240c410e9090801303b404180650012042a094c565278629e4a99904f01eb03d4a3240098106019474d80ed297a04a41fb8565085a16c409580091d120fd498d8ffa82571604084400987ee10b474483f5284a388c68d886900121f7c8e88a4a801351f41fb806700e2264411b82ed064e05c400484a9025504a6003831b21ad042e18d836081db4494032c0ed2216020c03280ed0252042ca378869000e137c2b2842d00b6441c88881871d4e110407dc5f100f503b60328083027e03b408c8f9c81db0194041812901f604fc098842d28de21ac42887fb14f221a41fb9533028a3d8c2ce83f52abe03b20a2c7df09be016c5238235080611046cf8bc71fd104c60038f99023310b444a40fb80ca020c21680fb00ca020c0988118826f30bc8304119800e0c6c8554065a212448409b813f0252020c08c8f9b09be167403291270882019c1fb8991148e123442789e915b6000480283d308ce03b2032c3bf00c9046608c8f9a80cb01948e841198876023426f85b10b3a42b41fb8067047a4ccc08c8ca9010202845ba8be3224e06dc0d5899119ee30842518c9c826f448409b911482871f840574137810604fc0a18f9b0866137c1df8059026e15a40c392c10fc21f9453c88972a6615043308077200a573483441439f360164856850d258105060038f2c826f0194471413187ee16c42ce83f51a3504a6a5e8f150262020c094910a826711045234131a97a442208dc00723250026033899109c2126c08d400380060024078412fa06603248494129847e10b48e34121844a167c0ef411d800e3c5a08dc733074d04662cf940a821b068460c40e98caa0faa035c03100d5020e04190fe81af167c8644083a266035c89180e90106381466a4083810644342ce83f501ca114c021886b10a20f34233900901db132ca3e40e98b6203a404183f71a360fd488640e98b3e167486440d7a266035ca5e8f3281af448c591910c81471c2caa94099847e) (q (ReplayFast.packedGroup 6 0xe00980651646000a009c065000600fc13d8115012e004c033804126420fdc963812d03fa08ac507404180060fd40328003022a535c3e0810480270194001803f2c3e03a2001c0650006001c099813100c2006c009804b0082110c99083f707ca128c028810b063a04fc16d823f012e4efca52809d02763f82028c06900824c8400980650006001c099813100c2024c13e86712302002452d8bfb10d600ec3ea8051205101a6020932100ca000c099827d0c7a19c400481012219010600980650006001c099813100c2024c00d807522d6010480f81290faa21ac52d91672a9201a4912922307da282c8ae81a2808311240308007047e00ec507815d0fb61f4c3ec87d510464774403886b14b6459c0208bf908a60a2c1fd916d11623acc2f29083050e370c1fe404180c2001c50787d510d6296c8b395490fa647740ae803b01aa012c0988093003615cc2bb81a322da3acc0e9884d2106045c250817b006e48941fe81c900824beca61407580ca000c003801304fa08fc31e842f0ce2471c0d1807522ba407a03ac5f3085e001c11f803b141e057403a8bf914361f6c07581dd0ac61c2c41188b522da17942eb8643057e0a32009c065022a000c099806104fa004c221932107ee0f9c1f2849b094604dc09c8071028a02b43ed87d50abe21ac52d837701ae4094a2d81b12c0a488c0969179230608dc19683de815b0194001823f022a52449df94a5218e02b47f8414580ca000c0998013264204fe16d8a0e827343348c0856d04c504de03280030266004c990823f04fa18f43388009020215dc06b86f280270184003823f218606bc8b5949104c606c4515822501324d3c3ed87d30ada15dc0d1825900260ffc41191dd22ce45b442684e9051a05ec84181bb027104ce13e825a80a3012c11f93bf294a422c028917c8253012c003823f277e529484180510345000e08a8065025204cc99083f7026e02eca19913f041e000c52d848d0ada21ac43487d510ca283ca9d818e826f4c847d28fb9027e08c4a3e8f670ada0512094c11500ca0dec0999321026e02ec094913e826f04547cb4133822a04ae003812183b63eca08ac0a700ca025c50180a700ca025c05f80652a6a045208cc669076217343dc4115823208c408a8065024251f4218910d2002061c52d815d00f9042603380a7012e4c841fb947d23024b1c084902882330194218959d02320454032843121724e143ea886b2c0a44149c287d510d62e4c0d88a5b228644f40f2913e82330194218959d0232048408a81e700ca04ac864856d03e104ae03383f700f610c49c287d510d658143ed855f007a2e4c2cf8c090c32296c2b1870b2306460406e80710cd2128c1d883a682434c8408a411980ca025cb00411580ca001c218959d220d044ea998f62820b0dec13d8f84819f04dc87440ab8c86033c2a140658256048413d8065015604141fa859d023227ec4358851280a0f3402184671ec6007e127801e820b09ec0558f9f0b3a0fd421894a1284a21ac42883cd08ce093c00f9008815702ac216827b07ea15b408c95691f0502ae2ce80bd04f60fd408280ab022a044c5ab8f8e822b0fd42b984312ad242c2082c27b1f3e10c4a8894a1284a00040228ff910d204143ef811481573f3c13390e480cb0484099812104f604ac05580651e5102ae095812104f602ac118818902f2001ca508f3f28fa3b820c4c1191d7904ce13e94bc815704841fa812b024209ec70080ab02663bfc8fd885310da2a7a099c17904323c2a055c1211c0209ec095817907ea53fc055819c824304ac0c48f15019a02dc1fb910d02423e5c52d886901ea442c09991108243381405b910d1f2e296c435880b2622003c000812083132f2c78a4121824242a209fc42d08623ee2095c247025606a41329321031204fc1fa8a0b10d621442ce83cd08ce0ca4003824f003e400a09fc007027e51b476183290496573476d41a9848e04ac132813f264209ac1fa85730b3a06a40038b57065203940c18f891fe600041378eab15cd06a60d485732ac2112a137d343000e415a135c3f50b3a001c7e0826721a509a66178007210504ae123812b04ca04fc1349321037109a61329321130210c400394a1200502ae21894ff089e00040218045015621a2133c04529cd09960039321220d002e0ba800a848f4c8412340ab8fbe02ac9ad8414825304a452d4263a69e0fec5ff425b812e02fa12ad3212091092e61780071de1091e05e811c848b33e47f3943a848719c402a4235a6de527408b42338e5a54ba0fec1fd085a3dba116c2390c2d08a6006911c843f544c7c1421d801a3e8a0f2c75b03c908660229500842f15b44f289fb042708e46d840e9827e06a40039463229501b6223806d093e03a44bf421186524072107c431085a044a014c66b0e6a583c2bf86371c823184292858b0051083600390aa8413544c7c44205a36600348d84201800e0ca481841fda8c63dc20fcd5131f1907dea898efe83e7544c75d419f9ffe418c62490fe82db05b40cf41f1a622000460441ef82a639520b6c16d09ea13f4211843f093e15e4622939f149e4c541bc419f8846024421f849f09de115423b81e5056a26b41ce8c3f033e0c042c741eb8ada44320f4c42f01d6549c2b69182817319ac2bf80b883cb15e4a4741dfa20e11dc88641cd82ba) (ReplayFast.packedGroup 6 0xa6014806100fa01442178003001a0fd406f804b023a4c841fb84432c4650cca43844b091a21a443281171e3a0784a9d8eea8053280c01480b7005202f40008f94805302c403e8051085e00047638ebf07ea00a41188087264251f4b1194111d6d00a6014805080fb01f405b807d00061084028842f07ea53bc4348865023a4c841fb9433091a3c742b681012a763c8c77587350afe53e462d80d11da9037e0fb8050816302ec789407d80a201f413e80bf01be000410f40ab800e0004104407d80a201f406f8003017a00040d34087800203ea03ec0011d79014600980b71e2900a600081f280273e5c000c0a700a2025c5018051012e000400980a700060034055806726420fdc963811f025a02c4014810b027a4e843eb87d910a6201c9648086805302ac058932100a200042188003001a00a48af83f5042d00a60018421015602c400993210002006c006824900520ee41fa807d195d02c602880010026000c006914304620422055c051000e000400984310006006c006916b229a0fd401f94e3049246542108029233a15dcb02952725f207bc0a79033025e4af203ec0512c22000a028c003015627440558051002601f4058932107ee037c00080b10006004c129827d086200341fa942510d621a44288087022a0c5c523859701e5037e00182532c8502c60018007000208a203ec003000201f2055c05104fa10a2028c0010026012c001800d00a202f495282532286053c1fa8007229a4c848af89fb10d2236c840949d041608448ad40518002004c001800d1e563cdc118824907ea02c499083f728fa3d6c77283170652165c7aa960f01c5000605380ab04b601440038013000653bc43487df000203a412980df01ea391c0bd817f020a4c84895906d0596082c8044105a22e446483382cb26d6400a06fc0ab000e43f487c81c7264243fa000c05129de21a43ef83f50156001c009804b0006003406f82571c8e014c000817f29e2165c074809104a64dbca4e80270822419c1fb810c81d302ac21440df80a20fd405580130096029c00180df04a64dbca4e80070006006c00690f902da067a06fc0ab1e25014605380ab04b602ac02880df01d225a443481c7019a4c8488640e98156001c8b2913d264203d48bc40df8006004c952814f04a602ac06f80070096029c9b7949d01d2441c99081a101ea077a074c00722724c848ed40df814e000c0068bd8815703a406f80ab007e000c0098249046210c41fa94f129c604449d28597029e119c082812d24e1041632280de81d3000c009824901be03a4055c0ab0172037c0098231000e21ac3ea8a0f200251f488340b9800e25a452d9165264245e2055c0070006006c2108013049200a405580df046210c4228886b10e221a40f787d5116a219450780b928fa53e484140b9800e02ac218901f2056019c99083f70172409206fc0df020a004c05e8231000e045ca3e8f16822f3b541658f1a820b04148ae8012820b037c1fa8003003610840098249005202f408e932107ee038c2cb94f1062e0612071c003049208c400694d303f616dc9148c42819f000c03ec00d2221004e00980eb00fa038c0828e8b019d04563ef8431000600348d9818702d202ba085c003001a15cc2b691b2819f038c03e8003001a3c3c0be80ce820b000c006917d1e6e30bc023884b2115038e00980a704b6038a075c0a704b5038e0718e8b00fa000c00683c91e1d038e03e8003001a0f2479b407d8026029c12d807c8107038c1e081cd202d01f60759513020a004c001807d008e020c07a820d26424394617884b20b903ae082801300a243dc085932101d5042e0238007000645944258268820b0414053801304b5041608295130006004c1e4807d83064c8403e4105802601441e4800280a30504990805081d703d488640d7807e000c1fa809da9de084c6ff40838026429a03ecf0101ea3c2a028cf2501ea3cca009c4310006003403e801300a200fc0718083050643a2041c07d00a20a0c03e8051007e004c00384310006003486c808326420e4c87795271c3e057483094f91ff90146009807d000602f40068f0f01624c84af08f5a802701f4a8980d700fa001c2188003002600fc07190d300ce4c841fb90e50ada387c0c38a5b2a4e416c04e95b506aa1d1c096805121d5035e03e951300fa035c01f84310006083499080830726302411c80e98e820692041c0030cd615fc04140d780fa544c00940b9830e02b63a3807480fb000c00691110862037c03e803d01c6442c218803d000e441c990910d0ada226ca93906502ba53e480040ab8ada15dc8b69321230501f606f80070862000c00d8e0d2186019c99083f7219215b40c38a5b00fa02740b08747218e02e4867409d90e221a445a886500eb57e40554069884200a2028c29d024d004e05e8efe8007004c028827d0006010604b94bc8007004c13d80031f4201a40208e05013a01d40968081178e05c41fb80f1080648eca4240758862000c00983f7015a09548218075284a1104ac940ad8006004c1fa83292259027670280030026001c1fa811b040230bc096929b212101d6028800304aa03d48274069800601a41b0801304f6000c0038fc3264257847ea406980263a2c00190b280a3000c880801304f62674028406582fe4aba028c0bd0083000c78f4013a21e)))) (q (q (ReplayFast.packedGroup 6 0x61caa24013804604640098133025200e4990812b003204f408f809880334c840958129026600e412080dd091a167c1fb84410b62232c086815d11ea4c94007812f23ae08840b7801905462e82009c1690046010408c802301ba128c24d848d09c24c841fb844100ce0ba40f380db0242004c9c2843b030e4c943e9811b10ca028408a856f00d64d3a06dc1e701ba128c24d84e107ee110403382e901b602842ce92a101a1036e45593210b3a283c0ae87db0fa6381c40787df0036090405c81eb2582036c00781e2814301c4334857f07621cc41d3406b87fe14fa011c119019a110403382e907aa06941fb932109c20374038849b0946008c0cf814102ae024402381ef00d604ea011c0dd0946126c1fb84e126420f540d2800300e2019c023844105d2008c22081e901a1008e2d8859d004601ae21181cf006e01ac11780a10465047e00788f48233047c08c80ea823f110408f83f7264203340f4c1e90282055c0f7ca47238107a605c81e90249047e0018e0501a104660f28119023d07862ce92a08233140c0f380970882029c025806704620ba41fb9321273a138406e81ff00e25214963848d094612d408c83a5067a049446c95d32541047e0f293210882019c17482310096079c04b80a707ee4e7427080dd03fe01c4a4292c70936128c25a811f095e046405c80d103ce07ac0948e1f03c2042a0f5c0b102ba283c0c3856f24ed07a62ce872083cb02f400141e18e5a54220efc09108460b520eec59d0b3e00e20edc15515fe222c13b414d89f64c0c01a8215029900ce08680330261053641394df0299002e118800a815f069c05741d398d60d520e6c15502c206220d8c17f0361072e958810c838f05e49588102837704cc5c98038821f059c08741b98ade1e12004c27d001101e620c807880d7007411a402b805601aa02dc43d00b506c60c380f4835f097447193070869031e27a80c6800300046dc41a9800209820d3c0010cf1069600084fe834700047a6419f80023d2a0cec0011d2d063e0008e7a83130004779418580023a920c1c00121bd05e6000918c82d3000489241578002469a0a2c00123590506000903a827f00048a9413d800244ea09dc001234104e6000919e826f00047a44133800245ca098c00122c504be000916e825700048b8412980024082093c0011ccd049600090048243000481c411d800240f208dc001206d045e0008edc822b000481f4113800246ba088c0011c7504360009084821700047f14109800241a2082c0011ef9040e000909a8203000484e40fb8002416207ac001213103be000909681d3000484f40e58002423a071c00120f1037e0008e3481af000487d40d180024482067c0012229033600091088173000489140b1800244a2055c0011f3502760009126810f000471c4085800240b2041c00121a101f60008f3a80bf00048c440518002451201cc001218900be00090dc8053000485d40278002438a00dc0012159004e0008ff4800f000478340039e3200060098003001a1824013802907ea001c0008125232a4c841028a5b13b20212000c013000600340008027017600a41fa803f00364c84017803908a6039497c82e110d6165c23387d52742053c605900c8073000c006856d226900be1fa803f00060034017928f21de10b42b68dc7061a4e94a9385970472119c0a795c2805f0fd4001800d218214448af401b8026000c0068001004e00a4003810307ea006c430830d0426509200dc0030842024c00d800d088e017c277857b075500a600980ce804f004c001800d000202dc79040018026000410e8002802700a421780130176009c1fa830d29de21ac09287d5141e50d4017906b190a5734803402f8052021c013c029004e004c030842f00060034066932107ee110ca198693290e12340178039221651cc8e390010472091201cc42f017221ac43487d510ca524450790c721923fc42b9953b0092078482a402f819a4c84217802f221a296c43587d5141e4574800402fa15207ac5ff4027802602ec0308029085e000c0068039007e0fd403e932107ee110c349948700a253bca788dff10d6165c11c87d501ce4e842c78027005e0d54041405180fa4c8401c83f5005200fc00980bb085e01441e0844b10d621441878125217901460288038810f10bc06b407d80720fd4014803f002602ec2178003024a37fc00394ef047236c48a34039802602ec0308029085e000c006800722724c841fb8443227e50cca43856d14b6123443588690faa2194507953b20220d5483a40138052025c5018029012e10bc01c801300fa00fc1fa808700ce4c841fb92c7025a020c014803900fa0fd4009808707ee00fc00194f10b2e049c0714087800204940ab407d802600e4014842f00023edc7d2823128e6001c7b3947d0241004e01c80290002004c1fa812503f100e601c805187ea00a401f842f013a000a01cc03900520004001801b1b463e941188c2d00a24c84a3e8f67007605740f440398052000c03e808700ce4c841fb807b015602c4a3e829b055200e2058c3f52a2600047c7856d039502ae00081a70005021e055807d805210bc000837b007a01449908fb90ada226ca938f7b02ba03ba028c001025500a601480b700a200a403e8003010e2744990800129de21ac53c8f9f02263e72043c0010371) (q (ReplayFast.packedGroup 6 0x6400081b11c8e1f843f287fb112e008c0858121117a51fc2b480c5288202a42a0831507421d243e783128047005401581b1000248240844009847a00d4304800b00b622a4ad5867100110056092801502be029c00580d7006a09743048275021205ac982401581ae00d42f9825d087a00460118011002a4b3a014c029002602f401581af01ad00ae0b480130a062744092932102fa02840674029a642033a011c17f011e050a010d25b10aa1fbc42791dd008611c401140138006003e005809d0052003c00d80d1019a00f49de802b0fa602e442d93210041003e0078125002604b494d8108802703ac1188029001e0494068947d09c6004c0674029809e45740278097014e00e403383f700f601ac0148051037500a601c9321009e53e4014804f29f200e499080a7012e01ac1fb806700f62e4c02881571c3e040a028c0ff01d500e602794f9007200f402881cb0261014691780ce807300e40418eaf01f5013e00781248077137c9dd402ba6ce00ac3e940338076058c933402b90ca1f7c21e8050801f00d4007815d0056033401980ce805700d40078a0f0fa64c843ef91d10171003e005800f0139009639f84c10245003e0129321019a009450787d310ca47743ed88b5001e10f40f380d5009e06c403383f700a6035c015824d00d202e470f80e90e8e15bc03a4053941e1f648fe81352a660132027c025141e1f4c43287db116a003c21e81e700ce0fdc02780d70172034412681870e7e01a42b180ad0161013e01280cd07aa11c4027404da64203d2012c0cd141e1f4c42d80218a0a033a007c0cd02d2167450787db0abe1f5c4298025001e01640b483bf0fba00842f9805700a610f43e987df15be1f64403886523ba22d40ae803b25420f4c272846d08e60fb4ad393270dde019402a818719a2097c02680df164d0156377805510c6017caed84ec80cb16ec1e1405f8dde218c42184ed107a487c0614055831e4c840ce404da64e1d1c2b7864300ea06fc2dd818f0405009605388f5004a04fc0ab88d9264257f2012c43d141e00ec0ae92af02f623d402687dd077e008426e80b92566167495492a107da0094077806f01c9009602a80251176033a02ac14702de0342028c56909be061ca7681b6809f379c0679321017101360ae803b00c900d6005809c806725d4471401982be0062009c17f002500ae06c811a803305540854013a6561f843fd92b102a652ba005c02b036600ac00580dd091a004ca3e83f700ce04b499084410032029c01983dd0342182404b80bf258e00e40ee829b0b620904602403387ee4c84a7c833d025d00ae009800b003200ac06e848d07ee4c84220800d02ae4c9470f813b29f2040a015c019012e029c05f860900160fdc03884e100ce004ca3e9321003208c414d85b10b3a0ccc05381a10362301412080298172387c07d400b801a079c00580eb0031002e01a80130056006404b812d024e04c40058427025e03dc014810c80170064099801329f200cc120800b007100d605380192a0e2362015c013025a01240158019013204c4095812f01ee379c08684672a8500ae00c801300fe05d424280a7025a002ca7c95ef28ee03c4015831909ae0fb446c81310072074408640299fca059c07882c680330064066401f880e043a00cc00d00320794001801f00aa4c84014810302f200d40c14029803e16c402a8013264226040b8804d005203442ce8109019e05fc0ed81550c7a013c03b875b0cc22fa2014c0e300a200a401ac3cf24c5007e00980a726421114127801f178e02048fb84070812251c01a81c30ca60a4a02ac013014e015406481651b42013409680f926d6066427d80c902ca052c026844524d20d240528409029a28bc0e94055ab9a004a027c059086e05fc6ca92cf03b61f84013880b10a2169411e81aa8033003402f8003017a004c31e80a7009e06c40d0807302ae040c09f813b0876139c0aa856911b60da4a2081711112070400c8c512a962cac18a83a1028a01543d4879708de2dfc5c08beb0dbd01ce05c80a7009e06840d8801301a215a40b8810902aa16745bd88db0b6222241a7801e809f05a40098165025a013406480f90582024494d93ab055e51f406b80cf00360fc411e8225009d017e009805f000612140b9812d01fa4dbc1b185290afe2ce2035c7c728f9017e0538013090a031c00180bd00aa04b43b7805f07da0fdc08480550ede4dbc2118173019e36543f1885d0a5e16e403c81070a59017e0b9812d090a03f49b783c703da0c841b19577295201e2009c00d0025008e569958c80270334009802300e60212011c06b0026008c0b492b503c2017a011c06b002600fc06d81792bfa016450781c711ea1f4c27a802302ad036e95a80ce8133033c05388d9151657f2035c01303ca01ac0b481250026026406740d982722c1c077409980b210dc04c80d12c5611c40af810909f6167456d884f10aa1f7c8fe932b263205ec53a80b08187030c0a8942a8143016421b80d12c56042204cc05901a202e423891b480d705a40928003013238142ce8043084605dc03580cf0e7220842bf84f50a5206c42338c8d265502662118091088a13bc2bc81df2a8213345278605128501ae06780d700b202e40c392c10fc21f9442880b1100e5514ac880d9265a006a020d263019d008e22281d48033) (ReplayFast.packedGroup 5 0x24006827a80230424281863d0016033400c801108ce02dc0198035022e04dc990946d004100d631e801108ce003c090932105d64dea019c569247e060444893b50fba4e8408b400f8086003a014c03708ba0222004c0090209007600c802f00230044014801d02ea049200ec011029e0074014816f019a00649d087d323ba09ec3a0842102122c1c97f80b880530334068801d0022053c014812527421f648fe953301724c8406980ce8053006413d8029025a09b400e80130036308c00e8011029e00fc009801904f600a4096826d0352027c3eb88530fa6219406881670212006c04e804100324c84a1980b9091a15a47244029803a165c06892a1024a00742cb8011029e006495383ed00c2488c7f386932a0d00760148002802300a400180cd003202ec01c803501a2004403093bd0fae1f643f691fd021204942c3953307da02e40cb84e909f6582c0a4801d01820ce40198ac1131100e600c827b0022048c0844011806a033400894350fa647740928b0701710046066801904f600d497680d10022049201ac0cd0052000c01c812d01fa034495c80c111da004c1698109007e4d9c3e991dd2aa2027405c801b264200d201cc01904f64ae406580c111da0184049804905ce00a421080930222000c084803f0bd202e422384ef056a4ab494540138026006201ac18b019d00be006802b84f60332014c0b70031009e91280e72b0607ea011c813070d007e1f0818902a2045a00cc0090155001e01f8045000d0056045823b0172021c09280b103b205741d481b92a8a0a3414481c50e3e088c10380b311ad004e05d80d6800b4d9c002803d01f64b6c017401182b2010c238800fa74e056c3e987d723ba1fb4070400b803203bc0a8811a801300240088023003e004c005800f2642068c0d7807c8023007c0088014803f033401a801f0026008c00580a7004e3814aa0846701da020c357816c804f004c0118035003e15e4211817718ea238c38587e1122a08b4b21401f802202e2009c0d7017a004a008c0090026011c01180cd077e10ec04680a7030e38140eb80350be6069c00f87e10fce20d445a80d709ba00440d681f5004d008e009802302d1002600480d0804700241e480d0803f029c21e80ae802b003c78e40118be6191a004c013017a00d40148011002a029c004801b003e367a004c0b901ae008c26f80088047008c0b44011802200ac01c80b8802300d406b85f304ba10f400881088073042400580230a6200d406b91d10fca225c21e818d0076090a011c9d1002b005401a80d704ba002c053802302d609d40be814102be4c12011c015005600d406b825d087a))) (q (ReplayFast.packedGroup 4 0x3427782270c02293c4a1400180060734004801d08ce002c0008005001e144a002c889112247743ee8004801f15a405c400b839a033400e846726f64c84a834009803200ac001804b0032004400e84670126018412880cd004203440b080230012573400580290806101c01881c91c0e165c00781950615003e17b80610176009c139819101690026001802101a2058401180cd04a2006417b801d08ce01849bd8e0727420fb42cb87d923fa3794004844326422dbca19804d0002128c254815b0a2e009c05183a48013000c01080d102c2008c0048251019a00440688161003a119c703859701ce174402e937b003202ec07983ed27420bdc030847f090e290c34d872b0f7e18cc0cd800f25d61d5cb0a4023819a0074233802d003100860668003003a119c00c915d00420f84011802d9c7a553c9bd4023a2ba00841f0801d090611f4066801905ee119c0c98c168043007423e825100320bdc05d84f502de1cfc0318579033600b40de8ae3030a4bda008c02f0031003e3ec91fd01a2379405c400d81260f12005c019016e033409284710016000c98780b8801700240928095088e13ec15a8503019a008c00593a10005002e0cb806d019a1f5c429950724b5002606680110032049423880090a06002c13d800d016e003c0d140098202) (q (ReplayFast.packedGroup 3 0x111ca3d819709f613a400280cd04f6001c1398ac104360024b0a800b0e7e4d4490384ad1875002e27d84bd0afa0d340da400989f6065c223869108b24d449688560800f13ec0cb844700c2527cb0a4005898212bc9a84003803200ac00180010012004400e84670c1203340038017002606a404d899927c61f6c3e987d907da208c449880723fa02e46f280d129f213d40b780250e7e018c2b18005023a044c0ae83a92a8a0a340bd8221069a3102002c0cd077e006c2d380148003007400080d1090a007c0028003019a007424293a10fa6477405c8109160e0492002c00101a20064066827b0842007404984470af2) (ReplayFast.packedGroup 0 0x3202dc008801900c202ec00e80010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40203 : (runProg 6 (evenMask 217) (s40203,get4 s40203 0) p40203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3962 := (m.poolC true [59] [4, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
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
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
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
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h56 h68 h72 h80 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40203 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R (R (R Z7217 u21 21) u85 85) u98 98),(R u1 Z3 1)⟩,⟨Z934,Z4352,Z934,Z934⟩,⟨(R (R u37 Z1888 37) u38 38),Z5214,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 Z2732 101),Z6274,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u72 (R u68 Z184 68) 72),Z3719,Z7341,(R u72 (R u68 Z184 68) 72)⟩,⟨Z1203,Z4516,Z1203,Z1203⟩,⟨Z2150,Z5465,Z2150,Z2150⟩,⟨(R u121 Z2931 121),Z6578,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z510,Z4068,(R (R Z7575 u21 21) u85 85),Z510⟩,⟨(R u91 Z1390 91),Z4644,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2325,Z5750,Z2325,Z2325⟩,⟨(R u121 Z3142 121),Z6947,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4210,(R Z7761 u98 98),(R u16 Z728 16)⟩,⟨(R u27 Z1565 27),Z5072,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6068,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3280,Z7066,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3546,(R (R Z7249 u98 98) u104 104),(R u65 Z23 65)⟩,⟨Z989,Z4400,Z989,Z989⟩,⟨(R u101 Z1939 101),(R Z5299 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2791,Z6384,Z2791,Z2791⟩⟩,⟨⟨(R u72 Z287 72),Z3795,Z7383,(R u72 Z287 72)⟩,⟨Z1242,Z4548,Z1242,Z1242⟩,⟨(R u108 Z2203 108),Z5491,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2948 57),(R Z6625 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4106 u56 56),(R (R (R Z7606 u21 21) u85 85) u104 104),(R u16 Z577 16)⟩,⟨(R u91 Z1422 91),Z4672,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2371,(R Z5779 u56 56),Z2371,Z2371⟩,⟨(R Z3184 u30 30),(R (R Z6969 u21 21) u85 85),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R Z772 u80 80),Z4242,(R Z7805 u104 104),(R Z772 u80 80)⟩,⟨(R u16 Z1614 16),Z5096,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u52 Z2555 52),(R Z6130 u98 98),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3303,(R (R Z7104 u21 21) u85 85),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,Z7278,(R u1 Z43 1)⟩,⟨Z1114,Z4436,Z1114,Z1114⟩,⟨(R u101 Z1996 101),Z5372,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2824,(R (R Z6429 u21 21) u85 85),Z2824,Z2824⟩⟩,⟨⟨Z406,Z3841,Z7510,Z406⟩,⟨Z1307,Z4582,Z1307,Z1307⟩,⟨(R u108 Z2262 108),Z5544,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2980 121),(R Z6891 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z647,Z4140,(R Z7649 u98 98),Z647⟩,⟨(R u94 Z1527 94),Z4706,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2406,(R Z5813 u56 56),Z2406,Z2406⟩,⟨(R u94 Z3204 94),Z7006,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4274,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5152,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2600 52),(R Z6196 u98 98),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3322,Z7139,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3663,Z7318,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1169 u21 21),Z4472,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u121 Z2106 121),(R Z5408 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2857,(R Z6534 u98 98),Z2857,Z2857⟩⟩,⟨⟨Z481,Z3880,(R Z7544 u104 104),Z481⟩,⟨(R u27 Z1367 27),Z4612,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u37 Z2284 37),(R Z5698 u56 56),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u108 Z3090 108),Z6912,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u16 Z686 16),(R Z4174 u56 56),Z7685,(R u16 Z686 16)⟩,⟨(R u94 Z1543 94),Z4914,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2434,(R Z5869 u56 56),Z2434,Z2434⟩,⟨Z3252,Z7039,Z3252,Z3252⟩⟩,⟨⟨Z907,Z4306,Z907,Z907⟩,⟨Z1811,Z5178,Z1811,Z1811⟩,⟨(R u52 Z2661 52),Z6237,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3384,(R Z7178 u98 98),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3475,(R (R Z7222 u21 21) u85 85),(R u1 Z7 1)⟩,⟨(R u27 Z945 27),Z4360,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1892 101),Z5219,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2753,(R (R Z6352 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z191 68),Z3742,(R Z7357 u98 98),(R u68 Z191 68)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4524,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2162,Z5471,Z2162,Z2162⟩,⟨(R u121 Z2935 121),Z6590,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4080,(R (R (R (R Z7589 u21 21) u85 85) u98 98) u104 104),(R u27 Z522 27)⟩,⟨Z1394,Z4652,Z1394,Z1394⟩,⟨Z2341,(R Z5757 u56 56),Z2341,Z2341⟩,⟨Z3155,Z6953,Z3155,Z3155⟩⟩,⟨⟨(R u16 Z734 16),Z4218,(R Z7770 u104 104),(R u16 Z734 16)⟩,⟨(R u27 Z1572 27),Z5078,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2516 121),Z6082,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3291,Z7086,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3566,(R Z7255 u98 98),(R u65 Z27 65)⟩,⟨(R u52 Z1007 52),(R Z4408 u56 56),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1958,Z5315,Z1958,Z1958⟩,⟨Z2795,(R (R Z6402 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨(R Z321 u8 8),Z3810,(R (R (R Z7491 u21 21) u85 85) u98 98),(R Z321 u8 8)⟩,⟨(R u72 Z1246 72),Z4560,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u108 Z2250 108),(R Z5495 u56 56),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2952 57),Z6656,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4114,(R (R (R Z7611 u21 21) u85 85) u104 104),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u91 Z1426 91),(R Z4680 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2378,(R Z5784 u56 56),Z2378,Z2378⟩,⟨Z3192,Z6977,Z3192,Z3192⟩⟩,⟨⟨Z776,Z4250,(R Z7810 u104 104),Z776⟩,⟨(R u16 Z1626 16),Z5101,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2574,Z6146,Z2574,Z2574⟩,⟨Z3307,(R Z7110 u104 104),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3616,Z7284,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1134,Z4448,Z1134,Z1134⟩,⟨(R u101 Z2000 101),Z5379,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2831 u56 56),(R (R Z6441 u21 21) u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3860,(R Z7526 u98 98),(R u65 Z437 65)⟩,⟨(R Z1330 u30 30),Z4587,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2266 108),(R Z5568 u56 56),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6896,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z668,Z4148,Z7655,Z668⟩,⟨(R u94 Z1531 94),(R Z4714 u56 56),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2415,Z5841,Z2415,Z2415⟩,⟨Z3225,(R Z7011 u104 104),Z3225,Z3225⟩⟩,⟨⟨(R u65 Z859 65),Z4282,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5156,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2639,(R Z6202 u104 104),Z2639,Z2639⟩,⟨Z3337,(R Z7146 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3689,(R (R (R Z7324 u21 21) u85 85) u104 104),(R u65 Z125 65)⟩,⟨Z1183,Z4488,Z1183,Z1183⟩,⟨Z2122,(R Z5414 u56 56),Z2122,Z2122⟩,⟨Z2894,(R Z6545 u98 98),Z2894,Z2894⟩⟩,⟨⟨Z486,Z3885,Z7555,Z486⟩,⟨(R u27 Z1377 27),Z4620,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2294 37),Z5711,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3105,Z6918,Z3105,Z3105⟩⟩,⟨⟨Z704,Z4182,(R Z7738 u98 98),Z704⟩,⟨(R u94 Z1547 94),Z4960,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u16 Z2439 16),Z6030,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3260,Z7044,Z3260,Z3260⟩⟩,⟨⟨Z913,Z4318,Z913,Z913⟩,⟨Z1815,Z5182,Z1815,Z1815⟩,⟨(R (R u52 Z2669 52) u56 56),Z6245,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,⟨Z3390,Z7186,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3508,(R Z7228 u98 98),(R u1 Z11 1)⟩,⟨(R u91 Z970 91),Z4368,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1896 101),(R Z5264 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2771,Z6368,Z2771,Z2771⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3749,Z7367,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u72 Z1233 72),Z4532,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2188,(R Z5477 u56 56),Z2188,Z2188⟩,⟨(R u121 Z2940 121),Z6600,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4090,(R (R (R Z7595 u21 21) u85 85) u98 98),(R u91 Z546 91)⟩,⟨(R u27 Z1398 27),(R Z4658 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2350 u38 38),(R Z5770 u56 56),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3166,Z6958,Z3166,Z3166⟩⟩,⟨⟨Z761,Z4226,(R Z7775 u104 104),Z761⟩,⟨(R u91 Z1586 91),Z5083,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2529 121),Z6100,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3295,Z7092,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,Z7262,(R u65 Z31 65)⟩,⟨(R u68 Z1027 68),Z4416,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1962 37),Z5325,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2800,(R (R Z6414 u21 21) u85 85),Z2800,Z2800⟩⟩,⟨⟨(R u72 Z334 72),Z3816,(R (R Z7496 u21 21) u85 85),(R u72 Z334 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4568,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2254 108),(R Z5504 u56 56),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2956 57),Z6672,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4122,(R (R Z7622 u21 21) u85 85),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1446,Z4688,Z1446,Z1446⟩,⟨Z2382,Z5788,Z2382,Z2382⟩,⟨Z3196,(R Z6995 u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u16 Z783 16),Z4258,Z7834,(R u16 Z783 16)⟩,⟨Z1641,Z5112,Z1641,Z1641⟩,⟨(R (R Z2590 u98 98) u116 116),Z6166,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3311,Z7116,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R (R Z7307 u21 21) u85 85),(R u65 Z69 65)⟩,⟨(R u94 Z1139 94),(R Z4456 u56 56),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5388,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2840,Z6457,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z450 65),Z3864,(R Z7531 u104 104),(R u65 Z450 65)⟩,⟨Z1347,Z4596,Z1347,Z1347⟩,⟨(R u108 Z2270 108),(R Z5581 u56 56),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6901,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 Z672 16),Z4156,(R Z7662 u104 104),(R u16 Z672 16)⟩,⟨(R u94 Z1535 94),(R Z4720 u56 56),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2424,Z5850,Z2424,Z2424⟩,⟨Z3234,Z7022,Z3234,Z3234⟩⟩,⟨⟨Z883,Z4290,Z883,Z883⟩,⟨(R Z1735 u38 38),Z5163,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2645 u116 116),Z6212,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3343,Z7160,Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3694,(R (R Z7330 u21 21) u85 85),(R u65 Z130 65)⟩,⟨(R Z1195 u85 85),(R Z4498 u56 56),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2135,(R Z5450 u56 56),Z2135,Z2135⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z6558 u98 98),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z498,Z4050,Z7560,Z498⟩,⟨(R u91 Z1381 91),Z4628,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2307 101),Z5735,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3112 57),Z6923,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u94 Z714 94),Z4190,(R (R Z7743 u98 98) u104 104),(R u94 Z714 94)⟩,⟨(R u94 Z1551 94),Z5020,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2449,Z6040,Z2449,Z2449⟩,⟨Z3265,Z7050,Z3265,Z3265⟩⟩,⟨⟨Z924,Z4332,Z924,Z924⟩,⟨(R u52 Z1821 52),(R Z5188 u56 56),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2700,Z6258,Z2700,Z2700⟩,⟨Z3432,(R Z7205 u98 98),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,Z7233,(R u65 Z19 65)⟩,⟨(R u91 Z979 91),Z4388,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1901 101),(R Z5294 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6377,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3756,(R Z7372 u104 104),(R (R Z269 u8 8) u38 38)⟩,⟨(R u72 Z1237 72),(R Z4540 u56 56),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u108 Z2197 108),Z5481,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2944 121),(R Z6612 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4098,(R (R Z7600 u21 21) u85 85),(R u91 Z557 91)⟩,⟨(R u27 Z1402 27),Z4664,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2355 u38 38),Z5774,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3180 u30 30),(R (R (R Z6963 u21 21) u85 85) u104 104),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z766,Z4234,Z7789,Z766⟩,⟨(R u91 Z1596 91),Z5087,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2544 52),Z6106,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3299,(R (R Z7098 u21 21) u85 85),Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R Z7267 u104 104),Z35⟩,⟨Z1095,Z4428,Z1095,Z1095⟩,⟨(R u37 Z1972 37),Z5341,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2804,(R (R (R Z6419 u21 21) u85 85) u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u72 Z382 72),Z3833,(R Z7502 u98 98),(R u72 Z382 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4574 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2258 108),Z5508,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2976 121),Z6885,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z640,Z4130,(R Z7643 u98 98),Z640⟩,⟨(R u94 Z1476 94),Z4698,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2394,Z5805,Z2394,Z2394⟩,⟨(R u94 Z3200 94),(R Z7000 u98 98),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R u16 Z790 16),Z4266,Z7848,(R u16 Z790 16)⟩,⟨Z1650,(R Z5144 u56 56),Z1650,Z1650⟩,⟨Z2594,(R (R Z6181 u21 21) u85 85),Z2594,Z2594⟩,⟨Z3315,(R Z7132 u98 98),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,(R Z7312 u104 104),(R u1 Z101 1)⟩,⟨Z1148,Z4464,Z1148,Z1148⟩,⟨(R u121 Z2093 121),Z5402,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2853,Z6481,Z2853,Z2853⟩⟩,⟨⟨Z472,Z3874,Z7537,Z472⟩,⟨Z1357,Z4604,Z1357,Z1357⟩,⟨(R u108 Z2274 108),Z5616,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3052,(R Z6907 u98 98),Z3052,Z3052⟩⟩,⟨⟨Z678,Z4166,Z7675,Z678⟩,⟨(R u94 Z1539 94),Z4728,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2430,Z5854,Z2430,Z2430⟩,⟨Z3241,Z7028,Z3241,Z3241⟩⟩,⟨⟨Z901,(R Z4298 u56 56),Z901,Z901⟩,⟨Z1786,Z5172,Z1786,Z1786⟩,⟨(R u52 Z2651 52),Z6222,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3376,Z7171,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3713,(R Z7335 u104 104),(R u68 Z175 68)⟩,⟨Z1199,Z4506,Z1199,Z1199⟩,⟨(R Z2141 u44 44),Z5458,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2915 57),(R Z6568 u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z506,Z4058,(R (R Z7569 u21 21) u85 85),Z506⟩,⟨(R u91 Z1385 91),(R Z4636 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2316 101),Z5740,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3132 121),Z6929,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z719 u80 80),Z4200,(R Z7754 u98 98),(R Z719 u80 80)⟩,⟨(R u27 Z1558 27),Z5066,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2462 108),(R (R Z6051 u21 21) u85 85),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3271,(R (R Z7055 u21 21) u85 85),Z3271,Z3271⟩⟩,⟨⟨Z930,Z4344,Z930,Z930⟩,⟨(R u37 Z1879 37),Z5193,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2712 37),(R Z6264 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3441,Z7210,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3469,(R (R Z7218 u21 21) u85 85),(R u1 Z4 1)⟩,⟨Z935,(R Z4354 u56 56),Z935,Z935⟩,⟨(R u101 Z1889 101),Z5215,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2734 101),Z6282,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u72 (R u68 Z185 68) 72),Z3722,(R Z7353 u98 98),(R u72 (R u68 Z185 68) 72)⟩,⟨Z1206,Z4518,Z1206,Z1206⟩,⟨(R u108 Z2155 108),Z5466,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2932 121),Z6580,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z511,Z4070,(R (R Z7576 u21 21) u85 85),Z511⟩,⟨(R u91 Z1391 91),Z4646,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2329,Z5751,Z2329,Z2329⟩,⟨(R u121 Z3143 121),(R Z6949 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4212,(R Z7762 u98 98),(R u16 Z729 16)⟩,⟨(R u27 Z1566 27),Z5073,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2490 57),(R Z6070 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3283,(R (R Z7082 u21 21) u85 85),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3550,(R Z7251 u98 98),(R u65 Z24 65)⟩,⟨Z1000,Z4402,Z1000,Z1000⟩,⟨(R u101 Z1940 101),(R Z5307 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2792,Z6392,Z2792,Z2792⟩⟩,⟨⟨(R u72 Z289 72),Z3799,Z7387,(R u72 Z289 72)⟩,⟨(R u72 Z1243 72),Z4550,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u108 Z2205 108),Z5492,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2949 57),(R Z6626 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z4108 u56 56),(R (R (R Z7607 u21 21) u85 85) u104 104),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1423 91),Z4674,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2374,Z5780,Z2374,Z2374⟩,⟨Z3186,(R (R Z6970 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨(R Z773 u80 80),Z4244,(R Z7806 u104 104),(R Z773 u80 80)⟩,⟨(R u16 Z1616 16),(R Z5098 u56 56),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u52 Z2557 52),(R Z6132 u98 98),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3304,(R (R Z7105 u21 21) u85 85),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,Z7280,(R u1 Z44 1)⟩,⟨(R (R Z1116 u21 21) u30 30),Z4442,(R (R Z1116 u21 21) u30 30),(R (R Z1116 u21 21) u30 30)⟩,⟨(R u101 Z1997 101),Z5376,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2827 u56 56),(R (R Z6430 u21 21) u85 85),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u1 Z411 1),Z3854,(R Z7522 u98 98),(R u1 Z411 1)⟩,⟨Z1321,Z4584,Z1321,Z1321⟩,⟨(R u108 Z2263 108),(R Z5547 u56 56),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2981 121),Z6892,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z657,Z4142,(R Z7650 u98 98),Z657⟩,⟨(R u94 Z1528 94),Z4708,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2407,Z5814,Z2407,Z2407⟩,⟨Z3205,Z7007,Z3205,Z3205⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4276,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5153 u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2601 52),Z6197,(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3326,Z7142,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3666,(R (R Z7320 u21 21) u85 85),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1170 u21 21),Z4476,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2109 121),Z5409,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2858,(R Z6536 u98 98),Z2858,Z2858⟩⟩,⟨⟨Z483,Z3881,(R Z7545 u104 104),Z483⟩,⟨(R u27 Z1368 27),Z4614,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2285 37),(R Z5702 u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u108 Z3094 108),Z6914,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z689,(R Z4176 u56 56),(R (R Z7733 u98 98) u104 104),Z689⟩,⟨(R u94 Z1544 94),(R Z4917 u56 56),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2435,(R Z5870 u56 56),Z2435,Z2435⟩,⟨Z3257,(R (R Z7040 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨Z908,Z4308,Z908,Z908⟩,⟨Z1812,(R Z5179 u56 56),Z1812,Z1812⟩,⟨(R u52 Z2662 52),Z6238,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3385,(R Z7180 u104 104),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3489,(R (R Z7224 u21 21) u85 85),(R u1 Z8 1)⟩,⟨(R u27 Z954 27),Z4362,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1893 101),Z5221,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2758,(R Z6362 u98 98),Z2758,Z2758⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3743,(R Z7360 u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4526,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2168 u98 98),Z5472,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2936 121),Z6594,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4084,(R (R (R Z7591 u21 21) u85 85) u98 98),(R u27 Z531 27)⟩,⟨(R u27 Z1395 27),Z4654,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2342,Z5759,Z2342,Z2342⟩,⟨Z3158,Z6954,Z3158,Z3158⟩⟩,⟨⟨Z737,Z4220,(R Z7771 u104 104),Z737⟩,⟨(R u91 Z1580 91),Z5079,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2519 121),Z6084,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3292,(R Z7087 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3569,(R Z7256 u98 98),(R u65 Z28 65)⟩,⟨(R Z1010 u4 4),Z4410,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u37 Z1959 37),Z5318,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2796,(R (R (R Z6410 u21 21) u85 85) u98 98),Z2796,Z2796⟩⟩,⟨⟨(R Z322 u8 8),Z3811,(R (R Z7492 u21 21) u85 85),(R Z322 u8 8)⟩,⟨(R u72 Z1247 72),Z4562,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u108 Z2251 108),Z5496,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2953 57),Z6662,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z605 68),Z4116,(R (R Z7618 u21 21) u85 85),(R u68 Z605 68)⟩,⟨(R u91 Z1427 91),Z4682,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2379,(R Z5785 u56 56),Z2379,Z2379⟩,⟨(R u94 Z3193 94),Z6980,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u16 Z778 16),Z4252,(R Z7811 u104 104),(R u16 Z778 16)⟩,⟨(R Z1628 u30 30),Z5105,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2585,Z6150,Z2585,Z2585⟩,⟨Z3308,Z7112,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3619,Z7285,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u94 Z1135 94),Z4450,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R (R Z2032 u38 38) u56 56),Z5381,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2834,(R (R Z6442 u21 21) u85 85),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R Z7528 u98 98),(R u65 Z441 65)⟩,⟨Z1331,Z4588,Z1331,Z1331⟩,⟨(R u108 Z2267 108),Z5569,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6898,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z669,Z4150,Z7657,Z669⟩,⟨(R u94 Z1532 94),(R Z4716 u56 56),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2416,(R Z5847 u56 56),Z2416,Z2416⟩,⟨Z3231,(R Z7013 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z866 65),Z4284,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1726,Z5159,Z1726,Z1726⟩,⟨(R Z2641 u116 116),(R Z6204 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3339,(R Z7147 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3690,(R (R Z7326 u21 21) u85 85),(R u65 Z126 65)⟩,⟨Z1184,Z4490,Z1184,Z1184⟩,⟨Z2124,Z5415,Z2124,Z2124⟩,⟨Z2900,(R Z6546 u98 98),Z2900,Z2900⟩⟩,⟨⟨Z488,Z3886,Z7556,Z488⟩,⟨(R u91 Z1378 91),Z4622,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2296 37),(R Z5713 u56 56),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3106 57),(R (R Z6919 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u94 Z705 94),Z4184,(R Z7739 u98 98),(R u94 Z705 94)⟩,⟨(R u94 Z1548 94),Z4988,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2443,Z6032,Z2443,Z2443⟩,⟨Z3262,(R Z7045 u104 104),Z3262,Z3262⟩⟩,⟨⟨Z918,Z4320,Z918,Z918⟩,⟨Z1817,(R Z5183 u56 56),Z1817,Z1817⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z6254 u98 98),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3413,Z7187,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3512,Z7229,(R u1 Z15 1)⟩,⟨(R u91 Z971 91),Z4372,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1897 101),(R Z5273 u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6369 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3750,Z7368,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1234,Z4534,Z1234,Z1234⟩,⟨(R Z2193 u44 44),Z5478,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2941 121),(R Z6605 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4092,(R (R (R Z7596 u21 21) u85 85) u98 98),(R u91 Z548 91)⟩,⟨(R u27 Z1399 27),(R Z4659 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2351 u38 38),Z5771,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3172,(R (R Z6959 u21 21) u85 85),Z3172,Z3172⟩⟩,⟨⟨Z763,Z4228,Z7784,Z763⟩,⟨(R u91 Z1590 91),(R Z5084 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2532 121),Z6101,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3296,Z7094,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z7263,(R u65 Z32 65)⟩,⟨(R u68 Z1029 68),Z4420,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1969 37),Z5326,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2801,(R (R Z6416 u21 21) u85 85),Z2801,Z2801⟩⟩,⟨⟨(R u72 Z335 72),Z3823,(R (R Z7498 u21 21) u85 85),(R u72 Z335 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4570,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2255 108),(R Z5505 u56 56),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2973 121),Z6678,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z618,Z4124,(R (R Z7624 u21 21) u85 85),Z618⟩,⟨Z1447,Z4690,Z1447,Z1447⟩,⟨Z2388,Z5796,Z2388,Z2388⟩,⟨(R u94 Z3197 94),(R Z6996 u98 98),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨(R u16 Z784 16),Z4260,Z7835,(R u16 Z784 16)⟩,⟨(R u94 Z1643 94),(R Z5134 u56 56),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R (R Z2591 u98 98) u116 116),Z6172,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3312,(R Z7128 u98 98),Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z7308,Z88⟩,⟨Z1140,Z4458,Z1140,Z1140⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z5399 u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2841,Z6460,Z2841,Z2841⟩⟩,⟨⟨Z455,Z3866,Z7533,Z455⟩,⟨(R u94 Z1350 94),Z4598,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u108 Z2271 108),(R Z5582 u56 56),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6903,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z673 16),Z4160,(R Z7664 u104 104),(R u16 Z673 16)⟩,⟨(R u94 Z1536 94),Z4722,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2427,Z5851,Z2427,Z2427⟩,⟨Z3237,Z7024,Z3237,Z3237⟩⟩,⟨⟨Z894,Z4292,Z894,Z894⟩,⟨(R Z1737 u38 38),Z5165,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2646,Z6213,Z2646,Z2646⟩,⟨Z3372,Z7161,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z3696,(R (R Z7331 u21 21) u85 85),(R u72 (R u68 Z172 68) 72)⟩,⟨(R Z1196 u85 85),(R Z4500 u56 56),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2137,Z5451,Z2137,Z2137⟩,⟨(R Z2909 u104 104),(R Z6561 u98 98),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z499,Z4052,Z7564,Z499⟩,⟨(R u91 Z1382 91),Z4630,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2310 101),Z5736,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3116 57),(R Z6924 u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z715,Z4192,(R (R Z7745 u98 98) u104 104),Z715⟩,⟨(R u94 Z1552 94),(R Z5038 u56 56),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u16 Z2450 16),Z6048,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3267,Z7051,Z3267,Z3267⟩⟩,⟨⟨Z925,Z4336,Z925,Z925⟩,⟨(R u52 Z1824 52),(R Z5189 u56 56),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u37 Z2703 37),Z6260,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3433,Z7206,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,Z7235,(R u65 Z20 65)⟩,⟨(R u91 Z980 91),Z4394,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1902 101),Z5295,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2780,Z6378,Z2780,Z2780⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3757,(R Z7374 u104 104),(R (R Z270 u8 8) u38 38)⟩,⟨(R u72 Z1239 72),Z4542,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u108 Z2198 108),Z5485,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2945 121),(R Z6618 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4100,(R (R Z7602 u21 21) u85 85),(R u91 Z558 91)⟩,⟨(R u27 Z1403 27),Z4666,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2359,(R Z5775 u56 56),Z2359,Z2359⟩,⟨(R Z3181 u30 30),(R (R Z6965 u21 21) u85 85),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z768,Z4236,Z7790,Z768⟩,⟨(R u91 Z1597 91),Z5090,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2548,Z6116,Z2548,Z2548⟩,⟨Z3300,(R (R (R Z7099 u21 21) u85 85) u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R Z7269 u104 104),(R u1 Z40 1)⟩,⟨Z1107,Z4430,Z1107,Z1107⟩,⟨(R u37 Z1973 37),(R Z5359 u56 56),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2805,(R (R (R Z6420 u21 21) u85 85) u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u72 (R u68 Z385 68) 72),Z3835,(R Z7504 u104 104),(R u72 (R u68 Z385 68) 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4576 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2259 108),(R Z5528 u56 56),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2977 121),Z6887,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z642,Z4132,(R (R Z7644 u98 98) u104 104),Z642⟩,⟨(R u94 Z1477 94),Z4700,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2401,(R Z5807 u56 56),Z2401,Z2401⟩,⟨Z3201,(R Z7001 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u16 Z793 16),Z4268,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1657 u80 80),Z5148,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u52 Z2595 52),(R (R Z6182 u21 21) u85 85),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3316,(R Z7134 u98 98),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,Z7314,(R u1 Z103 1)⟩,⟨Z1157,Z4466,Z1157,Z1157⟩,⟨(R u121 Z2096 121),Z5403,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2854,Z6483,Z2854,Z2854⟩⟩,⟨⟨Z475,Z3875,(R Z7540 u104 104),Z475⟩,⟨(R u27 Z1362 27),(R Z4606 u56 56),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2275 108),Z5671,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u52 Z3063 52),Z6908,(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨Z680,Z4168,Z7676,Z680⟩,⟨(R u94 Z1540 94),Z4730,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2431,(R Z5857 u56 56),Z2431,Z2431⟩,⟨Z3245,Z7029,Z3245,Z3245⟩⟩,⟨⟨Z903,(R Z4300 u56 56),Z903,Z903⟩,⟨Z1787,(R Z5174 u56 56),Z1787,Z1787⟩,⟨(R u52 Z2655 52),Z6224,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3378,Z7174,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z3715,Z7337,(R u72 (R u68 Z178 68) 72)⟩,⟨(R Z1200 u85 85),Z4508,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2143 u44 44),Z5461,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2924 57),(R Z6569 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z507,Z4060,(R (R (R Z7570 u21 21) u85 85) u104 104),Z507⟩,⟨(R u91 Z1387 91),Z4638,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2317 101),(R Z5747 u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3136 121),Z6930,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z724,Z4202,(R Z7756 u98 98),Z724⟩,⟨(R u27 Z1559 27),Z5067,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2464,(R (R Z6052 u21 21) u85 85),Z2464,Z2464⟩,⟨Z3274,(R Z7058 u98 98),Z3274,Z3274⟩⟩,⟨⟨Z931,Z4346,Z931,Z931⟩,⟨(R u37 Z1880 37),(R Z5204 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2714 37),Z6269,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3443,Z7212,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3470,(R (R (R Z7219 u21 21) u85 85) u104 104),(R u1 Z5 1)⟩,⟨Z936,(R Z4356 u56 56),Z936,Z936⟩,⟨(R u101 Z1890 101),Z5216,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2738 101),(R (R Z6349 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u72 (R u68 Z186 68) 72),Z3724,(R (R Z7354 u98 98) u104 104),(R u72 (R u68 Z186 68) 72)⟩,⟨Z1212,Z4520,Z1212,Z1212⟩,⟨(R u108 Z2156 108),Z5467,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2933 121),Z6582,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z512,Z4072,(R (R Z7577 u21 21) u85 85),Z512⟩,⟨(R u91 Z1392 91),Z4648,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2330,Z5752,Z2330,Z2330⟩,⟨(R u121 Z3144 121),Z6950,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z732 16),Z4214,(R Z7766 u98 98),(R u16 Z732 16)⟩,⟨(R u27 Z1570 27),Z5074,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2493 57),(R Z6072 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R Z3288 u56 56),Z7083,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3563,(R Z7252 u98 98),(R u65 Z25 65)⟩,⟨(R u52 Z1002 52),Z4404,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1941 101),(R Z5308 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2793,Z6398,Z2793,Z2793⟩⟩,⟨⟨Z298,Z3803,Z7390,Z298⟩,⟨(R u72 Z1244 72),Z4552,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2211,Z5493,Z2211,Z2211⟩,⟨(R u57 Z2950 57),(R Z6628 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z593 68),Z4110,(R (R (R Z7609 u21 21) u85 85) u104 104),(R u68 Z593 68)⟩,⟨(R u91 Z1424 91),Z4676,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2376,Z5782,Z2376,Z2376⟩,⟨Z3187,(R Z6972 u98 98),Z3187,Z3187⟩⟩,⟨⟨(R Z774 u80 80),Z4246,(R Z7807 u104 104),(R Z774 u80 80)⟩,⟨(R u16 Z1623 16),Z5099,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2560,Z6134,Z2560,Z2560⟩,⟨Z3305,(R Z7108 u98 98),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,Z7281,(R u1 Z45 1)⟩,⟨(R (R Z1120 u21 21) u30 30),Z4444,(R (R Z1120 u21 21) u30 30),(R (R Z1120 u21 21) u30 30)⟩,⟨(R u101 Z1998 101),Z5377,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2829 u56 56),(R (R Z6432 u21 21) u85 85),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u1 Z417 1),Z3858,(R (R Z7523 u98 98) u104 104),(R u1 Z417 1)⟩,⟨(R Z1328 u30 30),Z4585,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u108 Z2264 108),Z5550,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2982 121),(R Z6893 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z665,Z4144,(R Z7652 u104 104),Z665⟩,⟨(R u94 Z1529 94),(R Z4710 u56 56),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2411,(R Z5819 u56 56),Z2411,Z2411⟩,⟨Z3211,Z7008,Z3211,Z3211⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4278,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5154,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2604 52),Z6200,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3331,Z7143,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3668,(R (R (R Z7322 u21 21) u85 85) u98 98),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1173,Z4480,Z1173,Z1173⟩,⟨Z2112,(R Z5412 u56 56),Z2112,Z2112⟩,⟨Z2887,(R (R Z6538 u98 98) u104 104),Z2887,Z2887⟩⟩,⟨⟨Z484,Z3882,Z7552,Z484⟩,⟨(R u27 Z1369 27),Z4616,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u37 Z2290 37),(R Z5703 u56 56),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u108 Z3097 108),Z6915,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z702,Z4178,(R Z7735 u98 98),Z702⟩,⟨(R u94 Z1545 94),Z4924,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2437,(R Z5871 u56 56),Z2437,Z2437⟩,⟨Z3258,Z7041,Z3258,Z3258⟩⟩,⟨⟨Z909,Z4310,Z909,Z909⟩,⟨Z1813,Z5180,Z1813,Z1813⟩,⟨(R u52 Z2663 52),(R (R Z6241 u21 21) u85 85),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3386,Z7182,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R (R Z7225 u21 21) u85 85),(R u1 Z9 1)⟩,⟨(R u91 Z964 91),Z4364,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1894 101),(R Z5231 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2760,(R Z6364 u98 98),Z2760,Z2760⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3745,(R Z7361 u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4528,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2170,Z5473,Z2170,Z2170⟩,⟨(R u121 Z2937 121),Z6596,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4086,(R (R (R Z7592 u21 21) u85 85) u98 98),(R u91 Z541 91)⟩,⟨(R u27 Z1396 27),Z4656,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2345,Z5760,Z2345,Z2345⟩,⟨Z3160,Z6956,Z3160,Z3160⟩⟩,⟨⟨Z739,Z4222,(R Z7773 u104 104),Z739⟩,⟨(R u91 Z1584 91),Z5081,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2523 121),Z6096,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3293,Z7089,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3570,(R Z7257 u104 104),(R u65 Z29 65)⟩,⟨(R u68 Z1018 68),Z4412,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1960 37),Z5321,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2797,(R (R (R Z6412 u21 21) u85 85) u98 98),Z2797,Z2797⟩⟩,⟨⟨(R Z323 u8 8),Z3813,(R (R (R Z7493 u21 21) u85 85) u104 104),(R Z323 u8 8)⟩,⟨Z1249,Z4564,Z1249,Z1249⟩,⟨(R u108 Z2252 108),(R Z5499 u56 56),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2954 57),Z6664,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4118,(R (R Z7620 u21 21) u85 85),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u91 Z1429 91),Z4684,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2380,Z5786,Z2380,Z2380⟩,⟨(R u94 Z3194 94),(R Z6992 u98 98),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u16 Z780 16),Z4254,(R Z7816 u104 104),(R u16 Z780 16)⟩,⟨(R u94 Z1634 94),Z5107,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R (R Z2588 u98 98) u116 116),Z6152,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3309,Z7113,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,Z7286,(R u65 Z66 65)⟩,⟨(R u94 Z1136 94),Z4452,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5383,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2837,(R (R Z6446 u21 21) u85 85),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z443 65),Z3862,(R Z7529 u98 98),(R u65 Z443 65)⟩,⟨(R u94 Z1344 94),Z4592,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u108 Z2268 108),Z5570,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6899,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z670,Z4152,Z7658,Z670⟩,⟨(R u94 Z1533 94),(R Z4718 u56 56),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2418,(R Z5848 u56 56),Z2418,Z2418⟩,⟨Z3232,(R Z7014 u104 104),Z3232,Z3232⟩⟩,⟨⟨(R u65 Z872 65),Z4286,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1733 u38 38),(R Z5161 u56 56),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2642 u116 116),Z6209,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3340,(R Z7150 u104 104),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3691,(R (R Z7327 u21 21) u85 85),(R u65 Z127 65)⟩,⟨Z1193,Z4492,Z1193,Z1193⟩,⟨Z2126,Z5417,Z2126,Z2126⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6550 u98 98),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z492,Z3891,Z7558,Z492⟩,⟨(R u91 Z1379 91),Z4624,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2299,Z5716,Z2299,Z2299⟩,⟨(R u57 Z3110 57),Z6920,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z706,Z4186,(R Z7740 u98 98),Z706⟩,⟨(R u94 Z1549 94),Z5005,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u16 Z2444 16),Z6036,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3263,Z7047,Z3263,Z3263⟩⟩,⟨⟨Z920,Z4326,Z920,Z920⟩,⟨Z1818,Z5184,Z1818,Z1818⟩,⟨(R (R u52 Z2672 52) u56 56),(R Z6256 u98 98),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,⟨Z3415,(R (R Z7202 u21 21) u85 85),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3527,(R Z7230 u104 104),(R u1 Z16 1)⟩,⟨(R u91 Z973 91),Z4380,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1898 101),Z5276,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6370 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3752,Z7369,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u72 Z1235 72),Z4536,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2194 u44 44),Z5479,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2942 121),(R Z6608 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4094,(R (R (R Z7597 u21 21) u85 85) u104 104),(R u91 Z550 91)⟩,⟨(R u27 Z1400 27),(R Z4660 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2353 u38 38),Z5772,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3175,(R (R (R Z6961 u21 21) u85 85) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z764,Z4230,Z7785,Z764⟩,⟨(R u91 Z1591 91),Z5085,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2537,Z6102,Z2537,Z2537⟩,⟨Z3297,(R (R Z7095 u21 21) u85 85),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3578,Z7264,(R u65 Z33 65)⟩,⟨(R u68 Z1032 68),Z4424,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1970 37),Z5333,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2802,(R (R (R Z6417 u21 21) u85 85) u104 104),Z2802,Z2802⟩⟩,⟨⟨Z352,Z3824,(R (R Z7499 u21 21) u85 85),Z352⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4572,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2256 108),Z5506,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2974 121),Z6686,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z621,Z4126,(R (R Z7625 u21 21) u85 85),Z621⟩,⟨(R (R Z1469 u21 21) u30 30),Z4692,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2389,Z5797,Z2389,Z2389⟩,⟨Z3198,(R Z6998 u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u16 Z787 16),Z4262,Z7836,(R u16 Z787 16)⟩,⟨(R u94 Z1645 94),Z5135,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2592 u98 98),Z6178,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3313,(R (R Z7129 u98 98) u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3637,(R Z7310 u98 98),(R u1 Z99 1)⟩,⟨(R u94 Z1141 94),Z4460,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u57 Z2067 57),Z5400,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2845,Z6472,Z2845,Z2845⟩⟩,⟨⟨Z459,Z3868,Z7534,Z459⟩,⟨(R u94 Z1351 94),Z4600,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u108 Z2272 108),Z5587,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6904 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4162,(R Z7665 u104 104),(R u16 Z675 16)⟩,⟨(R u94 Z1537 94),Z4724,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2428,Z5852,Z2428,Z2428⟩,⟨Z3239,Z7025,Z3239,Z3239⟩⟩,⟨⟨Z896,Z4294,Z896,Z896⟩,⟨Z1765,(R Z5168 u56 56),Z1765,Z1765⟩,⟨(R u52 Z2649 52),Z6214,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3373,Z7164,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),Z3707,(R Z7333 u98 98),(R u72 (R u68 Z173 68) 72)⟩,⟨(R Z1197 u85 85),Z4502,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2138 u44 44),Z5453,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z6564 u98 98),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z501,Z4054,Z7565,Z501⟩,⟨(R u91 Z1383 91),Z4632,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2311 101),Z5737,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3118 57),Z6926,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u94 Z716 94),Z4194,(R (R Z7746 u98 98) u104 104),(R u94 Z716 94)⟩,⟨Z1553,(R Z5043 u56 56),Z1553,Z1553⟩,⟨(R u16 Z2451 16),(R (R Z6049 u21 21) u85 85),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3268,Z7052,Z3268,Z3268⟩⟩,⟨⟨Z927,Z4340,Z927,Z927⟩,⟨(R u52 Z1830 52),Z5190,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u37 Z2706 37),(R Z6261 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3437,(R Z7207 u104 104),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3539,Z7236,(R u65 Z21 65)⟩,⟨(R u91 Z982 91),Z4396,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1903 101),Z5296,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2781,Z6380,Z2781,Z2781⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3763,(R Z7375 u104 104),(R (R Z271 u8 8) u38 38)⟩,⟨Z1240,Z4544,Z1240,Z1240⟩,⟨(R u108 Z2200 108),Z5487,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z2946,(R Z6622 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z560,Z4102,(R (R Z7603 u21 21) u85 85),Z560⟩,⟨(R u27 Z1404 27),Z4668,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2367,Z5776,Z2367,Z2367⟩,⟨(R Z3182 u30 30),(R (R Z6966 u21 21) u85 85),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z770,(R Z4238 u56 56),Z7796,Z770⟩,⟨(R u91 Z1598 91),Z5093,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2553 52),(R (R Z6117 u21 21) u85 85),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3301,(R (R Z7101 u21 21) u85 85),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3593,(R Z7270 u104 104),(R u1 Z41 1)⟩,⟨Z1108,Z4432,Z1108,Z1108⟩,⟨(R u37 Z1974 37),Z5366,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2806,(R (R Z6425 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),Z3837,Z7506,(R u72 (R u68 Z391 68) 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4578,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2260 108),Z5529,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2978 121),(R (R Z6888 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z643,Z4134,(R Z7646 u98 98),Z643⟩,⟨(R u94 Z1483 94),Z4702,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2403,(R Z5811 u56 56),Z2403,Z2403⟩,⟨(R u94 Z3202 94),Z7003,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u16 Z796 16),Z4270,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1659,Z5150,Z1659,Z1659⟩,⟨(R u52 Z2597 52),Z6185,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3317,(R Z7135 u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3645,Z7315,(R u1 Z104 1)⟩,⟨Z1158,Z4468,Z1158,Z1158⟩,⟨(R u121 Z2100 121),(R Z5404 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2855,Z6488,Z2855,Z2855⟩⟩,⟨⟨Z478,Z3876,(R Z7541 u104 104),Z478⟩,⟨(R u27 Z1363 27),(R Z4608 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2276,(R Z5676 u56 56),Z2276,Z2276⟩,⟨(R u52 Z3070 52),(R Z6909 u104 104),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u16 Z682 16),Z4170,Z7679,(R u16 Z682 16)⟩,⟨(R u94 Z1541 94),Z4732,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2432,(R Z5863 u56 56),Z2432,Z2432⟩,⟨Z3246,Z7030,Z3246,Z3246⟩⟩,⟨⟨Z905,Z4302,Z905,Z905⟩,⟨Z1788,Z5175,Z1788,Z1788⟩,⟨(R u52 Z2656 52),Z6228,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3380,(R (R Z7175 u21 21) u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z179 68) 72),Z3716,Z7338,(R u72 (R u68 Z179 68) 72)⟩,⟨Z1201,Z4512,Z1201,Z1201⟩,⟨(R u108 Z2144 108),Z5462,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2929 57),(R Z6570 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z508,Z4062,(R (R Z7572 u21 21) u85 85),Z508⟩,⟨(R u91 Z1388 91),Z4640,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2320 101),(R Z5748 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3137 121),Z6931,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z725 16),Z4204,(R Z7757 u98 98),(R u16 Z725 16)⟩,⟨(R u27 Z1560 27),(R Z5069 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2467 108),(R Z6062 u98 98),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3276,(R Z7060 u104 104),Z3276,Z3276⟩⟩,⟨⟨Z932,Z4348,Z932,Z932⟩,⟨(R u37 Z1881 37),Z5209,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2722 u21 21),Z6270,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3446,Z7213,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3472,(R (R Z7221 u21 21) u85 85),(R u1 Z6 1)⟩,⟨(R u27 Z941 27),Z4358,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1891 101),(R Z5218 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2740 101),(R (R Z6350 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u68 Z187 68),Z3739,(R Z7356 u98 98),(R u68 Z187 68)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4522,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2159 108),(R Z5469 u56 56),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2934 121),Z6584,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4078,(R (R (R Z7588 u21 21) u85 85) u98 98),(R u27 Z518 27)⟩,⟨(R u91 Z1393 91),Z4650,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2335,Z5754,Z2335,Z2335⟩,⟨(R u121 Z3150 121),(R Z6951 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z733 16),Z4216,(R Z7768 u98 98),(R u16 Z733 16)⟩,⟨(R u27 Z1571 27),Z5076,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2511,Z6080,Z2511,Z2511⟩,⟨(R Z3289 u56 56),(R Z7085 u98 98),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3564,(R Z7254 u98 98),(R u65 Z26 65)⟩,⟨(R u52 Z1004 52),(R Z4406 u56 56),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z5309 u56 56),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2794,(R (R Z6401 u21 21) u85 85),Z2794,Z2794⟩⟩,⟨⟨Z300,Z3809,(R (R Z7489 u21 21) u85 85),Z300⟩,⟨Z1245,Z4556,Z1245,Z1245⟩,⟨Z2222,Z5494,Z2222,Z2222⟩,⟨(R u57 Z2951 57),Z6654,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4112,(R (R (R Z7610 u21 21) u85 85) u104 104),(R u108 Z595 108)⟩,⟨(R u91 Z1425 91),(R Z4678 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2377,(R Z5783 u56 56),Z2377,Z2377⟩,⟨(R u94 Z3188 94),Z6973,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R Z775 u80 80),Z4248,(R Z7809 u104 104),(R Z775 u80 80)⟩,⟨(R u16 Z1625 16),Z5100,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2561,Z6136,Z2561,Z2561⟩,⟨Z3306,Z7109,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3615,Z7282,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u94 Z1132 94),Z4446,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u101 Z1999 101),(R Z5378 u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2830 u56 56),(R (R Z6438 u21 21) u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3859,(R Z7525 u98 98),(R u65 Z434 65)⟩,⟨(R Z1329 u30 30),Z4586,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2265 108),(R Z5555 u56 56),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z2998,Z6895,Z2998,Z2998⟩⟩,⟨⟨Z666,Z4146,Z7654,Z666⟩,⟨(R u94 Z1530 94),(R Z4712 u56 56),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2414,Z5829,Z2414,Z2414⟩,⟨Z3219,(R Z7010 u104 104),Z3219,Z3219⟩⟩,⟨⟨Z830,Z4280,Z830,Z830⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5155,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2632,(R Z6201 u104 104),Z2632,Z2632⟩,⟨Z3333,Z7144,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3670,(R (R Z7323 u21 21) u85 85),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1181,Z4486,Z1181,Z1181⟩,⟨Z2117,(R Z5413 u56 56),Z2117,Z2117⟩,⟨Z2889,(R (R Z6540 u98 98) u104 104),Z2889,Z2889⟩⟩,⟨⟨Z485,Z3883,Z7554,Z485⟩,⟨(R u27 Z1372 27),Z4618,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2291 37),Z5710,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3100 u116 116),Z6916,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u94 Z703 94),Z4180,(R Z7736 u98 98),(R u94 Z703 94)⟩,⟨(R u94 Z1546 94),(R Z4933 u56 56),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2438,Z5890,Z2438,Z2438⟩,⟨Z3259,(R Z7043 u98 98),Z3259,Z3259⟩⟩,⟨⟨Z911,Z4312,Z911,Z911⟩,⟨Z1814,Z5181,Z1814,Z1814⟩,⟨(R u52 Z2667 52),(R (R Z6242 u21 21) u85 85),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3388,Z7183,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3495,(R (R Z7226 u21 21) u85 85),(R u1 Z10 1)⟩,⟨(R u91 Z967 91),Z4366,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1895 101),Z5251,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2762,Z6366,Z2762,Z2762⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3746,(R Z7362 u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1232,Z4530,Z1232,Z1232⟩,⟨Z2181,Z5474,Z2181,Z2181⟩,⟨(R u121 Z2939 121),Z6598,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4088,(R (R (R Z7594 u21 21) u85 85) u98 98),(R u91 Z544 91)⟩,⟨(R u27 Z1397 27),(R Z4657 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2348,Z5767,Z2348,Z2348⟩,⟨Z3161,Z6957,Z3161,Z3161⟩⟩,⟨⟨Z750,Z4224,(R Z7774 u104 104),Z750⟩,⟨(R u91 Z1585 91),Z5082,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2525 121),Z6098,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3294,Z7090,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,Z7259,(R u65 Z30 65)⟩,⟨(R u68 Z1021 68),Z4414,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1961 37),(R Z5323 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2798,(R (R Z6413 u21 21) u85 85),Z2798,Z2798⟩⟩,⟨⟨(R Z324 u8 8),Z3814,(R (R Z7495 u21 21) u85 85),(R Z324 u8 8)⟩,⟨Z1254,Z4566,Z1254,Z1254⟩,⟨(R u108 Z2253 108),(R Z5503 u56 56),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2955 57),Z6670,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4120,(R (R Z7621 u21 21) u85 85),(R u108 Z607 108)⟩,⟨(R u91 Z1430 91),Z4686,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2381,Z5787,Z2381,Z2381⟩,⟨Z3195,(R (R Z6993 u98 98) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z781 16),Z4256,(R Z7817 u104 104),(R u16 Z781 16)⟩,⟨(R u94 Z1636 94),(R Z5111 u56 56),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R Z2589 u116 116),Z6162,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3310,Z7115,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,Z7290,(R u65 Z67 65)⟩,⟨(R u94 Z1138 94),(R Z4454 u56 56),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z5386 u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2839,(R Z6456 u98 98),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z447 65),Z3863,(R Z7530 u98 98),(R u65 Z447 65)⟩,⟨(R u94 Z1345 94),Z4594,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u108 Z2269 108),Z5571,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6900,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z671,Z4154,(R Z7661 u104 104),Z671⟩,⟨(R u94 Z1534 94),(R Z4719 u56 56),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2420,(R Z5849 u56 56),Z2420,Z2420⟩,⟨Z3233,(R Z7015 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R Z878 u85 85),Z4288,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1734 u38 38),Z5162,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2644 u116 116),Z6211,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3341,Z7158,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3692,(R (R Z7329 u21 21) u85 85),(R u65 Z129 65)⟩,⟨Z1194,Z4494,Z1194,Z1194⟩,⟨Z2134,Z5445,Z2134,Z2134⟩,⟨(R Z2907 u116 116),(R Z6552 u98 98),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z497,Z3962,Z7559,Z497⟩,⟨(R u91 Z1380 91),Z4626,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2304 101),(R Z5734 u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3111 57),(R Z6922 u98 98),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u94 Z707 94),Z4188,(R (R Z7742 u98 98) u104 104),(R u94 Z707 94)⟩,⟨(R u94 Z1550 94),(R Z5017 u56 56),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u16 Z2445 16),Z6038,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3264,Z7048,Z3264,Z3264⟩⟩,⟨⟨Z922,Z4328,Z922,Z922⟩,⟨Z1819,(R Z5187 u56 56),Z1819,Z1819⟩,⟨(R (R u52 Z2673 52) u56 56),Z6257,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨Z3417,Z7203,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3534,Z7232,(R u1 Z18 1)⟩,⟨(R u91 Z977 91),Z4384,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1899 101),(R Z5281 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6372 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z247,Z3754,(R Z7371 u104 104),Z247⟩,⟨Z1236,(R Z4538 u56 56),Z1236,Z1236⟩,⟨(R Z2195 u44 44),Z5480,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2943 121),(R Z6609 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4096,(R (R Z7599 u21 21) u85 85),(R u91 Z554 91)⟩,⟨(R u27 Z1401 27),Z4662,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2354 u38 38),Z5773,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3179,(R (R Z6962 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z765,Z4232,Z7786,Z765⟩,⟨(R u91 Z1592 91),Z5086,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2541,Z6103,Z2541,Z2541⟩,⟨Z3298,(R (R (R Z7097 u21 21) u85 85) u98 98),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,(R Z7266 u104 104),(R u65 Z34 65)⟩,⟨(R Z1037 u116 116),Z4426,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1971 37),(R Z5336 u56 56),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2803,(R (R (R Z6418 u21 21) u85 85) u104 104),Z2803,Z2803⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z3830,(R (R Z7500 u21 21) u85 85),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4573 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2257 108),Z5507,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2975 121),Z6884,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z639,Z4128,(R (R Z7631 u21 21) u85 85),Z639⟩,⟨(R Z1470 u30 30),(R Z4696 u56 56),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2392,(R Z5798 u56 56),Z2392,Z2392⟩,⟨(R u94 Z3199 94),(R Z6999 u98 98),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u16 Z789 16),Z4264,Z7846,(R u16 Z789 16)⟩,⟨(R u94 Z1647 94),Z5141,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R (R Z2593 u98 98) u116 116),Z6180,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3314,(R Z7131 u98 98),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,Z7311,(R u1 Z100 1)⟩,⟨(R Z1144 u85 85),Z4462,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u57 Z2076 57),Z5401,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2850,Z6473,Z2850,Z2850⟩⟩,⟨⟨Z471,Z3873,Z7536,Z471⟩,⟨(R u94 Z1352 94),Z4602,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u108 Z2273 108),Z5611,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6905,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z676,Z4164,Z7673,Z676⟩,⟨(R u94 Z1538 94),Z4726,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2429,(R Z5853 u56 56),Z2429,Z2429⟩,⟨Z3240,Z7026,Z3240,Z3240⟩⟩,⟨⟨Z898,Z4296,Z898,Z898⟩,⟨Z1773,Z5171,Z1773,Z1773⟩,⟨(R u52 Z2650 52),Z6216,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3375,Z7165,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z3708,Z7334,(R u72 (R u68 Z174 68) 72)⟩,⟨(R Z1198 u85 85),Z4504,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2140 u44 44),Z5457,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z6566 u98 98),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z504,Z4056,(R (R (R Z7568 u21 21) u85 85) u98 98),Z504⟩,⟨(R u91 Z1384 91),(R Z4634 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2313 101),(R Z5739 u56 56),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3123 57),Z6927,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u94 Z717 94),Z4196,(R (R Z7747 u98 98) u104 104),(R u94 Z717 94)⟩,⟨(R u27 Z1554 27),Z5065,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u16 Z2455 16),(R (R Z6050 u21 21) u85 85),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3270,Z7054,Z3270,Z3270⟩⟩,⟨⟨Z929,Z4342,Z929,Z929⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5191,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u37 Z2708 37),(R Z6262 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3439,Z7209,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,(R Z7248 u98 98),(R u65 Z22 65)⟩,⟨Z985,Z4398,Z985,Z985⟩,⟨(R u101 Z1904 101),Z5297,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2790,Z6382,Z2790,Z2790⟩⟩,⟨⟨(R Z272 u38 38),Z3765,(R Z7376 u104 104),(R Z272 u38 38)⟩,⟨(R u72 Z1241 72),Z4546,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u108 Z2201 108),(R Z5490 u56 56),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2947 57),(R Z6624 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z565,Z4104,(R (R Z7604 u21 21) u85 85),Z565⟩,⟨(R u91 Z1421 91),Z4670,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2368,Z5778,Z2368,Z2368⟩,⟨(R Z3183 u30 30),(R (R Z6968 u21 21) u85 85),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4240 u56 56),(R Z7803 u104 104),(R Z771 u80 80)⟩,⟨Z1606,Z5095,Z1606,Z1606⟩,⟨(R u52 Z2554 52),(R (R Z6118 u21 21) u85 85),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3302,(R (R Z7102 u21 21) u85 85),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3594,(R Z7271 u104 104),(R u1 Z42 1)⟩,⟨Z1111,Z4434,Z1111,Z1111⟩,⟨(R u101 Z1995 101),Z5370,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2821,(R (R Z6426 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z3840,Z7509,(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4580,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2261 108),Z5535,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2979 121),Z6889,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z645,Z4138,(R Z7647 u98 98),Z645⟩,⟨(R Z1499 u85 85),Z4704,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2404,(R Z5812 u56 56),Z2404,Z2404⟩,⟨(R u94 Z3203 94),Z7004,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4272,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5151,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2598 52),(R Z6194 u98 98),(R u52 Z2598 52),(R u52 Z2598 52)⟩,⟨Z3321,(R Z7136 u98 98),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3661,Z7317,(R Z113 u4 4)⟩,⟨Z1168,Z4470,Z1168,Z1168⟩,⟨(R u121 Z2102 121),Z5405,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2856,(R Z6533 u98 98),Z2856,Z2856⟩⟩,⟨⟨Z480,Z3879,(R Z7543 u104 104),Z480⟩,⟨(R u27 Z1365 27),Z4610,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2278 37),(R Z5689 u56 56),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3075 u44 44),Z6911,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u16 Z684 16),Z4172,Z7680,(R u16 Z684 16)⟩,⟨(R u94 Z1542 94),Z4910,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2433,(R Z5864 u56 56),Z2433,Z2433⟩,⟨Z3251,Z7037,Z3251,Z3251⟩⟩,⟨⟨Z906,Z4304,Z906,Z906⟩,⟨Z1799,Z5177,Z1799,Z1799⟩,⟨(R u52 Z2657 52),Z6232,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3382,Z7176,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3718,Z7340,(R u68 Z181 68)⟩,⟨Z1202,Z4514,Z1202,Z1202⟩,⟨(R u108 Z2147 108),Z5463,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2930 121),(R Z6572 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z509,Z4066,(R (R Z7573 u21 21) u85 85),Z509⟩,⟨(R u91 Z1389 91),Z4642,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2322 101),(R Z5749 u56 56),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3138 121),(R (R Z6946 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z726 16),Z4206,(R Z7758 u98 98),(R u16 Z726 16)⟩,⟨(R u27 Z1564 27),Z5070,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2473 108),(R Z6064 u98 98),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3277,Z7065,Z3277,Z3277⟩⟩,⟨⟨Z933,Z4350,Z933,Z933⟩,⟨(R u37 Z1885 37),Z5213,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2729 101),Z6273,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3449,(R (R Z7215 u21 21) u85 85),Z3449,Z3449⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40203 ok40203)
