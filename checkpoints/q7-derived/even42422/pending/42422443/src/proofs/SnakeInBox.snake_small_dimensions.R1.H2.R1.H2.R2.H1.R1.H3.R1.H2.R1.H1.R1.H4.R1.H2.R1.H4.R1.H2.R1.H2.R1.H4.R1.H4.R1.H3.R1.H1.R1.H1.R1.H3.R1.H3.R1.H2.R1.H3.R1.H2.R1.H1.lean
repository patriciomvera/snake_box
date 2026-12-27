import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s32921 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260721) (lf 57349) (lf 57349)) (node (lf 125906229469349) (lf 837755302262030364) (lf 125906229469349) (lf 125906229469349)) (node (lf 1859779) (lf 1117018065336205412) (lf 1859779) (lf 1859779)) (node (lf 13208400238713586335782) (lf 7674584203072756809742) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 106507) (lf 3228009) (lf 106507) (lf 106507)) (node (lf 15906218149) (lf 1144052853481914492) (lf 15906218149) (lf 15906218149)) (node (lf 184724396580942) (lf 974880) (lf 184724396580942) (lf 184724396580942)) (node (lf 1007733) (lf 9445777885523826507802) (lf 1007733) (lf 1007733))) (node (node (lf 10268893331) (lf 1116999920173121560) (lf 10268893331) (lf 10268893331)) (node (lf 2023575) (lf 6862963500321660567580) (lf 2023575) (lf 2023575)) (node (lf 6376104027) (lf 1062977067421630568) (lf 6376104027) (lf 6376104027)) (node (lf 1144052860663316666) (lf 1062952873400696880) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 121506572230797) (lf 1008913531397734458) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399599773) (lf 1117002670025932840) (lf 103916399599773) (lf 103916399599773)) (node (lf 9371954918371161129118) (lf 693631310576697356) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17249050873) (lf 8707863110767084290118) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597575) (lf 3277117) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 864783497096069160) (lf 15503515811) (lf 15503515811)) (node (lf 128107132035209) (lf 806222407751811080) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915945) (lf 140747018862606) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 918828891648401540) (lf 3375481) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819226767) (lf 6346436649659320827928) (lf 12819226767) (lf 12819226767)) (node (lf 14430150867) (lf 1466416) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 13959299104) (lf 2007157) (lf 2007157))) (node (node (lf 3825410057) (lf 1135014318951071772) (lf 3825410057) (lf 3825410057)) (node (lf 12953526425) (lf 9150449837458353291292) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057749) (lf 84671522357256) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768189) (lf 1044956066809086000) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 86441664369572614550798358) (lf 117661167542358) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9298023808193998979228) (lf 9297996777246626889772) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510321697) (lf 6936714439023520940044) (lf 6510321697) (lf 6510321697)) (node (lf 3211529) (lf 8707908158857985982556) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006706695) (lf 3211601) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402149) (lf 109962840899630) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695939) (lf 76969236889612) (lf 1695939) (lf 1695939)) (node (lf 68726792478821) (lf 936833390257373210) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 927837191354318991) (lf 3539327) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 417811) (lf 8264952076524132401176) (lf 417811) (lf 417811)) (node (lf 16376307922) (lf 14764925020) (lf 16376307922) (lf 16376307922)) (node (lf 16443547861) (lf 999920069864292384) (lf 16443547861) (lf 16443547861))) (node (node (lf 102814874558611) (lf 1026927928699289640) (lf 102814874558611) (lf 102814874558611)) (node (lf 1548349) (lf 9372080982320913285148) (lf 1548349) (lf 1548349)) (node (lf 139103053717661) (lf 103363220307976) (lf 139103053717661) (lf 139103053717661)) (node (lf 9335178535360133824700) (lf 8707863105269526151228) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 53328528777241) (lf 1135024766928781398) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325087) (lf 9297996781644673400884) (lf 12819325087) (lf 12819325087)) (node (lf 140752589668560) (lf 114358605185036) (lf 140752589668560) (lf 140752589668560)) (lf 3326223))) (node (node (node (lf 1122313) (lf 3162463) (lf 1122313) (lf 1122313)) (node (lf 12483674284) (lf 123158725263456) (lf 12483674284) (lf 12483674284)) (node (lf 5302181903) (lf 9530433550) (lf 5302181903) (lf 5302181903)) (node (lf 1892527) (lf 122056126218266) (lf 1892527) (lf 1892527))) (node (node (lf 14161207443) (lf 123154966773771) (lf 14161207443) (lf 14161207443)) (node (lf 516153) (lf 9150593950447406153752) (lf 516153) (lf 516153)) (node (lf 1108007568553853078) (lf 1153057307581481030) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956283577) (lf 129753378816036) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 4093878299) (lf 1026927929101942830) (lf 4093878299) (lf 4093878299)) (node (lf 68723839311901) (lf 7084360464600666636328) (lf 68723839311901) (lf 68723839311901)) (node (lf 105785658228184424664121374) (lf 8191291192222633558024) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023611969) (lf 127558247841886) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 29140078370853) (lf 702645114417414168) (lf 29140078370853) (lf 29140078370853)) (node (lf 96718788228421268288241712) (lf 9150593972437638709312) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13134604257418382426148) (lf 9445669791436188024844) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3244321)))) (node (node (node (node (lf 548869) (lf 3424565) (lf 548869) (lf 548869)) (node (lf 6641602578041397330052) (lf 1008892088102420508) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736546106338197510) (lf 1144050658216755320) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076843046387410583718) (lf 936826793187737614) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1206980094170578948) (lf 3195245) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103915460010125) (lf 6641530511643681980440) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432137) (lf 135803645329440) (lf 14027432137) (lf 14027432137)) (node (lf 2056437) (lf 936838887815544864) (lf 2056437) (lf 2056437))) (node (node (lf 10671546515) (lf 878294296783290396) (lf 10671546515) (lf 10671546515)) (node (lf 3825639465) (lf 8264925057125391384604) (lf 3825639465) (lf 3825639465)) (node (lf 8255135771) (lf 6051162634893771505672) (lf 8255135771) (lf 8255135771)) (node (lf 68727732019293) (lf 14898937904) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 120956816408716) (lf 1135014320964337722) (lf 120956816408716) (lf 120956816408716)) (node (lf 106115557138589) (lf 9150593959243499175976) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510338141) (lf 7674539165976971395084) (lf 6510338141) (lf 6510338141)) (node (lf 17249050817) (lf 9445795924111591833670) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 873787397950718084) (lf 3408193) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727649128485) (lf 1035920282936459304) (lf 57727649128485) (lf 57727649128485)) (node (lf 127556839325832) (lf 846775145363636232) (lf 127556839325832) (lf 127556839325832)) (node (lf 15638241449) (lf 8560181040999756775438) (lf 15638241449) (lf 15638241449))) (node (node (lf 43433863667727) (lf 3473785) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819226767) (lf 8412471985918548705304) (lf 12819226767) (lf 12819226767)) (node (lf 8043744303020015894674) (lf 12616958003) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566565) (lf 15838576672) (lf 8389566565) (lf 8389566565))) (node (node (lf 101165338640520) (lf 878307491057238046) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711622809) (lf 1144024266984898588) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441861148) (lf 891787497707929608) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719069) (lf 114361826410556) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122608365592731) (lf 136352865214584) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592287) (lf 9371810775139363586092) (lf 4362592287) (lf 4362592287)) (node (lf 8657838161) (lf 8707601870102859120652) (lf 8657838161) (lf 8657838161)) (lf 3326217))) (node (node (node (lf 1543626759) (lf 3342673) (lf 1543626759) (lf 1543626759)) (node (lf 128104447385737) (lf 954862086713409588) (lf 128104447385737) (lf 128104447385737)) (node (lf 14832771277) (lf 16577036300) (lf 14832771277) (lf 14832771277)) (node (lf 1639370194860933164) (lf 7674584209669826576410) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 114908697059465) (lf 107215269134347) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466515) (lf 8265006119719660945432) (lf 1466515) (lf 1466515)) (node (lf 6376054867) (lf 15570231400) (lf 6376054867) (lf 6376054867)) (node (lf 991351) (lf 891802890870849572) (lf 991351) (lf 991351))) (node (node (lf 120409073901723) (lf 1144021519011135528) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311931) (lf 9371720695450234617886) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811344028) (lf 114358336749576) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 115457138711704186634616894) (lf 127556637229126) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10625756950164884652056) (lf 1135030264486920288) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325151) (lf 9371810779537410097204) (lf 17114325151) (lf 17114325151)) (node (lf 15504023779) (lf 129751768203276) (lf 15504023779) (lf 15504023779)) (lf 3277077))) (node (node (node (lf 1188972293469052932) (lf 3318163) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 33538393350181) (lf 138551888052348) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712335) (lf 1044933529370951694) (lf 1712335) (lf 1712335)) (node (lf 17114652847) (lf 7674737332057157451802) (lf 17114652847) (lf 17114652847))) (node (node (lf 5704458259) (lf 126456924602470) (lf 5704458259) (lf 5704458259)) (node (lf 1564857) (lf 9372062965723380514840) (lf 1564857) (lf 1564857)) (node (lf 5839167513) (lf 999913478498795600) (lf 5839167513) (lf 5839167513)) (node (lf 1121531563521933496) (lf 8191246171619522560036) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51131384569883) (lf 878304193998700596) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570745373) (lf 7084387486198430908456) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025195679) (lf 8560280116893024223240) (lf 123710025195679) (lf 123710025195679)) (node (lf 70926620958785) (lf 140753058660456) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 88253503491431971867082756) (lf 864774701003046936) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 96718788228420168508112928) (lf 9372062987713613070400) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 130307766132901) (lf 8560289126291302236172) (lf 130307766132901) (lf 130307766132901)) (lf 3195173)))) (node (node (node (node (lf 286739) (lf 3408183) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 756691608480841758) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489772093634) (lf 9150593983432754987092) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66527500754985) (lf 7305757407988951777294) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 86321394720901) (lf 3342701) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062952877763625100) (lf 7895909108658213191704) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206729) (lf 846775147242684452) (lf 15101206729) (lf 15101206729)) (node (lf 2056439) (lf 393248) (lf 2056439) (lf 2056439))) (node (node (lf 7895918115861830975622) (lf 878307490923020316) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120705081) (lf 8264952078723155656732) (lf 8120705081) (lf 8120705081)) (node (lf 14832853147) (lf 7305541231908302716936) (lf 14832853147) (lf 14832853147)) (node (lf 70926889361469) (lf 936857579513495600) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 120958896808076) (lf 963877535526600768) (lf 120958896808076) (lf 120958896808076)) (node (lf 139101174472861) (lf 9371972902526925963304) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510338129) (lf 8707556834106585333772) (lf 6510338129) (lf 6510338129)) (node (lf 17248821441) (lf 9445723872015111913552) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 864785696119324716) (lf 57727649128457) (lf 57727649128457)) (node (lf 745551) (lf 1044933528968298504) (lf 745551) (lf 745551)) (node (lf 16712016041) (lf 8191291195521168441358) (lf 16712016041) (lf 16712016041))) (node (node (lf 9961593105864873598986) (lf 3375485) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 35737416605737) (lf 7822194189957278826520) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241820755) (lf 13289021510) (lf 6241820755) (lf 6241820755)) (node (lf 7852433461) (lf 999907975236206624) (lf 7852433461) (lf 7852433461))) (node (node (lf 32437673631771) (lf 878296496611885096) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104751532957909018) (lf 8412724189696705167388) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709890977949) (lf 7305649318299359805448) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664527069) (lf 129754989428796) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 999886538786652302) (lf 1008922877850550356) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 8412670155297269645356) (lf 4228243487) (lf 4228243487)) (node (lf 123710025212113) (lf 999876089398820876) (lf 123710025212113) (lf 123710025212113)) (lf 3260685))) (node (node (node (lf 10134560903) (lf 3227993) (lf 10134560903) (lf 10134560903)) (node (lf 1044928033423917192) (lf 1135009370343440442) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14832738445) (lf 999897532962947084) (lf 14832738445) (lf 14832738445)) (node (lf 15906676941) (lf 936833390257504282) (lf 15906676941) (lf 15906676941))) (node (node (lf 114358941237388) (lf 107213659177000) (lf 114358941237388) (lf 114358941237388)) (node (lf 93091568025198314593337380) (lf 1117002668952191000) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641470535) (lf 15838666860) (lf 52232641470535) (lf 52232641470535)) (node (lf 2040055) (lf 103365099356196) (lf 2040055) (lf 2040055))) (node (node (lf 981886983818403986) (lf 1008913530458210348) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33539064438813) (lf 1144024267119116318) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 129751499767816) (lf 1826911) (lf 1826911)) (node (lf 17114587327) (lf 122059750096976) (lf 17114587327) (lf 17114587327))) (node (node (lf 10625756967207516209176) (lf 1135032463510175844) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 70922862583857) (lf 8265096210403906191418) (lf 70922862583857) (lf 70922862583857)) (node (lf 59930430972003) (lf 8191246158425383026700) (lf 59930430972003) (lf 59930430972003)) (lf 3195163))) (node (node (node (lf 110512261177481) (lf 3391845) (lf 110512261177481) (lf 110512261177481)) (node (lf 59927477755949) (lf 1144030863249358932) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893165199) (lf 936847139119169562) (lf 13893165199) (lf 13893165199)) (node (lf 1941713) (lf 8707755000186771390490) (lf 1941713) (lf 1941713))) (node (node (lf 5704687641) (lf 878287699444989976) (lf 5704687641) (lf 5704687641)) (node (lf 1564851) (lf 6346436651858344083484) (lf 1564851) (lf 1564851)) (node (lf 8120967253) (lf 1062963873282097232) (lf 8120967253) (lf 8120967253)) (node (lf 8389615675) (lf 8191291207615796346916) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537319477261) (lf 1026927929504596020) (lf 33537319477261) (lf 33537319477261)) (node (lf 95509714830349899516968988) (lf 8265006128515753967656) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202833862815) (lf 78074720927756) (lf 140202833862815) (lf 140202833862815)) (node (lf 14167680481138641207360) (lf 8560226107782356140102) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 88255274414894044026257412) (lf 1008889889079164952) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441922748) (lf 1008923977697722454) (lf 140750441922748) (lf 140750441922748)) (node (lf 9003074085041039229092) (lf 84671925010446) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326245)))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1335429) (lf 1335429)) (node (lf 6912598055) (lf 1008893187614048286) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489704943750) (lf 9372063005305799114848) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835916005) (lf 120955809267726) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112711552868493) (lf 3391859) (lf 112711552868493) (lf 112711552868493)) (node (lf 1360121175547961382) (lf 900806797093486616) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 8265082710607389065360) (lf 990882084149420068) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056371) (lf 12616957984) (lf 2056371) (lf 2056371))) (node (node (lf 3825475609) (lf 1008913529384468508) (lf 3825475609) (lf 3825475609)) (node (lf 12416622761) (lf 900825489059872796) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 7305550239107557474312) (lf 14698569883) (lf 14698569883)) (node (lf 114852675792889672658288700) (lf 990906273405468720) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 18144022421519) (lf 1116999922857476160) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100905906333) (lf 7084360466799689891884) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332689952801) (lf 936825693675978764) (lf 53332689952801) (lf 53332689952801)) (node (lf 3318163) (lf 9445777915210640457808) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (node (lf 89464347826474012186542088) (lf 1026915282704957484) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12175328519692063621130) (lf 806222408020246540) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 7315742819) (lf 9445777878926756741134) (lf 7315742819) (lf 7315742819))) (node (node (lf 113811198713999) (lf 3359103) (lf 113811198713999) (lf 113811198713999)) (node (lf 1369129474381414440) (lf 8264925054926368129048) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 7852499029) (lf 13959618640) (lf 7852499029) (lf 7852499029)) (node (lf 16712114357) (lf 990906273405468704) (lf 16712114357) (lf 16712114357))) (node (node (lf 85232590957988797898440714) (lf 878307491728326696) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16845873339) (lf 9150611967044938924060) (lf 16845873339) (lf 16845873339)) (node (lf 123709890928797) (lf 9127198728) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513900345131228) (lf 8191246184813662093372) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 35736342749213) (lf 1144030866671910996) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575599) (lf 9372080991117006307372) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942032) (lf 7305757406889440149516) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211535))) (node (node (node (lf 11208351879) (lf 3244381) (lf 11208351879) (lf 11208351879)) (node (lf 12550791341) (lf 1026926277821235264) (lf 12550791341) (lf 12550791341)) (node (lf 5436465223) (lf 1062926485860220940) (lf 5436465223) (lf 5436465223)) (node (lf 15906480301) (lf 8707709964190497603610) (lf 15906480301) (lf 15906480301))) (node (node (lf 221203) (lf 107215269789760) (lf 221203) (lf 221203)) (node (lf 9002857885867424759972) (lf 8412670144302153367576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 1112503470458011718) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131113) (lf 114360215797796) (lf 8121131113) (lf 8121131113))) (node (node (lf 18143888236557) (lf 1135014320024813612) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738221977629) (lf 900814494748737576) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701855) (lf 8191246156226359771144) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841377) (lf 122060555403356) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 15235063971) (lf 1144040762276560998) (lf 15235063971) (lf 15235063971)) (node (lf 70922862567457) (lf 1117002671636545600) (lf 70922862567457) (lf 70922862567457)) (node (lf 64328477483045) (lf 8117504218126684389388) (lf 64328477483045) (lf 64328477483045)) (lf 3326235))) (node (node (node (lf 7379454313395251101828) (lf 3408231) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403915789) (lf 1135030261064368224) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 135800692178976) (lf 1712209) (lf 1712209)) (node (lf 17248919785) (lf 8707800036183045177370) (lf 17248919785) (lf 17248919785))) (node (node (lf 10182981059645553180690) (lf 954870333587488792) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1564823) (lf 8264898035527627112476) (lf 1564823) (lf 1564823)) (node (lf 1549291054145634328) (lf 1153035862407045200) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980598971) (lf 9445723847825856102436) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241361933) (lf 1144021519816441908) (lf 6241361933) (lf 6241361933)) (node (lf 139101174472891) (lf 954873083440300072) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202699579551) (lf 8190993956846249820172) (lf 140202699579551) (lf 140202699579551)) (node (lf 17249067257) (lf 8560280150977884684358) (lf 17249067257) (lf 17249067257))) (node (node (lf 99517413499043) (lf 756690508969213980) (lf 99517413499043) (lf 99517413499043)) (node (lf 581699) (lf 1117015866312949856) (lf 581699) (lf 581699)) (node (lf 1099008067021611172) (lf 891790796242812942) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3457327))))) (node (node (node (node (node (lf 90117) (lf 3309873) (lf 90117) (lf 90117)) (node (lf 99517413499013) (lf 864776900026302492) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 1144039663100477540) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 8117306060842591354894) (lf 15638257863) (lf 15638257863))) (node (node (lf 122891) (lf 3309929) (lf 122891) (lf 122891)) (node (lf 12684992653) (lf 5829873772398985314328) (lf 12684992653) (lf 12684992653)) (node (lf 184724396580942) (lf 2023456) (lf 184724396580942) (lf 184724396580942)) (node (lf 1007715) (lf 846766893925957664) (lf 1007715) (lf 1007715))) (node (node (lf 10671562903) (lf 1135014318682636312) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361316282518) (lf 8264916049926136627228) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255152219) (lf 1153049059969204328) (lf 8255152219) (lf 8255152219)) (node (lf 2072701) (lf 13288128560) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730843) (lf 1026927929907249210) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021037) (lf 1135017068535447592) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918370892693662) (lf 6936669403027247153164) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224751841) (lf 9445732873716808532038) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1335443) (lf 3309885) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 109962438246440) (lf 1384489) (lf 1384489)) (node (lf 127557309112518) (lf 98415417753608) (lf 127557309112518) (lf 127557309112518)) (node (lf 128108608430249) (lf 7674737325460087685134) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 918828892453732493) (lf 3408249) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1564847) (lf 7084306412609045069848) (lf 1564847) (lf 1564847)) (node (lf 14698602707) (lf 2023472) (lf 14698602707) (lf 14698602707)) (node (lf 8389599349) (lf 14764703776) (lf 8389599349) (lf 8389599349))) (node (node (lf 101165338640520) (lf 1144021518205829148) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711688377) (lf 9298023790048298139676) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057693) (lf 7305604282303086018568) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180253) (lf 1044957166320730160) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 87421577519247) (lf 123158725681248) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564735) (lf 8265006130714777223212) (lf 1564735) (lf 1564735)) (node (lf 70925010313297) (lf 90169349013516) (lf 70925010313297) (lf 70925010313297)) (node (lf 3227913) (lf 9445777921807710224476) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543577607) (lf 3244369) (lf 1543577607) (lf 1543577607)) (node (lf 128104447402121) (lf 1008901983707070510) (lf 128104447402121) (lf 128104447402121)) (node (lf 1794255) (lf 9395658764) (lf 1794255) (lf 1794255)) (node (lf 68726792478765) (lf 990876586591125530) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 927837191354310790) (lf 3211649) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1482931) (lf 9150395792063801491480) (lf 1482931) (lf 1482931)) (node (lf 134155184283858) (lf 14899634270) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443547829) (lf 1044956066809085984) (lf 16443547829) (lf 16443547829))) (node (node (lf 120407060603027) (lf 1035935127954047016) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738222026805) (lf 6346436652957855711262) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053652125) (lf 7305757404690416893960) (lf 139103053652125) (lf 139103053652125)) (node (lf 9445872510601273245884) (lf 114362497499206) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 53330676293661) (lf 1026943873429831776) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325179) (lf 7822284277342989189172) (lf 17114325179) (lf 17114325179)) (node (lf 140752589652176) (lf 120955675049996) (lf 140752589652176) (lf 140752589652176)) (lf 3178773))) (node (node (node (lf 9740061028098481635332) (lf 3211615) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12483657890) (lf 125357748519012) (lf 12483657890) (lf 12483657890)) (node (lf 6375989263) (lf 16577052686) (lf 6375989263) (lf 6375989263)) (node (lf 2089167) (lf 127553684439066) (lf 2089167) (lf 2089167))) (node (node (lf 14161240211) (lf 123154966773827) (lf 14161240211) (lf 14161240211)) (node (lf 466983) (lf 9298167903037351002136) (lf 466983) (lf 466983)) (node (lf 9076798001593970114710) (lf 990906273405468723) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284712) (lf 140748495257636) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6241361947) (lf 1035935128356700206) (lf 6241361947) (lf 6241361947)) (node (lf 33538661785629) (lf 900818892795314216) (lf 33538661785629) (lf 33538661785629)) (node (lf 105785658228184424395685918) (lf 8560226073697495678984) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889590881) (lf 129757271130206) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 55528357437477) (lf 711652313672171544) (lf 55528357437477) (lf 55528357437477)) (node (lf 96718788228421268288241696) (lf 9298167925027583557696) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 128108474425509) (lf 8191345237617185357836) (lf 128108474425509) (lf 128108474425509)) (lf 3277089)))) (node (node (node (node (lf 155655) (lf 3473717) (lf 155655) (lf 155655)) (node (lf 8412526040113757855906) (lf 1116978479159509020) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736550504384708614) (lf 1144052857240010876) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 999877188910448654) (lf 1908841) (lf 1908841))) (node (node (lf 1206988890263601156) (lf 3244397) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130304812884133) (lf 7084252369413516525592) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101206733) (lf 127555362160672) (lf 15101206733) (lf 15101206733)) (node (lf 2007267) (lf 990882084149297184) (lf 2007267) (lf 2007267))) (node (node (lf 14429642899) (lf 878296495806578716) (lf 14429642899) (lf 14429642899)) (node (lf 8120639541) (lf 6862999529118679597084) (lf 8120639541) (lf 8120639541)) (node (lf 14967087323) (lf 630578717843881992) (lf 14967087323) (lf 14967087323)) (node (lf 68727732019261) (lf 15570108464) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 120958896808090) (lf 1144021520219095098) (lf 120958896808090) (lf 120958896808090)) (node (lf 139101174472885) (lf 9298167911833444024360) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332690051153) (lf 8117261023746805940236) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224555201) (lf 8191345275000580702288) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 1116985076229275688) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044949476249747592) (lf 12013600776) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835899593) (lf 8707754993589701623822) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961448981879698046982) (lf 3539321) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 26941189365801) (lf 9150341748868272947224) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 12617932860) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 17180917792) (lf 8389566549) (lf 8389566549))) (node (node (lf 101165338640520) (lf 109964250300446) (lf 101165338640520) (lf 101165338640520)) (node (lf 1531963) (lf 8265096193911231774748) (lf 1531963) (lf 1531963)) (node (lf 12839492372788973043740) (lf 990866690986475528) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719037) (lf 120958896275516) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122606218043535) (lf 138551888470140) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523358271) (lf 1008916279237279788) (lf 8523358271) (lf 8523358271)) (node (lf 6510223393) (lf 9395634188) (lf 6510223393) (lf 6510223393)) (lf 3178765))) (node (node (node (lf 2617368583) (lf 3195219) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160329) (lf 1135006071808557108) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906513101) (lf 891811141905858572) (lf 15906513101) (lf 15906513101)) (node (lf 1639378441399517228) (lf 8117306067439661121562) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 114908697043081) (lf 107212585435160) (lf 114908697043081) (lf 114908697043081)) (node (lf 1482805) (lf 954873082366558232) (lf 1482805) (lf 1482805)) (node (lf 5839151175) (lf 16577790056) (lf 5839151175) (lf 5839151175)) (node (lf 1040503) (lf 936838887815643172) (lf 1040503) (lf 1040503))) (node (node (lf 837756402579759250) (lf 878300894926897196) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33539064504365) (lf 7084360459103108497438) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976811278492) (lf 120955406614536) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 14093889002893308837950) (lf 129755660517446) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 87046201075363972919820312) (lf 1144037463741677664) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9371810785588751483038) (lf 1144024268595511348) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504007331) (lf 140746884644876) (lf 15504007331) (lf 15504007331)) (lf 3293461))) (node (node (node (lf 92918464454791) (lf 3342687) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941055082509) (lf 139651399680126) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448463) (lf 1153057303823384590) (lf 14027448463) (lf 14027448463)) (node (lf 139653413453998) (lf 8117459189826991996954) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 5704687635) (lf 136352529252472) (lf 5704687635) (lf 5704687635)) (node (lf 1515687) (lf 9372080980121890029592) (lf 1515687) (lf 1515687)) (node (lf 8120967255) (lf 1112511167710609488) (lf 8120967255) (lf 8120967255)) (node (lf 1153058410315186360) (lf 8707755005684329529380) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214830093) (lf 878307492533633076) (lf 2214830093) (lf 2214830093)) (node (lf 95507501207548606221221916) (lf 8264979106917989695528) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 140202833862871) (lf 8560289124092278980616) (lf 140202833862871) (lf 140202833862871)) (node (lf 14167680482238421467232) (lf 140753327095916) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 88255274414894044227608610) (lf 109961364504600) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197728441) (lf 9372081002112122585152) (lf 141300197728441) (lf 141300197728441)) (node (lf 134705812644005) (lf 8707863078881247084556) (lf 134705812644005) (lf 134705812644005)) (lf 3227941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 774706006990356510) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7896134315035445444742) (lf 9371954912317672259668) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738601) (lf 8707709957593427836942) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 95117487743109) (lf 3285391) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 8264843990133075312664) (lf 1433647) (lf 1433647)) (node (lf 123709085524113) (lf 12013830180) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023635) (lf 114354578391072) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 109964250284060) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 9150395794262824747036) (lf 3825541145) (lf 3825541145)) (node (lf 14967070931) (lf 7674476113383164837896) (lf 14967070931) (lf 14967070931)) (node (lf 68726792364093) (lf 990900775847247920) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1302559) (lf 1008913531800387648) (lf 1302559) (lf 1302559)) (node (lf 103915996946589) (lf 9298275998224501112872) (lf 103915996946589) (lf 103915996946589)) (node (lf 8657838175) (lf 846753699786391564) (lf 8657838175) (lf 8657838175)) (node (lf 9482770506747171569856) (lf 8707863116264642429008) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 106501) (lf 3162439) (lf 106501) (lf 106501)) (node (lf 89462576903014139050622984) (lf 109962706681900) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 876623) (lf 1112516660436992008) (lf 876623) (lf 876623)) (node (lf 15638012073) (lf 8707800029585975410702) (lf 15638012073) (lf 15638012073))) (node (node (lf 87420906365063) (lf 3391869) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369121227842879528) (lf 8264916047727113371672) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 7852499029) (lf 16577511494) (lf 7852499029) (lf 7852499029)) (node (lf 16980582645) (lf 1044943972181000224) (lf 16980582645) (lf 16980582645))) (node (node (lf 85231410240267290920763402) (lf 878297596123529256) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819341499) (lf 9150593952646429409308) (lf 12819341499) (lf 12819341499)) (node (lf 139103053766813) (lf 7674584199774221926408) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664527037) (lf 140750105870396) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 999903581552459926) (lf 1035944475614822484) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341871) (lf 8412724198492798189612) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490653) (lf 1044912086343614476) (lf 141302345490653) (lf 141302345490653)) (lf 3293453))) (node (node (node (lf 11208302727) (lf 3277145) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962468488) (lf 109964048859200) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15906480269) (lf 1044933529236733964) (lf 15906480269) (lf 15906480269)) (node (lf 15906676909) (lf 103364428267546) (lf 15906676909) (lf 15906676909))) (node (node (lf 114358941237384) (lf 107213927612460) (lf 114358941237384) (lf 114358941237384)) (node (lf 103916265447589) (lf 1144024266716463128) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038389123694614) (lf 16577822828) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089207) (lf 7305757420083579682852) (lf 2089207) (lf 2089207))) (node (node (lf 981886983952621714) (lf 1026927928967725100) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570860077) (lf 8265096195010743402526) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690001999) (lf 140746616209416) (lf 53332690001999) (lf 53332690001999)) (node (lf 9445881521099733975230) (lf 127557308317776) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1335331) (lf 1144039662764933220) (lf 1335331) (lf 1335331)) (node (lf 35738222010401) (lf 954873085050912832) (lf 35738222010401) (lf 35738222010401)) (node (lf 57731139264549) (lf 8560181039900245147660) (lf 57731139264549) (lf 57731139264549)) (lf 3244315))) (node (node (node (lf 110512261243017) (lf 3457381) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416781) (lf 1008923973939626070) (lf 59926672416781) (lf 59926672416781)) (node (lf 1827023) (lf 1112503467505221658) (lf 1827023) (lf 1827023)) (node (lf 2105577) (lf 9445624763136495632410) (lf 2105577) (lf 2105577))) (node (node (lf 5704687645) (lf 878294296514854936) (lf 5704687645) (lf 5704687645)) (node (lf 1466535) (lf 6420223628153316507676) (lf 1466535) (lf 1466535)) (node (lf 6510256153) (lf 1062963869255565392) (lf 6510256153) (lf 6510256153)) (node (lf 8523833403) (lf 8707800041680603316260) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129505521677) (lf 1035935128759353396) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557187765) (lf 8412580081105698816040) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202699612375) (lf 7305550241306580729868) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304359002361) (lf 8707800060372300988486) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88255274414894044227608580) (lf 1116976280136253464) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140750441922744) (lf 1117010368754810966) (lf 140750441922744) (lf 140750441922744)) (node (lf 1062977070778040484) (lf 7674539167076483022862) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457321)))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (node (lf 11342766243) (lf 774711504548495400) (lf 11342766243) (lf 11342766243)) (node (lf 128107132035271) (lf 9372081019704308629600) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608659657) (lf 122055320911886) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 112711552966797) (lf 3424627) (lf 112711552966797) (lf 112711552966797)) (node (lf 1360121175480778766) (lf 7822131139562495524888) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 6107603027) (lf 1044933530847346724) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 891816085010481184) (lf 1859795) (lf 1859795))) (node (node (lf 270361) (lf 1026927927893983260) (lf 270361) (lf 270361)) (node (lf 12416622745) (lf 7822284264148849655836) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 7674485120582419595272) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672121417788) (lf 999913472794427440) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 34636831121423) (lf 1135014321366990912) (lf 34636831121423) (lf 34636831121423)) (node (lf 9298023808194401697964) (lf 8264952087519248678956) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329633) (lf 990868890009731084) (lf 70925010329633) (lf 70925010329633)) (node (lf 3547567) (lf 9445795929609149972560) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3162443) (lf 11074084997) (lf 11074084997)) (node (lf 89464347826477860678582280) (lf 1116987275252531244) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1695949) (lf 806229005090111500) (lf 1695949) (lf 1695949)) (node (lf 8255283307) (lf 846761396367786010) (lf 8255283307) (lf 8255283307))) (node (node (lf 783713206245908614) (lf 3383707) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 434227) (lf 9150368770466037219352) (lf 434227) (lf 434227)) (node (lf 134155184283858) (lf 16577593424) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980549861) (lf 999913472794427424) (lf 16980549861) (lf 16980549861))) (node (node (lf 85232590957989897410068490) (lf 109964250382376) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 138001394393243) (lf 9150620974244193681436) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218701) (lf 936823494652854280) (lf 139103322218701) (lf 139103322218701)) (node (lf 9445872513900345131196) (lf 8560181066288524214332) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 35736342749209) (lf 1008923977362178134) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575583) (lf 1008916279371497518) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095056) (lf 8117414146134136815628) (lf 123709958095056) (lf 123709958095056)) (lf 3244303))) (node (node (node (lf 13355835527) (lf 3277149) (lf 13355835527) (lf 13355835527)) (node (lf 12550774947) (lf 1116998270368809024) (lf 12550774947) (lf 12550774947)) (node (lf 6376005711) (lf 98415820406798) (lf 6376005711) (lf 6376005711)) (node (lf 139104127590573) (lf 108861986488346) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 679955) (lf 13423370384) (lf 679955) (lf 679955)) (node (lf 1098981675520925874) (lf 9150539907251877609496) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1108007568553951430) (lf 1112510067527876678) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658034793) (lf 120957285662756) (lf 8658034793) (lf 8658034793))) (node (node (lf 33537319477275) (lf 1144021519279570988) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311925) (lf 8264916056523206393896) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364418591) (lf 8707754990291166740488) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841345) (lf 127558113624156) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1368227) (lf 1135043458626453624) (lf 1368227) (lf 1368227)) (node (lf 35737953509409) (lf 1135017070146060352) (lf 35737953509409) (lf 35737953509409)) (node (lf 64328745918501) (lf 8191291194421656813580) (lf 64328745918501) (lf 64328745918501)) (lf 3490079))) (node (node (node (lf 7379454317793297612932) (lf 3457383) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59927477723149) (lf 1144037460319125600) (lf 59927477723149) (lf 59927477723149)) (node (lf 184724396580942) (lf 135802302988320) (lf 184724396580942) (lf 184724396580942)) (node (lf 17248919761) (lf 9445669799132769419290) (lf 17248919761) (lf 17248919761))) (node (node (lf 10182981059645284696068) (lf 963877532842246168) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 2023615) (lf 8412471988117571960860) (lf 2023615) (lf 2023615)) (node (lf 1549304248956272664) (lf 1153057308252569680) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 17114816731) (lf 8707863092075386617892) (lf 17114816731) (lf 17114816731))) (node (node (lf 6241624093) (lf 878307492936286266) (lf 6241624093) (lf 6241624093)) (node (lf 103916399665325) (lf 1008916278968844328) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918371161194702) (lf 8559928838321111941132) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17249067233) (lf 8707854103567829532742) (lf 17249067233) (lf 17249067233))) (node (node (lf 125906229436579) (lf 774704907478728732) (lf 125906229436579) (lf 125906229436579)) (node (lf 680003) (lf 1135030264822464608) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 936826793187606542) (lf 1892455) (lf 1892455)) (lf 3178801))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 109961632940060) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504854511682) (lf 1117019164847833190) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15504007367) (lf 9529851918) (lf 15504007367) (lf 15504007367))) (node (node (lf 221195) (lf 3441003) (lf 221195) (lf 221195)) (node (lf 15906349229) (lf 6198808653873847435288) (lf 15906349229) (lf 15906349229)) (node (lf 22549364817) (lf 114361222430752) (lf 22549364817) (lf 22549364817)) (node (lf 111830139851395718072385586) (lf 11006148640) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893319) (lf 1144021517937393688) (lf 10268893319) (lf 10268893319)) (node (lf 1515577) (lf 9150359765465805717532) (lf 1515577) (lf 1515577)) (node (lf 6241869851) (lf 5239505895649074839560) (lf 6241869851) (lf 6241869851)) (node (lf 70926889607277) (lf 13959299120) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 121508719730829) (lf 1035935129162006586) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021021) (lf 1144024267790204968) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371950412022486253726) (lf 84671790792716) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224751809) (lf 8707908146763358076998) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1597587) (lf 3326269) (lf 1597587) (lf 1597587)) (node (lf 31339370061861) (lf 1008898685172187176) (lf 31339370061861) (lf 31339370061861)) (node (lf 114362699792520) (lf 806234502379896840) (lf 114362699792520) (lf 114362699792520)) (node (lf 16712016101) (lf 8117459183229922230286) (lf 16712016101) (lf 16712016101))) (node (node (lf 918828892453707908) (lf 3424633) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1433743) (lf 7822176175558769311768) (lf 1433743) (lf 1433743)) (node (lf 14430134419) (lf 114361222430768) (lf 14430134419) (lf 14430134419)) (node (lf 8121131109) (lf 14898937888) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268885128) (lf 878296495940796446) (lf 10268885128) (lf 10268885128)) (node (lf 12416524441) (lf 9371810766343270563868) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441861204) (lf 8191047997842755108872) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067180221) (lf 1062971565098647600) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 105014032031887) (lf 125357748936804) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592315) (lf 9150449846254446313516) (lf 4362592315) (lf 4362592315)) (node (lf 53332555735073) (lf 7305649320498383061004) (lf 53332555735073) (lf 53332555735073)) (lf 3260681))) (node (node (node (lf 2617319431) (lf 3260753) (lf 2617319431) (lf 2617319431)) (node (lf 101716168319113) (lf 864790094165835828) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794243) (lf 12013633548) (lf 1794243) (lf 1794243)) (node (lf 68726792429613) (lf 90170288537626) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 79724190736521) (lf 3277185) (lf 79724190736521) (lf 79724190736521)) (node (lf 1532083) (lf 7822257240352062128152) (lf 1532083) (lf 1532083)) (node (lf 16376365269) (lf 15570108467) (lf 16376365269) (lf 16376365269)) (node (lf 16443416757) (lf 1153043558988234784) (lf 16443416757) (lf 16443416757))) (node (node (lf 120409073885339) (lf 1116999921246863400) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738222026797) (lf 7084324430306089467934) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811344076) (lf 8117414143935113560072) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2089087) (lf 120959567364166) (lf 2089087) (lf 2089087))) (node (node (lf 53330676293657) (lf 1035951072684589152) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819226783) (lf 7896071253637961613364) (lf 12819226783) (lf 12819226783)) (node (lf 6913040483) (lf 122055186694156) (lf 6913040483) (lf 6913040483)) (lf 3195157))) (node (node (node (lf 1188963496369373188) (lf 3244383) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12483674274) (lf 126457260146790) (lf 12483674274) (lf 12483674274)) (node (lf 14027448519) (lf 1112497969141694478) (lf 14027448519) (lf 14027448519)) (node (lf 2089135) (lf 129752707727386) (lf 2089135) (lf 2089135))) (node (node (lf 945853788618670227) (lf 123158389719136) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 93696104730989123072213014) (lf 9371954879332323426328) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6510272597) (lf 990906275217506384) (lf 6510272597) (lf 6510272597)) (node (lf 9445854497302812360888) (lf 7674737337554715590692) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537051025421) (lf 1116999921649516590) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810925) (lf 8264952085320225423400) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025195735) (lf 8707800026287440527368) (lf 123710025195735) (lf 123710025195735)) (node (lf 70926889590849) (lf 140752387571806) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 55528894308389) (lf 756688309945958424) (lf 55528894308389) (lf 55528894308389)) (node (lf 96718788228421268288176160) (lf 9371954901322555981888) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 130307497681061) (lf 8560280119092047478796) (lf 130307497681061) (lf 130307497681061)) (lf 3293473)))) (node (node (node (node (lf 286727) (lf 3522869) (lf 286727) (lf 286727)) (node (lf 8412490009117514285188) (lf 1134992877669023772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023060679) (lf 8265105231896812109908) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755045) (lf 1062927584633159694) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1206988891270258698) (lf 3260781) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 130303739076749) (lf 900805697581842456) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556881) (lf 140754065293344) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007251) (lf 999889283538255904) (lf 2007251) (lf 2007251))) (node (node (lf 14429708439) (lf 878300893853155356) (lf 14429708439) (lf 14429708439)) (node (lf 4362543145) (lf 7084360458003596869660) (lf 4362543145) (lf 4362543145)) (node (lf 14832853203) (lf 6936606350433440595976) (lf 14832853203) (lf 14832853203)) (node (lf 70926889492573) (lf 15838576688) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 990895282651873420) (lf 109964250579008) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557073053) (lf 9371954888128416448552) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010329693) (lf 8191048000041778364428) (lf 70925010329693) (lf 70925010329693)) (node (lf 17249018081) (lf 8560280156475442823248) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 872488965) (lf 3473729) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 1134999474738790440) (lf 57727112224777) (lf 57727112224777)) (node (lf 127557309112456) (lf 16577003528) (lf 127557309112456) (lf 127557309112456)) (node (lf 136904835899561) (lf 9445624756539425865742) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9961593097067773902854) (lf 3187075) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35737416622125) (lf 9297915701458217795608) (lf 35737416622125) (lf 35737416622125)) (node (lf 6241820755) (lf 12617441340) (lf 6241820755) (lf 6241820755)) (node (lf 8389566517) (lf 936857579513495584) (lf 8389566517) (lf 8389566517))) (node (node (lf 12349284488) (lf 954870333990141982) (lf 12349284488) (lf 12349284488)) (node (lf 11585104751533025091634) (lf 9371900838335818137628) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12839492374438441811996) (lf 1152996279987732488) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224653501) (lf 122058407919676) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 122608365592719) (lf 139651400097918) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341807) (lf 1026930677746794540) (lf 4228341807) (lf 4228341807)) (node (lf 8657838113) (lf 891789696731316236) (lf 8657838113) (lf 8657838113)) (lf 3195149))) (node (node (node (lf 4764852231) (lf 3539287) (lf 4764852231) (lf 4764852231)) (node (lf 828755251310133384) (lf 864793392700719162) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14027432077) (lf 936847138179645452) (lf 14027432077) (lf 14027432077)) (node (lf 1639378441399468076) (lf 10335158298) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 79724123619464) (lf 107212853870620) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825639461) (lf 963880281621315608) (lf 3825639461) (lf 3825639461)) (node (lf 6376054855) (lf 15838576691) (lf 6376054855) (lf 6376054855)) (node (lf 974951) (lf 990882084149395492) (lf 974951) (lf 974951))) (node (node (lf 981871590655615122) (lf 878307491996762156) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33539064504349) (lf 7084387480700872769566) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298154428528259072156) (lf 122054918258696) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17249067231) (lf 140750776959046) (lf 17249067231) (lf 17249067231))) (node (node (lf 10625756967207516225564) (lf 1035953271707844708) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1581121) (lf 9298023806540972556346) (lf 1581121) (lf 1581121)) (node (lf 1035953273856082082) (lf 7674737324360576057356) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3326229))) (node (node (node (lf 92919001391241) (lf 3514795) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926672416805) (lf 1008922874427998292) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972615) (lf 12013748250) (lf 14966972615) (lf 14966972615)) (node (lf 1941737) (lf 8191246166121964421146) (lf 1941737) (lf 1941737))) (node (node (lf 3557007385) (lf 138551552508028) (lf 3557007385) (lf 3557007385)) (node (lf 1515671) (lf 7895918118056491204636) (lf 1515671) (lf 1515671)) (node (lf 6510272537) (lf 1044949474772582480) (lf 6510272537) (lf 6510272537)) (node (lf 8523849851) (lf 9445624768634053771300) (lf 8523849851) (lf 8523849851))) (node (node (lf 4093911069) (lf 109964250480692) (lf 4093911069) (lf 4093911069)) (node (lf 95509714830349899919687724) (lf 8412553059507934543912) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 123710025162911) (lf 5682236762817187397644) (lf 123710025162911) (lf 123710025162911)) (node (lf 14167680482238421270592) (lf 8117504250012521594950) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 88255274378863047984037892) (lf 954846693550620696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624304824) (lf 1008922878186094676) (lf 106115624304824) (lf 106115624304824)) (node (lf 134706081079461) (lf 8707908114877520871436) (lf 134706081079461) (lf 134706081079461)) (lf 3260709)))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 1106053) (lf 1106053)) (node (lf 3154452519) (lf 864777999537930270) (lf 3154452519) (lf 3154452519)) (node (lf 8486430125394151096454) (lf 9150593984532266614870) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621353597059760168) (lf 108861181181966) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 95118293082253) (lf 3482023) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189316623) (lf 6346391613663047041048) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399313) (lf 16577232932) (lf 14027399313) (lf 14027399313)) (node (lf 2056419) (lf 120952453464096) (lf 2056419) (lf 2056419))) (node (node (lf 1677910025) (lf 954870333855924252) (lf 1677910025) (lf 1677910025)) (node (lf 8120639529) (lf 9297969746852769595420) (lf 8120639529) (lf 8120639529)) (node (lf 16846151899) (lf 8707493781512778776584) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658419804) (lf 999907975236206640) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 18144022454287) (lf 1026927930309902400) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100905971885) (lf 9372080988917983051816) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338081) (lf 9395503116) (lf 6510338081) (lf 6510338081)) (node (lf 3162371) (lf 9445732879214366670928) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 2483134469) (lf 2483134469)) (node (lf 89464347826477860678582308) (lf 954857688666898476) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 647179) (lf 1062947927477813256) (lf 647179) (lf 647179)) (node (lf 136904835670185) (lf 9445669792535699652622) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 96216999387271) (lf 3416479) (lf 96216999387271) (lf 96216999387271)) (node (lf 1369129474381430828) (lf 9150359763266782461976) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 761941) (lf 13959299123) (lf 761941) (lf 761941)) (node (lf 16712114405) (lf 1062958370958917664) (lf 16712114405) (lf 16712114405))) (node (node (lf 85232590831888008332066826) (lf 878300894658461736) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 138001528627387) (lf 9298167905236374257692) (lf 138001528627387) (lf 138001528627387)) (node (lf 123709890928845) (lf 8117306057544056471560) (lf 123709890928845) (lf 123709890928845)) (node (lf 139104664395965) (lf 7674737350748855124028) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 999903581552459918) (lf 1117009268907638868) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341855) (lf 9298276000423524368428) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490641) (lf 1062926485121531916) (lf 141302345490641) (lf 141302345490641)) (lf 3326221))) (node (node (node (lf 13355786375) (lf 3178845) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962452104) (lf 954868683783176256) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1062970472298815628) (lf 1062926485121556492) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16980484301) (lf 7305757414586021543962) (lf 16980484301) (lf 16980484301))) (node (node (lf 114358941221000) (lf 107214061830190) (lf 114358941221000) (lf 114358941221000)) (node (lf 134702859460773) (lf 7896161310237346398232) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976631495) (lf 17181335680) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023655) (lf 8117414159328276348964) (lf 2023655) (lf 2023655))) (node (node (lf 1286173) (lf 1035935128222482476) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 8412724190796216795166) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701911) (lf 7674737322161552801800) (lf 69825498701911) (lf 69825498701911)) (node (lf 2105473) (lf 129756331606096) (lf 2105473) (lf 2105473))) (node (node (lf 11208532131) (lf 1117019164512288870) (lf 11208532131) (lf 11208532131)) (node (lf 35738221944865) (lf 963880284305670208) (lf 35738221944865) (lf 35738221944865)) (node (lf 59930162520101) (lf 8707754992490189996044) (lf 59930162520101) (lf 59930162520101)) (lf 3277083))) (node (node (node (lf 6198790635083801870468) (lf 3539301) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538124849165) (lf 1026943870007279712) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966972559) (lf 1044933530176258074) (lf 14966972559) (lf 14966972559)) (node (lf 1908945) (lf 8117504225823265783834) (lf 1908945) (lf 1908945))) (node (node (lf 10182836931263069306884) (lf 878307490654584856) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1466519) (lf 7084306414808068325404) (lf 1466519) (lf 1466519)) (node (lf 8120868889) (lf 1112518864292118608) (lf 8120868889) (lf 8120868889)) (node (lf 17114833147) (lf 9445669804630327558180) (lf 17114833147) (lf 17114833147))) (node (node (lf 51131384602653) (lf 1116999922052169780) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115557187757) (lf 9150449844055423057960) (lf 106115557187757) (lf 106115557187757)) (node (lf 122610245099679) (lf 7674485122781442850828) (lf 122610245099679) (lf 122610245099679)) (node (lf 17249067261) (lf 9445669823322025230406) (lf 17249067261) (lf 17249067261))) (node (node (lf 99517145063587) (lf 1143997877900525592) (lf 99517145063587) (lf 99517145063587)) (node (lf 140750441906360) (lf 1144031966519083094) (lf 140750441906360) (lf 140750441906360)) (node (lf 1099005867797004452) (lf 738668406630514702) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3522857)))) (node (node (node (node (lf 1204359) (lf 3178813) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 810740301567524904) (lf 11745435815) (lf 11745435815)) (node (lf 114912455614601) (lf 9372081032898448162936) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257865) (lf 127552879132686) (lf 15638257865) (lf 15638257865))) (node (node (lf 774704907479523460) (lf 3539315) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11745419407) (lf 8264852997332330070040) (lf 11745419407) (lf 11745419407)) (node (lf 6107619411) (lf 1153019921904435236) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 990895278289027104) (lf 1859763) (lf 1859763))) (node (node (lf 204809) (lf 1035935127148740636) (lf 204809) (lf 204809)) (node (lf 16711622837) (lf 7896071240443822080028) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 8190993954647226564616) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792886373586534460) (lf 1044949469739221040) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 52229017165839) (lf 1144021520621748288) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298023808194401697948) (lf 9297969755648862617644) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6510321745) (lf 1044912086343483404) (lf 6510321745) (lf 6510321745)) (node (lf 3383707) (lf 8560289170271767347292) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 3195211) (lf 11074117765) (lf 11074117765)) (node (lf 89464347826477860678565896) (lf 1135001673762045996) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1679555) (lf 98415686189068) (lf 1679555) (lf 1679555)) (node (lf 1630370142566047842) (lf 10335027226) (lf 1630370142566047842) (lf 1630370142566047842))) (node (node (lf 927828394321764486) (lf 3408255) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 483379) (lf 9297942723055982067736) (lf 483379) (lf 483379)) (node (lf 14765695186) (lf 14764703795) (lf 14765695186) (lf 14765695186)) (node (lf 16980549845) (lf 1062963868517138464) (lf 16980549845) (lf 16980549845))) (node (node (lf 102815008792731) (lf 954870334661230632) (lf 102815008792731) (lf 102815008792731)) (node (lf 16845856923) (lf 9298275991627431346204) (lf 16845856923) (lf 16845856923)) (node (lf 123709890863261) (lf 990866690986606600) (lf 123709890863261) (lf 123709890863261)) (node (lf 9445872513900345000124) (lf 8707755018878469062716) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 53330676293663) (lf 1035945575126450262) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114341567) (lf 1144024268192858158) (lf 17114341567) (lf 17114341567)) (node (lf 140752589668572) (lf 8707709956493916209164) (lf 140752589668572) (lf 140752589668572)) (lf 3260687))) (node (node (node (lf 13355901063) (lf 3293533) (lf 13355901063) (lf 13355901063)) (node (lf 102266259734690) (lf 1135012668878323776) (lf 102266259734690) (lf 102266259734690)) (node (lf 5436465167) (lf 9529876494) (lf 5436465167) (lf 5436465167)) (node (lf 1135037413527748780) (lf 114359544709146) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1812127763) (lf 116561319952468) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296319140) (lf 8265105198911463276568) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108007568553951382) (lf 1062958375723958342) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121032761) (lf 122056797306916) (lf 8121032761) (lf 8121032761))) (node (node (lf 51129505521691) (lf 878307492130979886) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738221912093) (lf 8412490009113151242280) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825364353055) (lf 9445624753240890982408) (lf 69825364353055) (lf 69825364353055)) (node (lf 70927023808609) (lf 129757136912476) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1859747) (lf 1144050657881211000) (lf 1859747) (lf 1859747)) (node (lf 70922862534705) (lf 1144024269400817728) (lf 70922862534705) (lf 70922862534705)) (node (lf 107598678076773038304280612) (lf 8560226075896518934540) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178785))) (node (node (node (lf 7379454317793767399558) (lf 3506535) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12684992677) (lf 1135043455203901560) (lf 12684992677) (lf 12684992677)) (node (lf 184724396580942) (lf 417824) (lf 184724396580942) (lf 184724396580942)) (node (lf 17248886993) (lf 8560280126788628873242) (lf 17248886993) (lf 17248886993))) (node (node (lf 10182981059645553180676) (lf 1008913529116033048) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1368215) (lf 9150341751067296202780) (lf 1368215) (lf 1368215)) (node (lf 1549304248956256280) (lf 1044956071842349148) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 17114816699) (lf 9445732855025110859812) (lf 17114816699) (lf 17114816699))) (node (node (lf 51131384569869) (lf 109964250529850) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399665309) (lf 1026930677478359080) (lf 103916399665309) (lf 103916399665309)) (node (lf 8265145767599913156766) (lf 8707502790911056789516) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17249067201) (lf 9445723866517553774662) (lf 17249067201) (lf 17249067201))) (node (node (lf 99517413531813) (lf 783712106733486108) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 1144037464077221984) (lf 1630403) (lf 1630403)) (node (lf 57731273482311) (lf 90169483231246) (lf 57731273482311) (lf 57731273482311)) (lf 3211569))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 286725) (lf 286725)) (node (lf 125906229436549) (lf 954848892573876252) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027664488512300269574) (lf 1144040762612105318) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15503777959) (lf 891790796242944014) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3178861) (lf 1155085) (lf 1155085)) (node (lf 15906218125) (lf 6346382606463792283672) (lf 15906218125) (lf 15906218125)) (node (lf 14027448465) (lf 114357195898912) (lf 14027448465) (lf 14027448465)) (node (lf 2023669) (lf 891802890870751264) (lf 2023669) (lf 2023669))) (node (node (lf 14429659287) (lf 878288799225069596) (lf 14429659287) (lf 14429659287)) (node (lf 4362543157) (lf 9297933718055750565916) (lf 4362543157) (lf 4362543157)) (node (lf 6376087579) (lf 5682227753418909384712) (lf 6376087579) (lf 6376087579)) (node (lf 70926889607261) (lf 14764703792) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 103364630364300) (lf 1116999922454822970) (lf 103364630364300) (lf 103364630364300)) (node (lf 106115557138605) (lf 8412724196293774934056) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843297) (lf 7305604284502109274124) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 9445777909713082318918) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 1026913083681701928) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044949476249747592) (lf 98415417884680) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638241481) (lf 8191246159524894654478) (lf 15638241481) (lf 15638241481))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 11745419407) (lf 8264898033328603856920) (lf 11745419407) (lf 11745419407)) (node (lf 14698569875) (lf 129754385449008) (lf 14698569875) (lf 14698569875)) (node (lf 8121131061) (lf 15570108448) (lf 8121131061) (lf 8121131061))) (node (node (lf 12349284502) (lf 878300893987373086) (lf 12349284502) (lf 12349284502)) (node (lf 16711622825) (lf 954873082634993692) (lf 16711622825) (lf 16711622825)) (node (lf 12839366271999406669852) (lf 9127067656) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067049149) (lf 108864268189756) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122606218076303) (lf 126457260564582) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592303) (lf 9298023798844391161900) (lf 4362592303) (lf 4362592303)) (node (lf 70925010313249) (lf 7674584201973245181964) (lf 70925010313249) (lf 70925010313249)) (lf 3293449))) (node (node (node (lf 4764803079) (lf 3293521) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160357) (lf 109963243552820) (lf 128105521160357) (lf 128105521160357)) (node (lf 119860593524930) (lf 9396215820) (lf 119860593524930) (lf 119860593524930)) (node (lf 1639378441399517284) (lf 7305649328194964455450) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 114908697059469) (lf 3309953) (lf 114908697059469) (lf 114908697059469)) (node (lf 1466531) (lf 7822284261949826400280) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 15570722920) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 11006246948) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 102815008776339) (lf 1135014319756378152) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738222026781) (lf 8264916051025648255006) (lf 35738222026781) (lf 35738222026781)) (node (lf 8265136760400524181660) (lf 108860778528776) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 14093889002893577470014) (lf 122059079008326) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 10625612834976808796184) (lf 1117015865977405536) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325167) (lf 9298023803242437673012) (lf 17114325167) (lf 17114325167)) (node (lf 6778806307) (lf 127552744914956) (lf 6778806307) (lf 6778806307)) (lf 3227925))) (node (node (node (lf 1188972292462395396) (lf 3277151) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1417261) (lf 136352864796792) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 1112503466699915278) (lf 14966989007) (lf 14966989007)) (node (lf 1695919) (lf 140747824168986) (lf 1695919) (lf 1695919))) (node (node (lf 3556974611) (lf 125357412974692) (lf 3556974611) (lf 3556974611)) (node (lf 1515699) (lf 9298275989428408090648) (lf 1515699) (lf 1515699)) (node (lf 8120885333) (lf 1112510068198965328) (lf 8120885333) (lf 8120885333)) (node (lf 1153058410315284664) (lf 8117459195324550135844) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237069837) (lf 1135014320159031342) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810909) (lf 8412526037910170271784) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862875) (lf 9445669789237164769288) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889394241) (lf 129757942218856) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 55528894341157) (lf 774702708455473176) (lf 55528894341157) (lf 55528894341157)) (node (lf 96718788228421268019740704) (lf 9298276011418640646208) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 134706081112293) (lf 9445723834631716569100) (lf 134706081112293) (lf 134706081112293)) (lf 3326241)))) (node (node (node (node (lf 548871) (lf 3359031) (lf 548871) (lf 548871)) (node (lf 8412526037914533249156) (lf 1144000076923781148) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044231) (lf 9150548947436481200212) (lf 127008023044231) (lf 127008023044231)) (node (lf 57731273498665) (lf 103363622961166) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9887652997285959254020) (lf 3309933) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130304812884109) (lf 7822122132363240767512) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027432081) (lf 98417296932900) (lf 14027432081) (lf 14027432081)) (node (lf 2007219) (lf 1153011673150554144) (lf 2007219) (lf 2007219))) (node (node (lf 14429642887) (lf 878304192388087836) (lf 14429642887) (lf 14429642887)) (node (lf 4362543129) (lf 7896017197248293535772) (lf 4362543129) (lf 4362543129)) (node (lf 16846135515) (lf 76974940848136) (lf 16846135515) (lf 16846135515)) (node (lf 70926889492541) (lf 17180917808) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 990895282651873420) (lf 954870336271843392) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472877) (lf 9150611973642008690728) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690051105) (lf 8559982881516640485388) (lf 53332690051105) (lf 53332690051105)) (node (lf 17249018049) (lf 8707854109065387671632) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 73733) (lf 3522881) (lf 73733) (lf 73733)) (node (lf 57728186064937) (lf 810742500590780460) (lf 57728186064937) (lf 57728186064937)) (node (lf 647235) (lf 936847137911209992) (lf 647235) (lf 647235)) (node (lf 16712016073) (lf 8117504219226196017166) (lf 16712016073) (lf 16712016073))) (node (node (lf 9961593105863866925062) (lf 3219847) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35737416622121) (lf 7084324427007554584600) (lf 35737416622121) (lf 35737416622121)) (node (lf 696403) (lf 1044938479656304700) (lf 696403) (lf 696403)) (node (lf 7852564533) (lf 990900775847247904) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269787) (lf 1035935127282958366) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 8265105201110486532124) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890978005) (lf 90169080578056) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224522429) (lf 127555966140476) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 855771350710796430) (lf 963886881576763476) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341883) (lf 1144024268058640428) (lf 8523341883) (lf 8523341883)) (node (lf 70925010214945) (lf 936825693676109836) (lf 70925010214945) (lf 70925010214945)) (lf 3244301))) (node (node (node (lf 9597689991) (lf 3211609) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962468516) (lf 1008908580776837178) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15906611405) (lf 936825696293617676) (lf 15906611405) (lf 15906611405)) (node (lf 16980484325) (lf 891797393312710682) (lf 16980484325) (lf 16980484325))) (node (node (lf 936828446616682632) (lf 107212988088350) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4094074917) (lf 1008916277895102488) (lf 4094074917) (lf 4094074917)) (node (lf 5839052823) (lf 15839158380) (lf 5839052823) (lf 5839052823)) (node (lf 974935) (lf 999889283538354212) (lf 974935) (lf 974935))) (node (node (lf 981886983952629915) (lf 109964250415148) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723570860085) (lf 8265006123018195828766) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976408625308) (lf 127552476479496) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17114816735) (lf 120960238452816) (lf 17114816735) (lf 17114816735))) (node (node (lf 10625756967207516225560) (lf 1117018065000661092) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738356162593) (lf 1144024268998164538) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 8117459182130410602508) (lf 1876069) (lf 1876069)) (lf 3162395))) (node (node (node (lf 110511187435657) (lf 3375461) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538393350157) (lf 1026937272937513044) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695943) (lf 16577151002) (lf 1695943) (lf 1695943)) (node (lf 2105581) (lf 8560181047596826542106) (lf 2105581) (lf 2105581))) (node (node (lf 5704491033) (lf 139651064135806) (lf 5704491033) (lf 5704491033)) (node (lf 2023609) (lf 8264852999531353325596) (lf 2023609) (lf 2023609)) (node (lf 8120885273) (lf 1062963868517138483) (lf 8120885273) (lf 8120885273)) (node (lf 8389615723) (lf 8117504231320823922724) (lf 8389615723) (lf 8389615723))) (node (node (lf 6241394717) (lf 1008913530995081268) (lf 6241394717) (lf 6241394717)) (node (lf 95509714830349899919622172) (lf 900825489865179176) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202833862863) (lf 6051171644292049518604) (lf 140202833862863) (lf 140202833862863)) (node (lf 14167680482238152835136) (lf 8191291226307494019142) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 88255274414891845003001860) (lf 963853892805378072) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231151800) (lf 1144030867007455316) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1099008067021611234) (lf 9445777877827245113356) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 6912548903) (lf 963857191340261406) (lf 6912548903) (lf 6912548903)) (node (lf 8486466154191170060422) (lf 9298276029010826690656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621361843598295080) (lf 114358739402766) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 112710479126669) (lf 3359091) (lf 112710479126669) (lf 112710479126669)) (node (lf 34637904994319) (lf 7084261376612771282968) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101206673) (lf 936847139790258212) (lf 15101206673) (lf 15101206673)) (node (lf 2056403) (lf 122052099309600) (lf 2056403) (lf 2056403))) (node (node (lf 2214797321) (lf 963877533110681628) (lf 2214797321) (lf 2214797321)) (node (lf 12953526453) (lf 9297996768450533867548) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 78074452492296) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792889672658419772) (lf 1044943972181000240) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 52229017165851) (lf 1035935129564659776) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100905971869) (lf 6862999537914772619308) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010329681) (lf 891789696731185164) (lf 70925010329681) (lf 70925010329681)) (node (lf 3195139) (lf 8707908152260916215888) (lf 3195139) (lf 3195139)))) (node (node (node (lf 303109) (lf 3260743) (lf 303109) (lf 303109)) (node (lf 89464347790445215167578120) (lf 1008900884195442732) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 876635) (lf 1153019920025387016) (lf 876635) (lf 876635)) (node (lf 9150634525732254580904) (lf 9445732842930482954254) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 96217938927759) (lf 3539325) (lf 96217938927759) (lf 96217938927759)) (node (lf 1369129474381430824) (lf 9297933715856727310360) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 958549) (lf 13960110160) (lf 958549) (lf 958549)) (node (lf 16712114389) (lf 1153030364848504864) (lf 16712114389) (lf 16712114389))) (node (node (lf 85232590957989897477251082) (lf 878304193193394216) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685107355) (lf 9371954881531346681884) (lf 12685107355) (lf 12685107355)) (node (lf 139103322218709) (lf 8707601867903835865096) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104127525053) (lf 8117459208518689669180) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 999903581552427150) (lf 1135023667417153620) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575611) (lf 9372062976718496792620) (lf 12953575611) (lf 12953575611)) (node (lf 141302345474257) (lf 103363488743436) (lf 141302345474257) (lf 141302345474257)) (lf 3162383))) (node (node (node (lf 10134610055) (lf 3195229) (lf 10134610055) (lf 10134610055)) (node (lf 11745468579) (lf 1008911879311720512) (lf 11745468579) (lf 11745468579)) (node (lf 1695823) (lf 1062947927746248716) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 8117414153830718210074) (lf 16980484269) (lf 16980484269))) (node (node (lf 1204243) (lf 107214464483380) (lf 1204243) (lf 1204243)) (node (lf 846777897163571364) (lf 8265096191712208519192) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 118211661586583) (lf 936857586157355078) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023639) (lf 108862657576996) (lf 2023639) (lf 2023639))) (node (node (lf 2214830107) (lf 1116999921515298860) (lf 2214830107) (lf 2214830107)) (node (lf 35738221977645) (lf 7084324435803647606824) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701903) (lf 8117459179931387346952) (lf 69825498701903) (lf 69825498701903)) (node (lf 70927023841401) (lf 140751448047696) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1351843) (lf 1135033563021803622) (lf 1351843) (lf 1351843)) (node (lf 70922862567473) (lf 1008916280579457088) (lf 70922862567473) (lf 70922862567473)) (node (lf 59930430971941) (lf 9445624755439914237964) (lf 59930430971941) (lf 59930430971941)) (lf 3293467))) (node (node (node (lf 7379382255801213173892) (lf 3359079) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477723173) (lf 1117015862554853472) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695887) (lf 98417296834592) (lf 1695887) (lf 1695887)) (node (lf 2105553) (lf 8191291202118238208026) (lf 2105553) (lf 2105553))) (node (node (lf 10182981046451145162756) (lf 109964250251288) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1564839) (lf 900812294920142876) (lf 1564839) (lf 1564839)) (node (lf 8120967193) (lf 1153035862406725683) (lf 8120967193) (lf 8120967193)) (node (lf 16980599003) (lf 8191345250811324891172) (lf 16980599003) (lf 16980599003))) (node (node (lf 4093878285) (lf 1135014320561684532) (lf 4093878285) (lf 4093878285)) (node (lf 106115557187741) (lf 9371810772940340330536) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202699612319) (lf 8117206980551277395980) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304359002337) (lf 8191345269503022563398) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 125905424130211) (lf 711654512695427100) (lf 125905424130211) (lf 125905424130211)) (node (lf 1597507) (lf 1026943873765376096) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260004) (lf 9529720846) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3440943)))) (node (node (node (node (lf 1335431) (lf 3195197) (lf 1335431) (lf 1335431)) (node (lf 15503532199) (lf 837761899331797032) (lf 15503532199) (lf 15503532199)) (node (lf 128106595147913) (lf 806221308240166920) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257833) (lf 129751902421006) (lf 15638257833) (lf 15638257833))) (node (node (lf 918820095555379332) (lf 3252619) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1433767) (lf 9297870665461944008728) (lf 1433767) (lf 1433767)) (node (lf 102157552558725185994768402) (lf 103366105989168) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9224480056518695862450) (lf 13288128544) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797321) (lf 1116999920441557020) (lf 2214797321) (lf 2214797321)) (node (lf 12953526441) (lf 8265006121918684200988) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 8707502788712033533960) (lf 1810525) (lf 1810525)) (node (lf 141304224768221) (lf 999920069864292400) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 52228882915343) (lf 116561655914580) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401632412) (lf 7084387488397454164012) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8657838173) (lf 738667307924226060) (lf 8657838173) (lf 8657838173)) (node (lf 3178761) (lf 9445732885811436437596) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 1144008873016803372) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794253) (lf 806234502648332300) (lf 1794253) (lf 1794253)) (node (lf 1941613) (lf 891797393312579610) (lf 1941613) (lf 1941613))) (node (node (lf 927837190414786694) (lf 3441023) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 417827) (lf 7084360455804573614104) (lf 417827) (lf 417827)) (node (lf 134155184283858) (lf 14765416540) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980549813) (lf 1153035862406725664) (lf 16980549813) (lf 16980549813))) (node (node (lf 120407194837147) (lf 1008913530189774888) (lf 120407194837147) (lf 120407194837147)) (node (lf 9224227824150620029082) (lf 9372062967922403770396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218653) (lf 999873890375565320) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513899808129212) (lf 9445624781828193304636) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 35736342732825) (lf 1117010368419266646) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325103) (lf 7084387492795500675124) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214564942032) (lf 108861046964236) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293455))) (node (node (node (lf 13356032135) (lf 3342685) (lf 13356032135) (lf 13356032135)) (node (lf 11678351522) (lf 1144019868133081152) (lf 11678351522) (lf 11678351522)) (node (lf 6375989319) (lf 12013649934) (lf 6375989319) (lf 6375989319)) (node (lf 2089191) (lf 120956614574106) (lf 2089191) (lf 2089191))) (node (node (lf 10403111059) (lf 117660831580246) (lf 10403111059) (lf 10403111059)) (node (lf 1098981675319574692) (lf 9150548914451132366872) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108003719927611542) (lf 1112518863621029958) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 113643749955258445950943288) (lf 127554355527716) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1946378253) (lf 109964250431534) (lf 1946378253) (lf 1946378253)) (node (lf 68723839311917) (lf 8264925063722461151272) (lf 68723839311917) (lf 68723839311917)) (node (lf 105784551419033653416149022) (lf 8117504215927661133832) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023808577) (lf 140752253354076) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1351717) (lf 1144052856904466556) (lf 1351717) (lf 1351717)) (node (lf 70922862469153) (lf 8412724209487914467392) (lf 70922862469153) (lf 70922862469153)) (node (lf 13134604255219359170596) (lf 8707800028486463782924) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3211553))) (node (node (node (lf 7379454317793767399556) (lf 3539303) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11611185293) (lf 1144050654458658936) (lf 11611185293) (lf 11611185293)) (node (lf 22549241934) (lf 1466400) (lf 22549241934) (lf 22549241934)) (node (lf 140753327947984) (lf 8560289133987883630618) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 5838725143) (lf 1035935126880305176) (lf 5838725143) (lf 5838725143)) (node (lf 2023591) (lf 6641602571436743295004) (lf 2023591) (lf 2023591)) (node (lf 1794139) (lf 1153057309192093790) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 12616958000) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386186381) (lf 954870335869190202) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021045) (lf 1035937876733116456) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194654) (lf 9445372553860781031436) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358772929) (lf 8560289158177139441734) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 125905692598437) (lf 810733704497758236) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 1035953272043389028) (lf 1728707) (lf 1728707)) (node (lf 57731273252903) (lf 7305649321597894688782) (lf 57731273252903) (lf 57731273252903)) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p32921 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211424250d18b0e10cc3258f3d0eaa10d486383f1217a37540b8808d219f1ed4864c8271092121285ec58707ae10cc86690c9007200f485e50cd8a7e432e5d3809514b94326228845d1c56115c04f80c51ab6047c2428847109221a441388030fce0ad40e8829302b6030c738801d0e7d43162198f81218a3ce2863c4331d6a3a6c862c2710c95430e82c8580a1831eb444484330c96356c6ea90bf805a022a85ec3df0b5e42d445788890c96356c77582272177121485cc2b9216f41cc42350b590821212859c433212142c621f843b0dae1b4c2bd50af83ae00a2856c1350016019a1f5c5a907d616ac75550ab805a019a854c337029d429e75a908f1b2d427e0d38e3ea137056484d43eb87d611642d58e9ea137419406c903c8fab224c3ea507d9b7e3d2c1a0827b011a1eac83ac8ad0f9e04dc19582a50e57098413281d705210fae22e872b20fa161c21f843b2136427c83a907d07d610d421984310326069c2d58ea91c7a3a64339816504f63a9c81f808d0c921eac2eb88ad1d0a1f3c09b832b214b0a94851c1d704c9427e84f8451214316ac6ca509f8b3a42762d58ea2a1371d342c043eb88ba0fac395c5ab1bed1c86390872b0d3d1b8635b874287d7161c83e907508f210fc21d874d0b0215ec0d581ad09aa16ac33986d700b6021c2c3843b1d4e115463f872f0dc21054335842d052602dc1538e9106060fac3c98327065201d401d8e85213308a47f746e198fe1b5c21f86050c0e0c0c1f587930dc21a7c19c8700a12f2b4c27b8c08a12b09f4849c1d7041940fe443888f115a21a43e787b3207d4246841808aa11f1c4c13d817d211b192c845cfc10119422682d885ca10f10f4842c2c9058e00a2841cfc10c95420633080be9fdb00b41188feca0ff0a94061507d88b616ac752507b8cca1e4a83ccf590b4a3a9283bc2a5017d41d6337844f0b3a16a47af507390d2200a838c74d0af541b6424885f08fa10c4293506ba0d641b4837c5910b3a3e7a836d06b1f2216247ca506b8b2616a42cf8f8aa0d3005c20bc4530149086e1fe8fb90606105420b821b08da00a425284dca0cf113c2235065810200cc0b58088a0c701e403b8325024d418610b8fa4a0bf1694242505d8066023c7e08648a0b721a44474583864a04aa2bfc583088615fa82cc663088d1bf608584dc87871b4c1e186fc8ea71b4c3a9505785860c6c16d50558116414e23e90518f6a209c4244adf8da22b7a811c89f0f451bae36886ea9173408c45c504f915e22227ebc6d11fad41361948fd6a08f18c4823504b877a1df41f9432f857a0cba824c2ed05d206ba823c6d1064e1b92822c507033e04d2821c2f907e5410606c8134a07f02240028134a07b04d481dcfc50f552b7e31a8adea073043481bc4a109bd22ee41a889f0f7520be4178831116d20264538808902f22ec40b503585d2093a30fc61f206140ce18c8252a063087c30450098da20c9c804502f8da218b4372502d87760fca815c6d1064e1acc31886e4a05318c444b46298c520842406c31f077a0fba3cdc79b1019409e0b18e3ca04b0b0c1c583170d7e0b6a811c8bb11411fce44a87f2a043195c2fc48a5914e229216fc2c305bd407e31384950cfd407637a873aa0370b0c18b82daa033194c10741b5900e228a0d8c1b105f206d280bc1c9202b1eb4809c8af0fbd404634a87388e7b1afc39e500f8f3620ba43dc89510f5403636886b520160bac37248978da21ae418e86e48f3b1e7444b8684a01717243044807916a201a37ec6fd0ea5203e3ce880f05c921de45d8876a0131acc3725007858a1b4c37e869e85b30b0c16c42dd85860b72802cf0d0e1a3c1a7f9c6f1065b0af41964b7783c608d25b4c1d704bd2d86192810702511f2644987c88e871284260473f8a22053216bc2c305ad17e63a186890e7d0d3657a8b61069a2da22f9c6d10d6a2b721fac6d11fe504b62f9868b0bf1049609682ed02490fc61fa82e907e12dd65bb8b710eba2dd2801c6c10bdd1dfe3bf83bd0ea5220e01e8fbe8f331e644415001851a114c01e80a09fff0c7c1298ffd85ee0fba7fdc3230dd53fe63fb88a7102510561fe84149fef1b4456fc3270dd5131636b8447094615cc37d84dd05f21d4a25ec4bd0d1a13123fcc6890d2e12ea12ac8950ff1094612882eb04a92b7619386e895b72b7456d8adf09ca2b827fac3290dd53fce19486e895bb2b5456e84e715ad2b5627584f115a93fc635a86e29fdf00d41358fed81160acc7f5c7ad115e1ff27f4c0bd017e01e403b810d078a0c947dc4fe784620aca7f2c7b11fc7224c42d4fe188d2111a3f7c8690fdd3f7e289869e9fbb145c2234fbd806a3ef4045c08101153f6e1138fd9808e019a7ebc6b30dcd02be04180ae9fab0c841f94fd3916a2262419c8ad10653f4617288051176203a7e7c5010ac13f3608b81c89f970134057477787921bd43bb4fc98f563f1e45687b69f8b22b43e74fc38fa222bc3dc4fc1911e21a43d94fbf889a02827dec1ed0f5e227c3f54fbb88d602fa355c5d70c91148629086ab0e311dde36985710eee1d4a7dcc6d5043e0c0a7dbc3c30dfa0cfa7dac47701853ece192810709be3ea4094846d00aa01cc20a4fb18642049a7d7c3a9037a0f9a7d6c09505213eae18382bb03ce0d5c1684fa9820e13727d3c30706860f827d2c5c50c01) (ReplayFast.packedGroup 6 0x1f443f18135038e035c089802900ea0c7c46c50ad886a10c4018822705721ff43ff88af113e1f443d190aca23309fc4415101886a10c48805117818a031c6aa51159dca444e01e81d721e544468468193086a10c4863909f2203221c45687cf208142366c38d1121b23acc1ea908ca1b3099c13482711dd63dcc0638882a11b361c84690d8a1fb145c05e80c1003a00540a982591f7d439628b8152a1b3115c87084331aaa356c063864b018243f4444508d88ae10cc846864b1ee6031c05e80c1002a0a4c7df82b50ffa22bc40f837104fe42ce1678eeaa11b222444688af11261ff441082b505720dbc14982270656030406180c7003e3b9413f825c9d67344404380a71b0e115c7568eb5218e439406382711112030445782930ffa0ad415983d704623adc33e8eb29a2334446cb8e9b02d636e26cbc17702da365a688c4350866344479e8db904e64232688cd870866430484583d52166064c86c8dcd1baa192c44488af0fbe1ff40e382b50526047c8688d10a1b3430484583d51b0e10d4219808d0f661eb443488af111e200c3ef864b056a071c7b98293023e356c868c04f01923eea859d0b3218309c41378dd4a167115c21a843321a222bc3fe908b07aa0ad414980c3009e42cc688908d1ab542ce6df90b31e95422e21a90c72116365a79bc8270f69361e219845d21d23cdc6c38e2b1c22192c22e8df902da0f5444488af0fbe42f60c990bca16b10d486c4d879e6e064c22e90e908b6361c79c8f3d1d36069c85a8e54a07f10d42188159207d42d6219864b110e22b43e78157214f10d42189040a0eb0f7c0e64d8788ba43a422d8457086a361c75890c507aa222444788af10d21ff43d982b5052641d46ac804f017e031486c8dd0a0eb361c22d8eb1218a2234449885b214e3ddc1ea845d21d2222445787fd05721f7c7c08f37032642cc1138dd11dd2114401e910702aa3bb613f80a49b0f3cdc0c9845d21d210cc0d38d872182440483a8eed02b639c473990b50c953bb61ea84331dda39c4739864b0b5e22340e6910591261f8a776c3d5086a10cc21891050c96221c44488ad115e1f3c3ef87fd026e073415a82b9065616bc14982271dda442e13f8260a20b0f5421a84311f1216bc861c1cd22161f7a83acd8722023adc86190c69b0f11748748f370326069c88283d51b0e348c0ad90749a47115c2198e711a46192c02780c5111202fc87ec8af052643b63fe82b4a0eb115c21990750c96356c02780c520ed41d61ea90fc9b0f0f5479b819308ba43a483a817102b6361a83ac435086641d46c3908d1ce141d621a843320ea192c6ea808d21da1eb283ac435086241d4443510d86561caa882cf370326115c21a8431218e34a484f804f054a02fc0628d9702ca40fa880d10522024432887c8af10ad443679b8193086a10c4863909f1d5e221c4448169115a22bc3e787a1026e04d4152832b000a002c0338265044e075c74351059e6e069c860845d21d2064c21a84330862441432590c71ce20f540ad91090ffa442e45787d12081442615c82311f0b19cc7c2510588a2064c4438889115a22bc3ef910507aa05b4883c117038d44163e7850b0326115c21a8431213e0a9487f80d9027543fe19590dd84ca009c22350c180c21174874847908ae10d486080d5115e1ff487f8eb51baa0f540b882b5011a0a4c3d980bf10d2007c41190dca1ff115c219864b216622346cb8d8711260f540ad8821054a02fc00f90dca1fb2224876c8af0fbe42f62d581cc9e6f1174874845b08ae10cc85e8f371c56389c7168e1121d6192c712888d1126216c6fc90a7886243fa79bc45d21d242f422d84570866429c79c8f3f1e7a192c875888d1e6e224c42d8e9b086216940b78528a1ab0a9406050a788ba43a485e845b08ae10cc21890a7010e438486a90e51ab643b432590fd1aad435622d8e9f21aa431444488af2207210487ac5ab0909435674f845d21d242f4219843121ea4354325888d1126216c88090ff1ef94406219845d21d24354880864aa1ab3dec2d290d4a2030f542188889111a22bc44987fd10b60ae411886731ef243fe2d290dea1ab43547bd50fd8b4a05d487dc88d1fc614a287ace9f07aa117487490bd214e115c21984510a1643d47c4864b111222bc3fe90f9856a0a4c87bc0c30042111a87ac45721d543ce13f8208a14f11e422b90a707aa434445787fd056a0a4c878c0c121df030c02780d4a1a310cc444864b21a143b66ac8d5d21d7142c3a690eaa14f116c22b843508663adc75890a70e9a3abc28590eb8b661602874d0e91c5609c470850e984ce43a479e826d21ce3b4a874c26704d209c477590e7854a2da2872cdf91b2e438469450b5911222bc85a50e38b5e1212870c04f018a02f286fc1750a5142d62d790b4a17b10cc85e864b21872224457884121b542ce01690b2a17b11747158f3d07ae115c86f90bd08b63e043aa83f11d6a16bc86a8a5713262e8c7bd80990a16430a86fcf3d08ae375486888af0ffa0ad414980c3003a007c0278d5b005a022c3d98869104643740aa817d02ca3dec39f8e70a1bb0dbc1958264a1b716a424250d19baa10d43d6808d02e23ad285ecf3d0eaa10d42c390d51ef643441f88eb5111e42f44348dd50f6643660b8808ca1ab3cf40bd90d4a1af145c0a650d5886214a4869c85b1126)) (q (ReplayFast.packedGroup 6 0x39c42d7815b1d6f41fc84687de9ce7114422b90c31d6e39cc1ea815b214e1f3c45687fb0fba0ae40e382230226045c85e8d5ca187142c2d9874d0a8a15ec81bc6d7206d4306152866aa17b013c01c80c500e942ce445850b08a2115c15290f6a15b1c3c3888f7aa13f3dcc3898f6ca11738ac3898e24a0ff0f540e6507d88ae10d421880d9214e04e40c9832b06920ad4149904184ca40e600f80c2a03b38b42d98dd1a1d61d342a28d97a07215ea445c88b08ba3d0a445c88b1e86116c7a3488b9116430422b84350862365c6e88dcd1d5a388c04683d50f6621a440182b5052603040c981a7213639a26e8cd971ba23a7c1ea8a0307e21e442d58a089ba3385422b907d21a9222e86080d101aa40746e88dcd1d5a05c44454dd1a182116c7588dd102e241fa80ec0d11b2e0354027901d0326069c820488b81a203540278457086a41fc6e68ead1ede02341ea87b30f5a21a445788030fbe0ad414980c30326222a83fc04f08ae10d422d8eb11ba20f5404687b30f5a21a445788030fbe0ad414990bd018541f60d38186a083396c21a843120f9407622b907e815302a47934f3f8a1643ac80e85809e7b14542234f358462019a776c14d1dd700942234df98656098a6eac517029d361e19582609a530fbc1db82a304c9348e3a8858084af19dc7a640a99b0e3754054815504ae09a41388f731dd6113440f4257815205b412b481f807a3bb23dbc4010d3d095e05481551baa361c75690c7089a222445787fd04ae34a401c80cb013d095e79a82b505720a4c1138fe71d0d02a605482711e9502a66ea82571b0e10cc3db8d2307aa37e41498f3d01523cfc88c9041115e222440f864b21660dc2820cdd50f6e348c6c382571bf20a4c1ea8f3d01523cfc22684570fbe1ff40e382b90226088c820803900ea027c0108677088e0fc48458a5ca083361c6ea87b71a46095c6fc829307aa3cf40548f3f089a115c3fe82b908664104325888d112620841b7832b0cee09941f8802714062974223908b8a6617e279fc3d508663dcc3258889111a22bc44987df0ffa20840e382b906de0dc4089822306560b2c88a8265044e007c00c80751aa93cf62198e231c5644643258dff111a224c41082cf06e137e61ea8433056a1ff44578889103e192c1b88f73223242ca691c7b71baa095c6c384571d5a37e422684631d6219dc1f88eb707ae236452e85f91a33142c22347b79baa095c6c3845708663cf41ea8f3f089a032c3db82931a32118c054908b1a4622bc444881f0c9643141b78e710656145c86e4d2387aa10cc3ef87fd038e0ae4820864b111a224c410836f06e20cac130827f022e348a845d08b211b22bc3e890a6a1170f5421987fd05724104880864aa083356c1138eeb1fcf09fc5b44d19886638ac68c864b1112223445788930ffa208415c836f044e0cac8858dfe8f6f0f5422b843508660ad43fe87fb115e22b4444881f0f6e192c1b78e2b1ab60cac23180411f0202ac0c981951ce2145c223802502a53cfe1ea84331ee6192c444888d115e224c3fe882105720dc411182cb059e445279ecdd51b0e3ab486380cb1112223469488af11261ff44108f3505720dc411182270596444c7434f3983ae082279ac3d70cee3ada6eacd97218210cc84583d51e6a22bc3fe82b505263754325888d1126208479c4dd59baa42d43d9886910463ce6886836e9e6b10d421988890f5a192c0468dd49d6705b47564e9b8ffa350e457881e9a470b3c6984d118b1a14a266fc31f07dd337621a8431110e223c45688690f9e1ecc09a8005011d1fae25a852a8abb00bc0324257814e361c22b843304ae34443f58f391e7a3a6c79a80c7089a43a43258889115e1f7c461855d02aa33722aec6771e7e0f7c2cd876d0aba07323f5cd111b0e1fac0aa816d08ae3ab4063844d19bb027c00a90768fd7361c68890d904ae10cc21887eb07aa42340c98cdd018e11346918d43115e222440f8857218a192c1b78e710656337c2948f7b0302144404f8e3f802e05426a1c44d018e1f7c3fe81c7039a0ad41498fbb002a013c04f8d430b36163c71f81810cee3df271fc6771ce5350e08b8d589a4734446c382570fd642340c98cdd07aa436421a843308624404862864b2186337e2cd86771f1133761ea90d908663dbc7b9864b111222bc3ef888b8b2a07323f5cd871a223ab486380c7110e22b43e787eb0326222c71f867707e23adc1eb8a0314ba06042fc488b886a10c415281371f760cac00f82648fd7031c22b90d484af361c22b8d1104ae05543f58e9b1e6a031c226809f002a055c05e81a71ca91fae12b87eb02c205b484f48839d5a056c73447eb84ae05b475942579a22361c12b8f3d1e6a031c3f5826704da220c76947eb9a22361c12b8f35018e115c3f58e55034e43f23f5c43304ae3cf4325888b113e1fac44488af0ffa221c45687cf1a22361c79a80c71d36115c21a843119ba3cfc1ef82b5052603040c9904099bb031c22b8435086219f479d8cdd032604d4008800522323b4c11485d703d9337687080c11a860a4c7f342579a22361c21990d9211a064c0d681a7035644441ea82571a4639c43258889115e1f7c883425787aa361c86c8435086610c4880864b19be33747b980c722323bac8568d5b009e00e47dd8fbf05260a7412b82b506061ff440088af1126) (ReplayFast.packedGroup 6 0x3e4c75d870f07ae09c432588871112223445688af11261f3c3fe8821190e064c0b6845f08b2115c1b790830a22429c73b5083865611448564cf9830233ce4888446990f0ad414980c3003a321c0aa815b0e7e39da643c371059642ca06ec0dd190d33be133826921ce3bca40ec36f026e3f1440e4c8788b23d5206ec50b075a10cc13880dd190e192c444888d115e224c3fe882108a2427a643c4590e1e3d5a06ec271075a116422b84331d7e1c3c1eb864b110e222444688ad115e224c3e787fd104233bc0c981a71c82116464382b9056a058406e4cef88a2142c87c43ad88c211642198cef075a35d47198dfb1c6a09cc3879083216933be22f84590866376c7ca8f9304e61c3c8418cdc875b118422c84570a163ad41ea83ad189f33bc6798ddf04de42d43d9886910060ad414990f10326069c7758e78875b0f542308459086609c485e8193034e33dc387864b110e2224446888f115a22bc44988690f9e1ff441087b3216a0ae415a8c4f1b12056c06ec21508c210d4218836f06e20af418483ad026a03742174cf79bc233e467b8eeb1cf542f622b90f1207f19942c04ff9911222bc8764eb588663af475f8d9904e21c3c325888f10d21ecc0bb871f886a0232205c0a908c2117c22c8457081633bc6788f9319e638cc75e850b21d6064c0d681a71cf23bac6ef84511d6a1c7c19f90ac9dd7056c1ea8435086209bc85a87b30f561eb443488ad115e200c3e787df056a0ae409a8137038e08541d680dd062610be1728ff90535102e054846108be116422b843304e210bc3258887111a22b444987cf1042102c228903f1c6237ec28590eb07aa064c0b690a706de37cc19581811dd6054281fc43304e2192c44688931042222445787fd0fbe117c22c903f1d7605b41ea845706e20b2c8598193056a071c1498cdb023e3582859c3d521c2358415a82b90526088c11380c31de2005400f90f2a07f114421982710c9622344498821111222bc3fe8887115a1f3c285909f207d42b615290dca13f05b41ea82b50526115c87f836ea07f116422b90eb0326069c7208161214d102e2198271085e192c44788690f6602a4230845919ba102c6ba90b51bf5337622f84591bb642d475d440b815209c4219842f0c96223c43487b3111222bc3fe845908ae102c875871f032606b40d38cdd07aa42d415a8c4d05260cfc3954dd1a16a36240ad90a699bb3664720816519b9102e054840b207d10be054846108be116422b8703085e11446e8842f0e0602a484f8451207d10be38180a908c2117c22c8457085e42b46e8cc671c62142c6e850ad815210bc381903f213f117c22c8f50a07f115c75a442f88c2116470b845f08b23d44205c4591b8210fc22b874d21d615ec0c981a70ce6131c1388459086a10cc218842f1d4239747a983d502e242d481f87b30f6a1eac3248869104e22b440188390f9e0ae409a860f0016102a846c4b50a4d422e2d681cca073040c831501d892e12445294f89823e222a7c2c11b005e03da7c0c5271ef7443c4204f73911222bc4204eed85260ad275bc4c709f13ad687581ab218502a60548f269d6703dc758c7a10f8b22bc3e2406987aa047c0344e6b85f20fb22a9c3d5023a08c4034c02f00d20ae412bc7a3113e1ffa054cf4b01521c3c12b85529c5716545d14d978f6244140e84d5b8236071a6acc11b01ed1f1e44f87c69aab08c4632c11d111700bc034488383ae083a3f3c401088d155e02780c90179154e054870311161f9c7b9909f04e21c3c7ba8c651ede118c71184510e063ab41ea85530326220c0c085110a96161c6aa9117023e155c0e74d559d661e44501488383263ab41ea84631c46115c4418e69054a336c6ab8d548aaf1f9443488030572089c2ab4d57822e429c66cc1c716931f3c576c8ad0fb9154e22884571dda115c7b784631c463ab41ea8cd9110639a40cb82a50182030c02b85530b0e3ada2abc81f1dc9154e2288557012a152c577850d0aa6138c5764557968a2d1c2ab877d169131967ba84510a1616cc2a285b30a16336422b90eb0e9a365a3f3c0a908b61f9c6328f770e263e02632c0a908ba1f9c84590ad21d2222c22b8c650326069c6ab8eb51ef63e241ea85a502ea0a9483f8cdb0fca356c43488032211355e3898eaf1cd6056c2d5903899b7013c06280be98cb02a422e87e7211642b4874888b08ae43846328eb51ef63e246ad83d51f0a08c415c90b720bd319622b87131efa3abc6ab874d07aa319473585170b0205b480e4c659d5e0f543a6845702b640742c0857f0a263abc66d84df0b56047c17682f9020e0fb456447e79116114422e90e908b602a43818c651d623e0471581931ab239b40c085110a96161c3f3907d82da41fa6acc3d508ba116c713815b1ab140e683f87e7a1921f9a6acd0a70f9e22b43fd87dd0572071c1118113022e42f46ac4e2b88b63ac422884571c5639b4776c1810a223bb2715c45b08ba38ac713501d8b0e047c24281d11ce72124738c8270fcd38ae0ad845721c235641ea8435086610c406c8117005e38ac44f87c701ea0b2c1a782cf02723ba43e7803d115a221c3fd8649056a0ae42e78293044640e41074e2b8ffe1f4c83e4c659116114422e80a90e06115c2858e711c563194387901c9ce31174874888b01521c0c8598193034e06ac739870f1d6a))) (q (q (ReplayFast.packedGroup 6 0x38ce17286851fa62042109c2470605082e109801904150a9e02c82a7017d38be0d183029bbf143434f424b84960c0a40ac2e5106220523e8c8af0fa1376613f90e690af404c42b4c678a2e069c6334d839bb2364c6c1815d1b7537666ec815902e6395a6ecce9d02ce38ea673c27319cd3746118888a9b171e846c0c8af0f59359e0508d65803221b26afc3ff088d356e0178fd899f3011c67bc02f103933d680e8a5699e700b40544cef9e561c347994ce784ce09b48738da099cb0f7c7994ce3858a3eda66ec993133a1d744cc4c878a16151a633c14d189f007405e4b958df61d4a5c9c02d0462022c7f582b897172e4c5c5875d17292c8e1508302963b1e84032433f858a0f0419f4aed8326356a0b2c16502e2056c0ba8d8a955f0a947da416582ca05f40b48d8082cb366c0b28e42886b10cc21887130869230e3888a5c9133297c52b875d14b5223e2d3852891130b1419f486d854a097a26fc6d709bd216e88281c6909f08c415c482187aa0ad240ec11f00c9200e1eb836e8fc709fc3e7c1d704c51e8e00a87e28abb173c30b4435a1f6192a205c4b5156102a61188fd880d302a422c80691e510db6852829081bb226434240698152118422f845908ae10cc21880dd00d23e2c7c98e311d761c4c0ba827107aa192c444888d115e224c3ef882110b60dc41b7852b0aba064c436406986da0374054846108b2115c2058cf51f1e38cc75e817507aa33bc0348193034e39e43d1843506560a94130826519b609fc00f81dd1aca3bcc05f8227012a026485685770f9e19ac1f8861f15e910d621a843110391e8e05484590816118471980dd06da01a40d38e7919de3af41ea8f8f02ea115c3888f9b0e9a1e8c3e7ccf5109d1e8e22c84611c66115c1528cdb0f4501a622c84611c6633bc75e83d51f1e05d422b90e11aca01a41f885f91f361c442a9d0cb164501a622c855300d11e8e6b287a30aa708c42a947a3886a10c415c87fd0ffe22bc44f87d10f4604e40028fd88aa719cc7cb440b86da0374054846108b210cc218827108160f542a981930f9e38bc38981750c96222444688af11261f7c410885b06e221b429547cf8aa611640d387cf02b605d473a47cf8aa6069c0c983d504e2116422b843308621f3c3258889111a22bc44987df0ffa208442d836f100614ac1ea837110db03c40e3480386560f54152826119b609fc6af8eef044e0ae23e7c3d504e2115c21a84310e1e1c4c7c88e750e9a223c09b87cf115a1fec401845710d9223e673884f86560a94427486d856a0ae4149823119b6357a2a9c3d504e2118422c8457086610c40b6855318ce38bc389864b1112223445788930ffa208442d836f0a520cac2d38e350e9a3bb4427c66b04ca19cc0ee81db0c111f6e00e81528aa7115c1ea82710866154c3ed48038ce63e322a9c45721c211643898d5f0e1e154c7c847db8c96223444988210fb51fae00f820c8aa709c422c86730aa63e323f1c01f0411102e13880dd015211642198eb90e26192c446889310b602a422c80dd1d7205ec20547db86de1576195852f854a4102205c0a908b2037475c84310fd50db606e80a908be116421a843306da3e2c6ed908f1f250db606e80a908c2116421a843306da35d4717908f1c650db6054845908c203741b683d508ae313c054845901ba11841b6843304e2102c0c981a70a5e1c4c3258887111e22b443487cf0f663742297cce519c637647758e748817115c40143ad90da1f6a1b6c43508663af475c908f1b31037606e852f0b8214bc05480dd075a161c1b683d50aba05b423084591c66115c2058d6521c2064c0d387e31cf1157605480dd075a14bc1f8836d07aa142c230845908ae157471a870f02da114467984510a7e230a2aec0a901ba0eb4297836d02da02a406e83ad0a5e0fc41b683d50a16114422c84570aba064c0d38cf308a2161c22c84570a7e213c38788c39336111a427c7e31cf515761ea850b07e211448708cf304e20f54092855d0e1e43322aecd67023e2abc04a89e886db161c230845908ae10cc75e8ebf1bf609c438783d70c96222444688af1126213c46188210eda1d142ae836f06da2bb40d381611c812bb62858585098e03cc07684f88abb142c841452f815203741d6845f08b216cc75d816d08b2117c2d98ebb07aa33ac2c3855d03261e44576850d0a6214bc26d8b1b163a1e342738b2095db16cc2c38ebb08a2115c3f18cf91ced1f8e853811b0f9e2bb40e5455d87aa117c22c84611c62115c8708d610817011c08f81d10fc6224c3d2855c875b161c2308459081616cc1f883ad1aea38cc6fd80d11c6a05c41ea8a030e1e14fc52e43ad8b0e102c2d9845908ae3ad41ea8c871bbe09bc0b883ad2169321e22c8587081616cc75a846108ae10cc13888030326069c67b870f0c96222444788af10d21f7c3d990b520fe056c6c44803854a43c2205c46108be116422b8ddb1f2638c475d827302e20f5466e83ad8f661eb443488af10061f7c15a81cd0526064c87840dd8152118422f845908ae10cc20583f1075a03747188e331bf638d413883d50e1e192c443888d115a224c3e78821190e064c0b6845f08b21184718850b08a2115c8538cf91be5321e28584510b02321c1b781550a96151c35e8f3e990f1144195866521b903761d6845f08b2115c21980dd1f2a) (ReplayFast.packedGroup 6 0x43841e28cda918b11c402a8415118a104a775c3fd0a223baa8c6c473088d462e143825ea3131c342d3852ca30f0c2c36f5183a30603da8c2c47107fa111a8c1c00b00c9460606c915aa2ff11d40d390e0a29b06742c7914ca2fb1d342c2517b81b242f28bcc041214d20760178041103a1e843cf87d11f8e429a81cd03900ed45de2728406a2eb01048a740eb81d607c28b9c4cd0abd0cbe08684e08497140c19742438486092a8b8c44f22a145be285906690cb056428381970abe218c43287d1106a04d40058406a2db1f3442f516b8552030c1e4866aa247075c8914b23853a2c8a8b4c4e90391459e0d581ad060543a62c790e8a2cb11dc223508f88be423a8b1c50b0a8944fe016913f1c6945860fd8028a2bf2014168515d85d206ca8adc1970a0e04d287fd0ff1039456602b8059060538be0d28e2ea2af14140ca813522ab2d240e450bd8a0a065485e8134a2a7007c1074d59896a35628a8c3fd1dd5453e0ce8595229b450c8a5c1c9229344143de514780be0c0a8a1c4632285429e0ca90a70159451606c80f6a2870674056514180aa355a7e4c04d08c206540ac80ad1f9202227ecc22d1fb144fe3d0913d9b0241926abc46f1aad44ee2c68524a26b114c89a513984be0064052513788a60a3401e80a4a26b0a1c052513381121f243d851318f8e1f4a897c26b011544a635c9128a25b118c0cf80b0a0ef11dc83b512b854a099287dc46321f544a618e86e6a24f008c10650fda1fa3902892c31d05b543367e390cd1f6d445613582272229448e140820ca243143c2888888a23f09ac113911da17e446e6c590aa9cf339e485f5117801a3ef288ad0bf22231ebc8118c64a21b377c833510b8a321a7a884c2a50c5921a643c88690bb9357e39887231bbe357c34f5107832644060af909a8f5b011c0168179023a1eb404450ff9b16022287ecd8b217d43ee0cf80aca1f30a1c050481383261bbe23b90e08c7b1bbc409863ca1e71ee46c0808ca1db089c72050eb8a0a04e2874c5010a4d436626c81108b1314042c450d59e6e0222866c2930c590efe1df8888a197157c433c867106d4326419879ea18f03640b18134a18b1bfc19f50c39f8e02b285ec7d50f7a02b285ac70d0c9942ce1138031215f01048574fdd88e63f72857c11d00c516262c48526a15b015401450a58e1a192a6fcc1d31bf1427e018822700cd426e06c8134a11f13343cf8833080d420e41e8858a0c300f4830508180a601d2830c27f013941762f582daa09b141409b481b903623022e6c6050b99411632584370a511a168078684a08305e404648bf85ca22fa81ec5052063036409c502f805a0222815c5071159407602080aca02709cc85f500d84e63f2a805c46f08253fee02080649feb01040574ff188e2016c83b4fe988e2016c0614fd380de104a7e5c03301153ece0458001015d3e9e0268fa5899a101a779c19f11363af600580ac9aaf180c20a4d23809a101a673c47100b602f2633c05507fa3af256ac32b0a5f11dc29748c788ee4202462c04f1fd1131633184c4916b021484d48b382ae355a040c08120b922be2508fb2915b00cc77947f788b21fda453c45908fd227e1388ce6913b11cc691489b810a411244ac6cd20c1224e36284c0910b13dc56a47498d9a3e92300c6cd0c010cc615e833089a71b3c26946df8d921b7a365c6cb0e911d2e365874a8e8f1b2c3a3413b810a04ea099c085026504e60428138826f021409b440587f21012204c3f9081104d604281348163020c05842d185760b42055c083015502b604180ac880f0fe42034881874a3e9a044c08101110236040808c811f0204047483188ea319a413c47321d5206e418881a8feb20c43fa4813914e204a172c8a705c9209641388248fe3209c3f847d9904e1f623e6c8270f991f0641387c0893f22bc24f4439915e10e2009c8af00251fa645787e890e7225443940dd916a0372438c8b5116521a645a887090c321a4463482390d2208a429c8931189214644988529097227c440483d913e214241ac89f1069204645688108f2b22b43ca483b915a2182342c89d0d09204e44d86848c7b221431e449f9096127a21cc83d0871204641d843885cb204c172479790220b92009c79700251e563ca80129f6f11840418fca9f571b4482646fd8daa40c230fc6d50c3d129625286fc9f530c9c81746198c3240327cdc6d5201520363be880c8eff1b4c3bf4f978da23fd27c9c6d11fe13e3e3688ffa95bb1b4456e441987fa1062208c3fd082112a61ff84a88dd31b4437446e58da21b92371c6d10dc5039616480e48dcf1b4437342db85860b6a304c6d50c113e363578faa88270ff420945cd880217327c5c6d71f51136e36b84da89c71b5c27144dd8dae1372270c6d709c10a9e23b82a68aaf11ac2ab4f3f8f0240aa316c28116d117ce31685f290cf224c4334ef38102057c06c903d011d096e011825b02a12c7636d86168f5b1eb44578b1c9dd711bc2234ddf8a1e377a75ec03b215d3ad637c826280a7014402947f781023ad2029c05306050a661728813114e1fdc14c4e75805e39d275cc039013d3ad60168eb48f53209c3d44eb581121ed63da8827109211fa73cc7ad115e1e8473ac11d00c901fe2cb848080fb01f400a807e9caf1c4c2944e41808e42aa71dc11f0b42074271ac0471039)) (q (ReplayFast.packedGroup 6 0x111a92fc20d0416076416a869ea4bb114c14780a2a4b70f5415c52598192013c81c8556a3273e9c02691931071432e02384cd2196101a924c50502ba04d272bc1750b1e140472b521980720a0c7df4d2390663f1c0268d23015a131c90c524183ae0cdc131521d808e10228e4c5b109314616139808aa28f0f7c55f50d5821a1372831c44d083a032c24c4f4180ee104c08390629cb314a486a885e9b7b16ac6d4c11f1b7a12125e9d03b01112e6e2268eb89733008c06f8ad1036d2c4602e9146960700cc0448729a0a2229a2c1c1812391150e036858286df040c2be41cf839e00cc1b741cf8e6a1cc40e78e130a85073e39a86bb0e62073c92086bf0e520fc45818dc9007a025472c4b039e622c0c04a8ea91e1a3b842d682cf04d22e6a581cdb51b520a441eb82cf04d22e622a1c7350d7a1cc40e78f3124821afc2a18b031b6a36a414882cf04d22bfa581c4510a8e142c7708f63059e164c58845438e623724228881e86df1cd435d86bd0e62073c92086bf0e521acc1b78d511e6205dc38183f11e1a0f5c137808f0f66208c1b882cf1dc248745ec8bd309e22f5a1b7c7350e623cc41b785330a8605dc786826f011e1ebc8118e750082011c70f91851e950dbe3988f0d023a1cd439881cf1e6205dc04392410d661c0c1eb826f011e1ecc3d7882320461f1c1b78e750656002c02080f716060db470f4f018f821202407c045101d39660eb82109107220c1484abf8b5a07420e7d2410d7e1cc435e87290e6a14fc0e78e589517492454580ef157d39667988ea91c260f641f892489787414c0444ac7808246fc73a4abf81da2f0a545cabf15152a261678a88957f2afc0798ac69c273cc40b68ea89b7b46c4445453b80b611c420941cf8e6a1ca439892410a7e14ec0e781249633041c26f41cf9d5201bc0e78dbd1632125c7944dbd82da05ac79480cb1b79073e089858724b205b40b58dbd018a3c0470983df08ba12044248e71039e064c0ca819d1cb23d047ee80250e7d49660378f3116330f641f88b18a4af010422e91bf00c9454e00a9152a4ab10248d7847ea4a71164928c5ab08f9493e08d89eca49b18cc128524b88c2348a924ca8b161a03c458d5247808e1e52922c45d08f9490e0cf901ca4831cc43948f6aa47f1cdc39a85eea47b14dc35e8738a44f37f470f85d71c392e86228818501492e7e26e8884973b01048618066960b0364019922702712c0e58184f116092e5e5cb8ba7173a0d0c5d04b97972e2e7c1a78b98972f0d241ad8b96905b3c9c1388f0284ab0954416523b82c239325eacbd717b213ac5ea5239820a040401443bf877e098a91bc45d015d48d68eb8c20a46700c46495231907e11fa917c5d71b8d48b670f8f631cca3bce7e28fc708c63bca3eac7d5108948ae3da808a95b70a4c56d52299e12067c7024c0d981a0364732410b821600a2913c7d50f62023a912c6d50da619aa5f9c6c505b92b461e283c104c92b365668bf3159e13ac5684bf389de13b45fc4acd97e22b3427b8bf2a447117405852218bae2df290fc5910907116c241521d807601c44414adb9c9a036456d4d37846208a469b51878d4e461a90dc79b116d469e40b88b09f8710fc052801904c5305622e847e982301048eb4c0d9cca3cc47b18c0d1c3d2b6e7848adb1c0901a615a806920e6469a607c5d7192530360b08adba25a226e7e1889a910b2b6c4428c0d09da13a46084c0d981e13cc60a488589ea22142778c0ca42712d490951b9a372120290cc1930af9485e75e8134a42b059c2828134a42705e48bc8fe50a4d48468299064a41f140422d8438a41b12ac905c5870a91153e02684088a93152421f854ea4131134063809ea40f167423e5205856a1ff43fd8d811f8e022c00080aa903b055c40e520382b209cc0465201829209928fbcd811f8e47dc04451ffa20a07228fec46b0931431e28290c6a3f70a1c1314589896a1622412c82510bd47e63ec885ea3ef000405651f5887e0cdc8f9c1510046098a8bcc03302f202223e1c11702ae036407b87c31f8e3f148bc51f1866e05428f7c47719b547b610b860f047147ae104820d0c4a225a56ec63515b91dfe37a856b0efd1bde37b8446a3d302dc0db51e78ca2479631385eea3c70ecc3a351e1802a007c1085141883e45027e0c0350bae3f028efc05b08e202fa8eec6ed0e8d476e751870d1d5147663ad8c0587560f8a600c3a907c52ffe1cb9056970304f419f4b7f97fe2e045bf860d16f92ffe60086130c222ffa600cc050c1e30028ebc45d08fe1f0405751d58dea1d4a688c5011a214636285918ca3a700d413c808a9f7b175c7de51d1914e1f047db51cfa35e229a8e6c173235a46d28e5c7f3101547262888546a38f16cc83851c59e6e41b28e1c02d238305cc04451bfa36211f2838c47320e1430e861879ea37b101c8bb84ed01ed46ee861883e8f831f0442451b9902220fa8dbc195015946d62d2847c8fe31fc444851b380623f6445391b18f5221228d7c835108546b68288088a3573dec29651a9a09e19228d3c84708fd3f063248fc10115469645390510115468e2828438a3430acc058919f9f8e1fea8cec517036d46463619190a3371be444451998b762d1a87cc45321f106ae0d580bca32f007c12f5195809a118405651938f82450a8c8c20505b145d608f9174a31f) (q (ReplayFast.packedGroup 6 0xbb4055850b035e161c2c0422f84ce019c6a88f0d060a4ae47ae83131b9200e45d08ea91e620f6c94182b71dc2088c11781d70412083482e8f668627099c7aa845d1e1a09ac1378ee11e6249047328ea9032a0f6c0ac80b1056e1ef4189885aa5733c347808f67045e0adc1ed8ea89e033d5422e80671aa245043398f4b1ed63edc2d18f00a5633cc41378dc8a55f0a0c5d0528384d22082897c1851f99231e0c080a4909f01dc319807482c300d489740679e1a019c6e4802d02c23d544638f4b114e4a0c4208227109e360477092b11c3d231e0338dc902c23d54016884f1c3e4ae477092b11b0221044638673255d231e0b08061085a231a958c08b250b099c87348c782c2213c70f805b08de019c030841501aa231a427c1611eaa11740338dc9257211fc7708841107e36047e3884e9aab11740208231250905860b08f0d00ce372433a8f6704623554798826f05720f5c96d4d559aaa4b44958872f25a63daa958d2d125b23c340338dc902c23b84966867500c209449588f6704622dec5c1876725b719dc7b552d98cea018412892b11e1a3d9c118849714454b46968829324e14b4678681610cea3d9c11882b70cee4b447b552d78e6a1a7a96ac19f173942a6288818321514b4e0b080671b923c3477092cd25a30f7c75452cf86062c8c199825ca59b089c13582b89aab35547ae52bf8a2615ea6aac0671b923c348bc87af20464afc6aa8f66a5971ebc8118d54a57f019c6e491791b02210433a86731eaa4abe86d8f6a901f010c40752ad80b600a20b0c1610ffa360478680671b9200b4045808904ce09bc798815f24823992943c465088d091e16982470411213e0168ff505262da4133827d011e1ffe0bb8f3082c31ff46c08f0d00ce3724016912f1dc1019e78680671c3e0104754884f1eaa11740b087fb0ffe3f1c81180af25123b841138031250d05860338e1f109e3d5422e806101a63aa40b08e6500824afc770803d251202bc9568fc7107e4aba95fcea902c239947868227257e0a4c96292c99e624b1e1419268a58b09a492d52bf80ce387c4278f5508ba010495f80aea583089c03152af813a02840c092c10b4a3d72427c84f1dc23aa478686770cea3dac7b383df04624a2415b92af0ffd4a261498fe6909f113475481611cca019c70f80411e1a089c01886770cea3dac7b383df258a4b1c42792890ffd4b1e1338269014a05fc79852c580623c341138ea902c239940338e1f0082006c08b80630f3e3f1c8a18fdd1ec54a3e94782648f870cdc79841619e1a019c70f87c31e62058475448b3a04639d20b0c161032a0f5408b88b2a487118c92152c380624a3295fc7bb2046010484f8f0ca41b467c159501d8506028a7e6c03d1f991f0e3e18f6b1e1a019c70f8ea9032a0f7c08b8157116722cc0e39149203945ee14180a48f8745ec7ae818500ce387c95f872f1d52065480e87bd220a0654017811702ae1f0c90681c8a2f745ec75452c1889a49147aa517b9e1a019c70f819502ba45ec7b585a707be02ac0e682930fbe1f441418d8724f945ee0ae80671c3e01048bd92bf88ba19dc7aa52bd818e446295dc03d051202827e6c28901492b3e15681cc825305bc7e640679bb24ac40338f0d1dc2089c030811d13d604a451140679d523b840188f0d044e031c7aa8acf1e96011c0339023108643d2567c0c71eaa4ac47868ee1044e0184238805b082a4aec08f85ab16f62b3c10f832504994aee7aa85871b514a2e023928a82530c9409492b385fa0932958d2b125664aec7aa528ba516229a95dc5ab1d514ae67868f550062089c03080871fde4a0c94682931e96387c95bc0d523bd4ace9588061249a4a7c7708495256637247868031044e44bc7f787af0526408c033803f00823eec70f52b3892a122478682271d52289c959888b0f421e9c3e89073256e28841ea81bd03863cc44fc818502fe3d748638e64a56f3c341e682b904ce09a40f380a31e620e2450e52b180c249349588ee0a56b0c6c16b52b19e1a089c95884951eaa1214421902311164ace08f8ea8a56300c47868227144a12447aa84851086408c0338041008e387c7f88f4aa55f408c7c452ad9e1a099c95682b3044e3b82956cf0d04ce0a244108f30a5573fc475480c51b9203247aa92a98b564a6a953c11b039148462cc9210a54b131c20c52a381b21f143e88d4301ea04cc0dd836a9187147c7988f6b0bf20f6446152a186561f8a7bdcf7b0a514a7e313812ca53b05540ab816f1cca3d7439f8451002e029294dd13d09094a6641e8842a52f44f423f41998092066405650c38d72415a032d0c300c94a560208cf6a27b44f442052938ec22f623f5c0150fd53f660188fd8a523015420a528f878619aa946c45d008211fc945d1b100cd4a268119287822e018a942c47f236242aa941c8a723623902940c8a724ff210c8118cf6a4fb14140ca8136a4f705fc732819501b2492293cc04f1f7549de01c8fbea4eb11440c08eb8815706540e687df0fba1f447e380b1015610c40058134a4e705d483f527184fa2da2937c04d08ba064c0ca819d1cca3d8c28b84730e9a161426391b5235e101a6abc05b1aad49b61459240a4d717b42f2869e8907162c24143eb88fe0fac2425269866e0982691c4611a45499e2f685e51bbd499614087cea4c7113c8c69261972a) (ReplayFast.packedGroup 6 0x37243f38e6502b2073491687dc8fcf029c0558ea91ec606743e18dc9165a3dac2cd8f0d07be01243f387ff1e620fc4577826f092e28c23ffc7e7014e02ac7548f63033a1f0c6e48b2d1ed6166c3ff8f0d07be0cdc58d80b10f7a44140b581cc96370a4c1304aef9e1a3aa45968f6b07be3cc41f8826f17451f9e05380ab1d523d8c0ce87c31b922cb47b5859b1e1a0f7c0248267240a0a4c5778f3107e21cac3f38171067a125c58f8b81169d2bbe02486751ece099c7868ea9165a3dac1ef827d1dc200d411482b90ffa3604461c16b011d1f9e6e48f0d1d522cb47b583df1e620fc43958171142a04f450147c39e1a3aa45968f6b07be01240338d510072032c226809f24323efc07388c3142a3d740c081b08e3f032c93b40ab8f8639947868ea9165a3dac1ef87e71b92056438f826704d63b845b482930b5a02aa3f3cf0d1d522cb47b583df0092019c6a88039019649dc226809f2432039c46188d9231a3d7238fc7c31cca2c6c75481590e3e1f9c7a5804d21e602b23f3cea90f8639940ac8087163601242338f0d165a3dac1ef80671aa20ff402a841d0fce104c28585650aea16b45a38aef169e0e340c6471f9e1a3aa45968f6b07be1c7c3d8910521151f9e0248467088e1224247848b19a11f0e58d804908ce3c347548b2d1ed60f7c0338d510a2e1f9c065848f092a37247ee83fd0042006c0138f4b08c2013405687bf0f7a41cc88287c3056a0ae4149822321ba01ec19b81131e6205c40e347c384ce09bc3e182628fcf2cb47b5804900ce354433a8f67181a33442458fdd0fce1b6c4754c0d965a3dac7548049092212247ee85ad11c92c6e02484671d52064c0ca8e650a2e303424a8491163615f2606cea9032a399428b81930092119c6068cd3092e40fa606cc0d19a73aa40ca8e650092334424588db1fb933460248467165a3dac754849908923d742d38a60981b3aa40ca8e650a2e01242338f0d165a3dac1ef848f092e3f7486e833707e216b44c94b2d8cee012258dc0490cea3d9c33b8f6b00ce354436d841d0912111c01083ff003623ac58c8adf00e9249615c8feb0119233e35b83f48fff019c6a8846308be2c6a3f3cf971fee01f23a5c21f049d096e1928302845f019c6a88049054a49e20e7cadf1f2e01d2073c38d07e101267aa8b2d01ce372478680490e96387c23f8841107e36047e38161011a3ecc770829316d209f43ff40e78e96387c7aa8b2d045e019c6a884511d52039c2888181039e064c0ce873f1ec6009406f80e308e6209c82c867f0b0a450426f41cf9eaa2cb4117845100ce354401c80e70302029404f85111d521d2c70f80491e1a333c66988cf1e620f54668829325123b8412d8265067a384c6068473231a1f9c1ff869f039e152c2c38924981b3aa47b185991819384e3a58e1f00923d5459680671aa23c343f287dd20e63f1c92d80ad045201347b391411e95303675489259c260732467cf55165a08bc22880671aa200e4073818122f5039e0338d511eaa2cb4117803901ce4abc79840e781ce3d54596822f1d521d2c70f8e65032a11440248f0d02b6233c8c68f63245a16643ee907e919f241c46780951249039e7aa8b2d045e3aa43a58e1f1cca065422880491e1a06c4239850b181a3344149844721ba0ff4013832b07823d2c12f81af009a0a0c1768103015a3cc41f688f51c261ee43e88d4306d6039c0994cd18162467c15a4c0d8a1611441ef83d51ed63cc439785b3030a152a3a5c0671aa21d2c0338d5125563d2c7aa80491d5230347b18cd1034e39940ac8eb78e520232668cf5500922cb411780671aa23aa46068f63009e3c344138fb51ed60a4c2d783df0902333685b82b4981b4844596c0671aa2117422c8b1b9c3e4aac7a5422f9eba08bc75447fb87ae1c443b6422f9eaa01240338d511e1a46d42d28841107e21246c087d11f8e20ec738822f1cca216c6e487fb24e63cc458d8e1f255645fc7a58f630a0245ca58dc0b105264b1a42dc17301191fee0b780491eaa16948da88411b02443c3e8822f1cca064c0338d510dde387c0ce8f630a2e11cc421883d107e3f1c25a852d0ff63d2c8a0867f0e9a046c75b85848ff73edc93782931ed61c44964422f80ce35440ae808d1b92431c0c981950dde387a024c0671aa23c340248e1f045e1d2e6e48313854a47ba117c26704d6439c770404984ce3d54786845d00920a4c130825f16d20cac00c8ee104d609a46e48f31174249a47ae8ea91cca46d40ae88410fa249f2024cf5508ba019c6a880490ff641cc7e388471f6e02c47a581932282481c33f8f5d104e3aa40ce8f6280931d2c6e48f5508ba0c4c7ae9207107e3f1c0578049009608ba189c0671aa21d2c6e4803904ce2e841898ea88e973d5422e82671e1a09ac1378ee11e62075c92082631cca0cac754819502b202c43dc8d810fa2022400281328e8700ec1698245041108be75480671aa200e41178f5508ba099c6688ccd06262e847ae8f01236a19fc420883f0eaa1f447e3927b0162064c0ce819b1ec6205494e874d118212f43a584b516590c4e0338d510072099c7aa8f0d1e620f5494182b71dc2088c0eb8209041a098c12f86c30cce198433282a306263d742d28175015647447328f4b00aa319c20c81410e86406c25a8b1a8627029c22880a502aa060416d8e65181a))))) (q (q (q (ReplayFast.packedGroup 6 0x321a9d0cd81108249429cfc4e524954e7619491e88dcf3f5c37386b70a994e6e3a288990ebe1d8453b5399912e083a9cbc6c320ad4e561bf8262986730cc6188302a7272c4426c841880cb01040324525886e1492848c70f21214e4622e922aa71f146c0a9538d8f7620d47d3538b82e6223a9c4c159032e4c3a447c70d111d458e22485b122c546b60ac91aca70f1654991516989ca45a29c2c1590391152639785488fb7145c3ed538381aa3fc25e9c15917a6456a9bed37d04bd4e061ef81d0a6ff10040ec8028a6fb0cdc148515b82b2456a9bdc6bb0bed3f2e15291968f6b1ed47e55379858a0b1c13240f7823a058c07b52a1a54240f29bbd1f9218d4226844864ca6eb37647735373a43e4dc68d78f00a6df3dcc23d536d8dae1b4c2bf536b84e21c4c32653698c4e109a9b3c21d049d4d967b9864ca6c70ee41f74ebf87ae3afa98bc713262d4d86387876ca6bf1f448ad535d8fa245ca66cc19719b245ca56ac19315a94d6e3c883f0a6b313344d05357899a136c4d0530b82364c2a9aad1051001346623b8d18a6a7065c28385609a33114468c51bfa37e38d29a8c42d08294d3e2168b7ca69b0b3c0f4534b8ce6170a9a4c60308314d1e9448146a12700f413f9092a68b09c4389904582ea4112434c74f0e0118062e288690c014d0e5c0934190f622a299fc4770da61b54860533d8a0249f299dc7450cd54ce61ea815b263a13cc0e353378726083a99ac35b0369037e06f8028a6670b0c163820ea663169478f532f800a492216bc1fd06320e4c16b532d88fe42dc159532b85860b1c347869d0bde083a994c04f155d4c9e17b81b2a64b091411f8302a64713349844b5f85620ab45af482182060c0a0a3c271104102ee05f844108ea00a413280bb021304240a3532184fa439a98fc59920f14c760ad907e835b06b498dc2a91fd13a762388e9ca6330a247944c4f88ea069c6278152a137055c84d53158a0a4c5298bc1d110ae14b289cc451030a0a0c89c51f5a3ea193298ac15d0a4d4c4e08180df0e7d231e22888c6a6230aa40d68fb4a61f0f7c2cd81cc84bb0064132424183ae0972109c2410425025e28b81a708ea0a9406180c1003a00840a68097088d4c360c085110a994c2e0b681d084bb0cdc13e825ca613065c283855ea3eb4c2415c4e3f85060cdc0bf91f51f8638fc0525309a09e1ff2983c28925d14c162528c668a93060c2a441478782051c0d9530387be0ae2775c4511dd5390e0af816b02f2390a8b0c20722c1449e00b9126a6030b0c16382108357015c0d552ff8a0a059c29447db834e1f6c7da4e9d8daa1b5c02d84189a5b05e40bb8e9c9a5734b42d18d2a9d8b162c2d18ec49d8705e476152fd8daa106297dc17321d104de2838197026d4be616482c502a13e7e2cc85af1f3d01fe22d807ea217075c1df451b8a36442a97bc15f01114bd66c092f0a5a7113c96952f3887e1972978c84109054bbe36d84fca5db006c0138208a5d711d406152e985a6082a973c6890d2a17d2972c41925c71b5c0868302a5570e6c09e83a08267057c09951e98206049a853c157214d42f60ae90bca2af05748ab486588be2192606c6a9181920be3b2882ea197117c865519388c2464a5cccb9903613f0622c91b4960b057c58248af84f23f02185c6d7115d06d618581b49f4f11847d350d9878a47a224fc05d21b10fee1fd849ea4f70a0493d529d850a4aaa831c45325392bbe1858aee8fcf0eac3f3454f88c2153a232c46520c5490613e9240a433032c90c503d82c640f244ac60f112944be228912e97e70c6c5f94bff8d7e2ffa970c107206d129636b84a49f531ad47d452df94fe297c3b28a80a5bb113c77552db87be0ad296cc5ab24894b4e39b865c80fb092403e52d18a02157a966c6c30bdd43ae16082bd21d54b262d18480a58f045c07a4e79805a39e2961c7b31f951e0e3c18faaa573116490e52ab8666098294ec28f01414a0e00587df0f8a03da93ec595099a117c2af527b807609240eb92798bd2083293bc3290dcd49be1399051a36a414442d522d88ba481a908c5ab254d481623284128fab206c3ea91729e83032c01c805508ca10747a051c5804e097a5cdc0cb1735467e1d785609037116c40d51858082450a458c79d11621c623dbc3ff0f6d46060c08511089a11ac904801b088d45ce0ab9180a28b0a3432e47a9a0da1ea43e69182a1e7045c86ec157228929ce4f884ef14e51b8e35b86e29ceb443c8278527086e19226c5d2891f6d33ce0168cf31b16461241cc8390f5239d2862c0471e01417602387ab10663c0281fd1b118c93fae017811d23053ece2ce917902f212d48e24fa5822e2a127a5c22d2585160e228858282930524862481b8b3211f2379c45d23690efe1df825e875f0ebc379832d10361d1a0dacaef036a461a780c45f1f49384e08381269b071bc438c416582ca360a669c6c520ad334610c8748981b0d7c322871697031a943098b4f862a1b7a56ec6b715b92cb610a8234905f0c4435183490de20f8c4178716963718c47fb4aef8d4e0b4216cc6bf05b11ffe35986e28fcf1d6c365c6ed0d951ba618c86c304020b7218ec6b9063a1ba23e1c31d0d720b62117c3fd07fe2c62055c8e50051019e02480671aa202ac70f80c9045d02ae0538f0d1d522cb47b583df01563d8c0ce859b0f86) (ReplayFast.packedGroup 6 0x2c5a1a8c35116160da45e0435186a60d4458a455b97922f142ad8b4a977f0d941a98bbea84f0d141af8357178150968a187c110353ae60628eb89fb700c47ed5423844e50861188edea2ab065c8aa53f18ebe4fc297bc03325ed3b162d28ec4905f0e9441748c5987a23122e6c5e50b993e961918fa4a39311248e450d982064362642c123190933c60918cf084372c4410d52a382da4a8a8c1c02f2305497e999925ea83f197c2bd541d88ce111aa0dc469093142362ce908ca4af00bc2ce811d24ad46fe22c91bea73f20cc9cf53dfa51248da9b8c45d27bd204622f80470b224dc2007c46301063f1c408800f228545568b9859902ae045c8aa5419854a069c2e5541780664e42a0ac26b245535660b78d58a8274a248e852f990824be441f5411807244d22e6c1d90b99503e1138dbc9ff711fc8d88ffaa81b09cc9c843eb9b0221041f5540b828a098aa01c477280550261188dbc8f5300bc2ce811d0f51501e13681eca80b09fc38f5403a0ee0a9400f8021088e03040a48264957f0f7c08f8abea4eb032c93a528787fa4a1a3e7c27d0f9d22ee45d924aa8031b6c2cf876aa7ff0e349fec37704c54fee25a8f06a45348a47265337a66e0832917d22f1b454fe61848de4a0231aec80885f6a7ef09e403353f5896a370a9f9c75917c14fc63ab875d17c54fbe18f936284f309e41398ec6a7db019c6d5826d1b45483623080afa41a02ba953c595254d45360b7914c9fcb45e40bc8fe49073011c41c90c4a7d7016c23584150cc23eea9f4c5010b22484a9b8d37108f94f9e019910120764bda433cf0110ce49f29f0c0c524e94f7e2c8847d235e3e9a9d6c3d903a14e2e239866b0e9a19fa9c0c28f17414cd600b91348f5312d43d452f98fa23f1c75e51c988ce4722975c1a70b013bb67768264a573028400c83bea55b16948da8841221e413c9a252518072418a8e7c27310b61ecc3d8905b1fc6429421b938aa27b059c81750f7805a023a878c17f1f99172e02792ea844308842e58608a10f06548ca4fa58f1e18943724ec38eca4cd26f2c2d1239608e26cecd9d04de09ac7684d9d9dfe09d476341058206041405e4ccf8eae2972666d39b14f5330e05f83c5017915be2b78ec31b3915be0b7816b1bc9159e2b78567088d014e01d820d06324c9402980de997f059c0444cb18b4e4e0264dc123196d31fe8e792b8915f00d413c88af086648aa63bc05b08e21052048c2f305ce316c04885e904a531b623b90f694734eb451c4091858e0b0c800828d226e02441084c27845a08a46134c5b858e0b0c01e828d041130f616382c907fa4ab2611c44f231921ee1148b7c82a70b4444a887b1015048e5ab937927a6099c091815318b62a868eb80012721054e2d58485227a048e0918c3d187211740a980b11f8e20fc9284153987206540a94a8588ee43c252ccccd08fd0fb613393d2824747ec0918c51194231fc6678cb108b20fb462f93d31986013414180ad19561efc8399379028d0fb663f803905e20b9c02780c5210e4214050828307d9196e9ec91d687db0fb465583d511b1048e9f08122869b047c4f24123a7a632849f281230cb60bc417383ed05e6093434c868f04ce0a1c655834d044e08c463b8c9b07aa2914339873a869b0b141618a1d143e0d0c1a6465b85e20b9c1f682f3049a1a7434782c318463094614826907aa28c49ef8a4514b2196c2fb412399424f94542809502452a168fd8aa082470bd4173812305e6093463f8c931856089c7d28117197e2a1497c815718d92a8617382f319424f9412682f518fe333c6498c2b04da089c091811715414f9616287e2a7c7055c9084fa582de3e929f0c28327a54a2e0178a4d84624a2a522c2c505862914526834f14b92d5e16282c7225501a623c8068869b0b141618b57069a025451053df94420794522537985264de28fdc2c7058a47ea9eec02d245547de42091f7107d4f6e0b8808c83e300dc0f84c3b9876439641f86f298a300e48564c3b9f8e3f1475e415383260b141648c39187606740a9851718a1330e16282c9032606540ce8c6d21ca330a9ecc29304c94f5e1168c64a1ff00b45e98159001643fa856c2c705920ff485652f983024be293fc459008e49fc8da4c4f8a2e313a9eac18325f122ce4598842a7a70b1c1628262882f0a3c20b50bd81b242f297cc51125f14f460278028a79f047c9e6c22d11154f2e36d8770a7931f740e453b782ea4eda9e3c3c91fd14f160b78dc2a787049454352f1806a4732907d20f25e14a060239280a783069c06153bf88ea45ba8dfc5ab237d4ef628b81a70299223e282815d111d4eee19b8190a77305ec9dbc7130a5922fe25e84b513d90f4e1e988be918700cc4614e739ce607223ecc7d922e547fe3d885ab23fd494e8328d811082494a820c17920823f967f28588a35b46b440d486b908a120a3ecd3090fb221aa9d0d3a101154ed64a581e512a54ece01b816d059e03d29d8c10709c107c616781f0a75f00cc01b8da2909718544258842835711d40d545338a66197296bc103036504ce06c81328e4f1c9c96b4f9f8b4a3e7a845c3d9211546768ce8150a5df16a497752498b3e4bba75ec1951d7a4922902c055083a48129d6c1e5145d4eae22c847ca7530cdc0a94eb59d6a0efa9d3c7111a214e96388852ca747118c0324c878b62)) (q (ReplayFast.packedGroup 6 0x94c16282c30462286c50e8a1f28ca28ac1448f2906860d3c5108789145928ae34e868f0be2291464b4093994a0b9c17982530586444c17382f304a651ac347869d0be228ac2138c0f07fa2d740499085187a00fc62f8a51185e4de491a4a51a4664a3465b4a2b981e2df23dfc2e705e602bca2f825300561a7434782f1058a0b0c33b86e515421efc24b849507e632849f2946b0be22dfc32f8c0f16e62d9c5b68343171d1efe22682e705e6094c34e868f0f7e28ac95d85f1191e309c522c5d7144d28ae78786990d1e0bc417382c505860fbc39d8c9f0e1e294452247bf85ce1a3c372844d05e6094c34c82f105862d5c95d83ef0e761efc1188a2b143a2884516835b17231d947994b578d3a1a3ca3585f1181e289a550d45f198d1efe61b945d185102be650802b18a2517c5508b57015e048c6768cd726f22e44026920c815f314401c82c7058633c40918c8519ae4de402684611f6e307c05787bf044641cc10481472631307e6769379192e08a40574b578d3a517c179802b18a2182434786710cee1c7c06585ef280a0a0c17382f3049e1a3c372869905e20fbc39d8b57145208a462b945d19212d5e17382f107de340ca2e8cae95432d5c62f402b96ae00ac62f465b88b21ed2015d45f16ae00ac650865b183e0b245508ced26f24f4c6108cd718ce426464b4c21858e0b0c02684611f6e02bc3dc87bf04462e441148d81209e41cc6788c97056a00ec13e820f011a3ca42e783610c992a86a2f8b570056328432d8aa1183f0b246268c53187211749bc91d1189611fc42390730566319c61f465b80562d5c16382c51842313460f865b18713086650802b28be30840918c35184a33b2610cca10056517c6108ced26f23fb46174c21a8be2d5c65082c7058a30846188c6920260104a3087aa98432d5c6508c3318422a869bc8aa09867355462f402b9942517c338802b188a088c6198c74987f08a461f4c75992608a46634c579a0608a464e4c45988a4b0c16382c520e64f641594c3380764caa015c6770ce22d5ca2f8ca10056315c6808c35184b4de47f6402b85ce0bcc12982f105ea00ac63a8c33183e30dc9bc90991ff23094614827d27a531d616382c518ea31a4a368c3898eb0b1c1628c7518a6404c3d987ab20b63f1c645864898eb010416382c504624f6405782b3086646a43fe402b98be30ac16382c5008200ac62990130f661eac82d8fc718ea322e21993d91fe900ae02082c7058a08c4015843328d131d67e28fc70c9600ac68190a50e1e33f465793d518ea429c645402b8b9e0b0c2eb946f04164ccc0158c4519aa424413e8caaa8df0b1c1628c3f28db4f647f64b9182460b1c16182230452325c01d9019041128a65158a290c1a289a5c7cb8f170e2e443ae83ae986b048c6178671186951aea1182f305e20b9c17a8c3304523092a34d3d9015d519e1498fc7246d51965ab8c5f058e0b1432dc0410cb551867e39460a8c711749ee5461a7b248da7fcc70f07ae3fe4326545f8cea326a652c12319492946525834314a151761eb8a44a8b715e41e4810d0ea61a5c27154598b46169c75054398ae62e5274bca7714f21d5c53d4e959d2e50e474a543d9b9205ac75449fd93fa50f44fd545787720fcaa27c3bd0ea54f16a2793c51b29515672194549fbf1bec7ef54559b0a058c6e141d580760752a29c03d0139409e0b79026a8a300e404e544f82f205ac7514ffb88ba3feaa26c0391741512e0b58ea683ab08fc0ea54499a1636cc1168d9ea88f10f432e46cba86619722acc4f111d50ed62ac83b50d9551161aa8d829227244c014544180de5102a21c4410cd5510624a80d482570184095543f941a283c3ab8a0aa87b0aac4fc4239862a085411c4681862a1a02a1dc7630eb22cfaa1cc58f0b163a4a4fbca0913ee15645074b3196662cc43098af8a0f3164483c41d983b21a7aa1bd439286e3a8c0ad8e5ea8733cac729815d1d3150de0ba81691c7950d60118264a86710ec21f858096831d745a0543196662cd43ab8b3683ab07541064cefa86233bc79854318e221c3c7ae414b829606baa17c31b024d46763ab8b8c829746740a540bb83b6016405d542d89ca237aa15c40d09bd4ac6958827104e636da959c3250a8601b495940f7805e12d407b47f782f21fda8d7c8a7235e492aa14c1572793065477993c8a52f117494b54219f8a1f7495353ab893219dc2de53a9806a41529d1c59f0e1a4bfa941c70d1a21453e0ce914f25064a9a9afc18122694c8e0ce93a29b2f470c0b98d96a1cb11740ca80ad1f8e439212dc039018a028203bc477009e0a9c03b80791986041412d43e983fa0fa28d5c1552269460e167800683e716948d591b483d700c4031400783e6001c0f5513d8dfe0efa790cd691d9a508469a4d69a27a3c841138d68a27b08a41168d3c90cf175c7ad48638b2a141c0cb845f2646219c431800b26bd3b0e1fe84289cff2f24753469b8d361a5428e4c3b833a065473f4bc99d522f162eb8e84881f1294014840f021e13825e0c28304bd2dde22e8c3a969746543e093aa87d70fac89e4b178b3a121258ac19327511ea60b787a89617067495342a985523ed238ed0230f8e460a38dc61303ca3b0a340c21505562dda1f4c31905b10f9638d86810e390d4e0fe87c285c30fa417083e486a30d441a5836506c6) (ReplayFast.packedGroup 6 0x4fe60483110d4e2c4c451880705a222ac80784f715a61da44d68b2f037a29ac5a881b502062e1415781e1177a2ebc1e280b721b2025406881af08ce123c09f8446965f30041f18b5107460e9c1d28103177a2f3c596c13d035e02dc5354b1386b20d6c5948c0b097f13c45f784eb0a821af425f4a2d827a0f0451643e9872a0fa257ec6a50dbd2bce27b8ad2897f12fc2508bf4959b13dc2758ad31c262fd2548c3a707c1054e5e581e51812184c3528315159a2a440a94acd98122f2c0f286130d4a0c541a0815385a2202c3f98153046a301c3308bbc95231c6c60581e50c260c541ac834306ae2ca45e78baf04b22ef411a87f511562e043aa876917fa14fc810491b84b22eba484c235179e1bee12c8bbc8ae70aac59644878d6a3e920a9c30d03ca1abc0a9430584622e7212ed159018502ce64f82830165052e484890d03ca246a059c3bd0efa0fcc18f80b31faa09740a58495060a2d5c332905918da008400d807b01990c161de877d1faa02cc1f982ed064609740a58495060a15cc24b8acc860b125c243857d0bd20ffc94384de829702cc0a5425d8166123c0a5c665194d02ce64f838d06ea1df41de83f305da02cc0a58c37004a15dc82c85e901320342059c665077a1df41f982ed1faa327c1c7838d06ea1bec3a985770ae215e43ed80b304ba02645db8b2f1521097682c854b04ba245c47884ed123109768138ea302ae397a059c3bd0efa327c1ba838d1faa0fcc17686fb0ea615e42b88577064602cc82c8901138e13b44df40b38cbe02cc1de877d070e327c1ba838d1faa0fcc17686fb0ea619943ed8341091e026432c867f01aa0974030860b06460c7c182807b0c4e2edc59d8afd16722bcc58986af03ca37925dbcbb71b2a055c6c246fb8cca1bec3a781b3286a0542653ca8501a12a4654884eb15252cbe27b8b2e95e7085c10c8af2965f13bc5974ca589ee23fa64fc77d07e10e1e18b838707dd32762488c978c4e108a648c45d25f21202647c2a51509219e7ae88671db52ea60ff8b68924b0f540b8892495ff0d3c57f4ba5974a2ea2645c443087e1262641c5a326de42d263cc21d104131d614592d29837117482a43eb87d649aa60cd05302c12f96139922a97730a1412f4bb782d6057c71e4bb59832306c3b28be4974f04740198ffa836f0bb417481b6974b2ed45d3875717492ed63af875b17692ea65dc8ba90eca2eda634d3fd0149317e14180a098af0df41314c538d7a12ea628c7250e661eda323c4370c8d3136280870d2275312e0ed829d04bd31161438477054a097c130801f004e030c0a48722984f0a1c229865d007a44dc93281d721260e146134c3f85ee0ba41294c3d88a2029261cc57521a930de1dd81b6846b08541578234986b0e0432e4c33800246ea27ec11b09f930c601891be98531c34844928290d73f8c4354b2580aa107c03d47c184da3bfa396d1950f82229a391c453088d17a6233848f088d112e118928c82f305e41398ea887d70ce43e7417984de09ac133817908964f4c7508e851d32320c5b485e924ca17b42f2924106720a4c753832b1c7a49ac3db872307d6035c0af92f70f563f1409c903d0a0e3a8c5928ea487d7490471e92650656075c3968ea5164a3a8c6148df708ea111c1f58d2700764f42614cd5523a2349c6338e9e964b419c9df846d1bee474474f472d8a0e057c97b903b20611c8e64185131bbe3a949f48ea28897099c9e9817904de09ac2258e8516d249942f685e505260cac74c8c8324820ce471e926b0f6e1c8c7528fe11bbe3a8c39691091bed1cb60b3912d033e1ee43e8904c8e47119c289844682f3099c135826f0e4630a474581790cba112c7d98e8882f3099c135826f0e4630a47458e990e061cb4747817924d22c9471e4179985209ac133826f0e463a64745872d1d1e4f4c63c87330e0600cc0bc8b251c7a0cdc131802303ba4e3c0c9829301121eac3d88fc71fc6344474681a71bea19c4058845d1d112c960bc8033164314142cf8e58963f2cfc5908b250eba2c7a59fcc31167e1d845994c318ebe1da459b4c2984ce09ac13787231d3249b471e926506563a8c81e903b25ed309e1088319184b1afc16d4723889e4f4c32e92d30e461cc47418c7b0f6e2da40eb8eb50a22199c833440f8072103a610ccc30365181e1438b5880bf017c3038414983f3e0423d4c0f907e3f1c6c54b8f88b213342c8855e96ff114c143825a96fb48e40934b758b4612125b9d03901792db6392869e96cf19bc2e143a985760ea47e88aa0837306e460046e586461b925abc3bd172920861e2882095431ab41ad82d094a31adc93b46b9872e1cf20dac325256601b42a181df05fa06d43058252821f1ae4892410b821e042a522d239285d28b61c2919a9457061492e4a298326422a510c5370975287e06c915681ef036407b43ed8592319a015c3ed0055287602d847126a11efe5ba8b8b0eb61d943b38c188d3b12ac879468f8b1e4b422f8c757133908e635182390eae1fd44558b4e858f113495d42c58cae1d5c4cd40af87ae0ad2049c32d234e1c62015c02b23f602bc015945f0d3a1a3c17982e7058e0b140498cf1186a340433b8ca704a61b9411887bf0be209943308a29092a2dfa049d45f0126331a3dfc2c32225024e0578c2b005602bc3df945f0126328433f82e705e6))) (q (q (ReplayFast.packedGroup 6 0x2512601c495092e30044a389450ec624fa600c61113512cbe3168baf0ca64bb43058b3b0c9e01943328b2f062e4d8c5dec37324c92cbe5a8861113b62cbc4ee4baf975e19c47d4864f00ca2fd45de88ef11da1d5c4754bbd8c1601945e58bbc97eb19943164bcb87fa01c42134baf9f52193c329860b00ca009c1fe8251175e3c0c5e783fd1dae088c2fd843d0036110433582931fde2f2c6df4baf8c1609447d4864f0ca617ec032843d003611045d78bef0cd64fbc5d28bf317972f2c0504bf39b3a36dc6d582691b452fbe0138bcf8cca097a5d7cfa900ca182c20085f50d8619c43278653004e097c14982a50cca4d9c18f83a102aa2ebc78291d11c092ebe5d2860b04a2006c5d79063179701c45dec9a913561d5c4d64baf975e37048e88d70975f09ac5818ed8970b0c2c4ae4b6188020ffc5c2898913360d5c3af897716c2277a5c2c40107fe0d941af875712d625ec4ce8b618d86401a5a8cb2d128d2a4654888d096771004013801b23d61ad42fa4b398c1a26a2594cb2913ad2cbe3ad8998965b24e43b28944965327543b28996963326344d487651355259ea2c8f4f0b5e3a8a0e7c96f0ec225e2032c06512ce073c755913f1aa5073e1fe8f4d039e019475592531ead073e0e784970922236a210c31f28ad073e75584210b42073c7af4421804e006c01080251346125405541cf888a10f400d8021039e108458c8b1b00f629447d5854496332c4c1178af2962726a4569c4eb1341073e1ff83fd039e2b4c4d48af309d62c644d04af391ee13dc4d44ad3803600847cb8ff700f5073e24a843d0882126421081cf159b0ffc1fe88eb09ee13ac4658b1911bd2a4630888ea92cf0ff47a6406580ca372a4a5c38504c524264b5884d81e6263a032cf0f109a3d5c032871f1736032c75580e711b20f5490c8f3280cb21347ab80651c42031c6a98eab022e049446540659aa63aac1fe8f4d08c21114012802f103a045c7338065032605340c08f5f024a12f425a88f891033f04421902325290d161a2894d069625aa1a2c3450686252a426cf0f1d5611e442689091e660fc41ea88d912ce22044c649679e6602540b689109103009c00d894d04d23b8c7f3896701a601c493d893923d63da433088811331259e1fe80c526d2309a484c3fd1e9a116400d938120c6105c7af817f0b4a46d473388431922408c71080c519f2354a426c3fd1e9a1164010890908fe21043e8884d030a05fc7af8e670b4a32448638e211237064c557490988f219fc4848f32871b10f400d80a1071a027a484c34107aa0fc446c898d203e18cc30e862f132a24e44cb8999116f4d0c44a48818c22265a426c43d003645ea414c42311b52026111811300e9201e1fe842511b51dce4d0822f11ed073e00d8021039d1d2e35d85ee8ab315640554355922225ec1aa899a840711d479e41f983f2080c014474385da410a37dc50502c64232374c337050a47ca19ec33d24c90b262d193a4815b117c026819d015a452483f40e38592038c93543a39fca3d7a06fc3a302da037a341c7850dc91a06289926a8bbb145493544a9897a12a22e4c45909f24a6423e4525a09e443c2d1870d0a4a42922b9c6f50d661dcc39d4543863e412a25fc6130d010fa61c58789062e4d8a1f2c1e30c8a1aa43098b811152228c43988710bba1a0c60643c583ae09f43a143a39a5a037c0bd8d9a86bb1ad42f7430b92ce1d944b240df81be05ac0b78dba81bf34b46c9405180a2037a170c51708ea4baa16cc3bb0772030216bc6ad03c20b448e5857283731e6c42641b5816e03420a9d44502ba0f8a09fc4970cfd01b66048bdd062204fc5e5806d11521fcc0da831b03722ebc0a983412322300c16c8c0b06c20d245948bcf05ae4ad45c281df0c2608d437d42d986360d048c88c0306222ffc1f482d916522e140ef83470c2624220a9c1b9175e04fc5e581b518122ff4170839519a6054a170c1b9175e302409f8bcb00da228c4388bdd17fa1da460587930d463ccc1bd8393179e2ca42918d82837306d4604813f179601b4455900f114621c4450881717ba2ff43b48311061606e460587931e660b84594837d179e0e947f942e18386148c17083e5056219145c286e9180506e6185831b05862ffc59481c303720f8c1708b51074e0e941588bbd179e2e1463c837f18f50c2e1af835d18162ffc59441b5a12e2ff2036cbfd15e62f745fe876909e22fbc4d6831b17e601b45c28b81180607ec1038b7c80db13ac0368bf4827f30245fe813f02a713c45f7413f98122ff45ee8769027e13ac5fa84f715a62c4c0da8153170a01b65b0806d14d5054e60491870c161a9c165831102a618446018c070d8217243308bbd152220ac40482d103be17d20dacc0917ba2ff427b8ad30ed204fc2758bf5020e461c58986a706220c2c403879b105222dc0da81c30b422ca453584bf0a86302c3c98b851b063ccc1588bcf07022eba185c60b135a0b440ef8229170a0c943a5830a836b2f7427b8ad316261da418883e3074e0e945de8bcf159a0c945c2825905622eba09fcc0917ba2ff427b8ad316261a9c3b48311114622ac403900f05a204fc59481c303720f8c5a883a7074a2ef45e78a6b0206150c5c281e1123504fe455900f181213dc5698b130ed20c4409f8a911f5e0f844408bbd16a20e8c5e781031659) (ReplayFast.packedGroup 6 0x111401291c501ce0dd41c781511676034405984970bcd1bae1919457004e1bac1f94629804e006c2f887cf06e618a41044b618cca256a1c6c66504c90b161f8802727fe028416283f1071a2d8446985f124822cea5b0c38d088a00941ba815116772edc46649718ae20f0a4aed44b1b8d17c69fb93ec858b0fc401393ff058a028433f849700ca009c12f826328ae19941bc83230bcd0b160508065071e17c409f82c48be30094222837502a20a0c5db42c59232248405987591245028603280a1058a19b43388f5312ba3a9c2d7897106ee17c24b8cea71ea6006c20b929b1b8d25761f882c48be3009c14282628bcf179c2f889cb0eae27222f8c75d0ec6277a2f3c9db13ba1d644e343198c5e236a162c2c5050a0b146048baf0632088c0508065129a0aac4ae802b0bce332c628944713362cec4cc87570cca26722f3c94d0056088c013897104c6179c4ca8c0703c63252162c66d0589179e20083ff0c4a193c2f389991336401c2f84971804e006c93c42c5975e0c6460482c5129a088c0508065004e006c79782691dbe47ac10682631332193c1958b60858b25c414087c3058a19c463c42c5975e019433282c498f32ebc0328657133625c414087c313321d8c4c982c5050e009c0108265078615c446c8aaf01a125c65d7896b0632088c013801b20322ebc18c80a10ca626540f2866d1dbd0b8e0988e52847b05647264237847a0b8c11b41e1a76a07840f18970981b18ac4d54baf975e3026050866d1e15300e313862516312ebe3368bae97731d9c3b489da927b24f44ed876913912ebe03283df01423a9a597c395272928863b0866512912706319898c937b1af451049658c662c62479c9dd0eb6276a162c999058a2672361c56b1dfe0f7c74c456b87ae0f6474843e986f20e3c13143198cda0c62192c0f111e90c660508f0b198e332c03289650632314432b864f1e5e26f41eb894c86332594192944706323ea459d431980ca028478583e911e6511c20083ff16a20c641a7899912d625343ab876306ca26744c98f2f07360f0c803856b0d821b0a479c99b069f0f7c753432592ca0fa417683fd11e60c9c18c8325069e276c4bb890301e226dc277903713810d3e1f4896511e60c9c032834f127a2664548c763132524f63b28767138d0d3e032896507d2194c479832706320284785893d08020ffc1eb8711133225ac7ad875706ce0d3c4ce891112f614e43639006927b02841428f2e91e70fa40328b51112e0ca449a88f30dc603c449e496587d20194191831f128a2a444a387571292259405988d092cb0fa418f8323128a019454889470eae252418b8935014224c41b28f2f0cca2592548c6570c9e24c44dec0a1198e332c6288f2f088210f42008d5f1e16009c00d82691dbe084493289738df21cf2361c98f09ce26422a1c0271a510fa61f486c30a861b0c33880a11e163a9c03283df11b22f2c4c64965804e2ee2375c3b704c91b0e0508f0b00ca3a9c1ef893907e20fcca2b929c87d30fa41fe86c30142331c665806512e6186460343e988020ff430482f705d617ec0508f0b00ca3cbc1f783e88d8717ec0508f0b198e332c0328c5118063cbc1f4c3d7165d028620083fd0c161b0c37589bd0cae193c1f48a910142184c4d386fd12750fa6200802700360ff44ea89cf12ae1bf43308945041a25940f182ab1d8d02864de864f0cae00ac361860b087a1004013801b08822a4430983e90da61bd46af8c510e7a084432f843d0036250c4aa825117e601c405043e98c9e195c0158065175e1d7c5978c031286510c18f802700360fa41089366980710041fe86d50c1231441758ffc975f10041fe89d90dfa2522597c40107fa265c37e89389523193c015806508020ff44e686d50c12197c62882eb05ee274c1f7875f132926f637586c30c16019420083fd137a2a44304865f165e2ebc30989d10eae274a5d7c2f705d601944ed89dd0eb60fcc4cc4b2f804e1b0c37589bd15221984329825e952301941fe89d513ae184c3b189cd134e32744e249bd8dd61b0c305806512e6275459489d712861d5c18f904b13b125ce20083fd0dfa197c4a289470eae2522375c60b08020ff44b9860905d61baa4d9c9470eb625224b9c60b112e1b4401586c3004e006c4b989b30cae193c80486b318a208344aa89430d06078454889969367182c361806513ae26cc4ec875b1f1e265a4d9c6c313ae182c21e89b3132e121c32e80b311d126ce03283ff07fa1d9c4e28f970dc623fc4d984e9137a15ac26d46c38c160194013801b00561b0c5978c031812511c10890090d7e303461b8baf0c1a1d7c4e98c6d8da61bd43db4c37933218344ca4c0d8d86302459794471806009c00d82110bf60e2c4064c0998062cbc36185fb00ca195c1458baf0c1a27443b2880d13292ebe59786c30c1619c45d78b39179623aa550c307154120369f7880d2885301e21e8c51050a1972601c60b165e09443618baf167201c4473860d11d5150e2208543063e515c3354b39967226925d7cb1b165f1b0c30583fd165e183c4d2867108452cbe305801b00420ff44a0860d127625142118ec31f2e125403a4a9186ae3b42361c60b0ca62ebc59d8a910ca62ebc3058b3b0c9e019420083fd18062cbc2fa86c30d82301c3088c0112ea26d4213806f01e22402603c0650db6)) (q (ReplayFast.packedGroup 6 0x24fc165893a849708240ff814b0142019412584010a7e0c949bd834593861da44e7432588020ffc368890713861d8448b89d284970824032824b13a21d943b389cf13862694165c3fd0c5e1244211424b80ca028409682c51805082616280a100ca1004104824b0bee04b435d8c02849707fc0a582c5132a092c4cd853f0a82264c4c7832512723cfc1654325858a2654125899b0142019c015820903fe052c20083ff068a0e64192872703c232521a2c2c5029607fc125899b0a82263c29f899305960824162824b1336052c0ff853f132618d44b581e51da20284359873b0df225ec24d83448c6b0b1405080650d7e1f0c39d89990dea1d744ce424b8142019c16280650c8a253412589990eae26740a580270c6a0e041c646358412052c16280a109373eb446c424b858a028403380650e1e08240ff814b04962c6c49c424b84963b443e181e512d5092e0338645129a009c0c2838111223a146d188c30f6641cc7768ec68413052c01382090036092c99b8341058a26540508067064a25ac357863513321e6c7fb4325872e0e4c4cd86451299092e1628209132a077c46481ff0296028403283f707fa092c4cd86a900ce1c3c38286450c823c9c6548cad129a0c944cc8763132614e44c7863503fa24e43098f2f0936265c30e898c893717ec2e286370bbe12444378f290f3a116424d91b88c6b26540ef8401004e006c1fe896b041e2bbc30f880b132e21cc30685c50bbd0c96125820903fe111421e802700360c942a286b72252411c1074325858a08240ff814b0a72263c31a88971f2e0c944b54635804e006c31a835da252083a125c20903fe052c162853f0a82264c4c782c5004e006c12584f1133240249cc424b858a092c165c4f11331092e317898c841307fc0a582c5014201942008209049614fc35d873b132617bc37a899d0eba18944cc424b858a02840328c031336019c38784011e5e17bc35a86db133108260ff814b058a02840328445087a100410483991806400c33f854509222632104c14b058a092c104837d0f9d08264cd8065004e006c1048fa913321d5c4ce86651751092e1c287ce83ff052c0ff82c50596092c4cd42cb858a0284032835d059604b44ca88670e1a019a165c06501420d741658cef058a244448389950c6a24e40f281e3100918d631a898c92230194050835d059633bc16289c1058a0194050870300ce2cb44488c031329224632281e5100b25341c9896a86bb01940508cef0e060b14013801b06ba20144e08c03266d201603280a1058a26643b18993131a124433f435d80ca028467784010f360d7403280a119de009c00d8b1b266d1e6e013801b0c4a18c499b456b8726315a0ffc1ff05a30194050900500ca02841ef91da85973b843868eda83ff07fc0a5824b814217e41cc8027129507fe165814b058a02840328bb913b6019c488891903fe099c0ef8027003615ac361839307020a2499b89771312173c57783a50c9a20144468891102e3f8c79b82d11e0e36ac29492ff04950b461ef808d1b2907fe0ef89db062210041fe81fd03fe187c4bb89d116521a9c30685c50bbe21d43cd82d107ae3c1c25e8914923301944ed875f17de277a488c06513b61d7c4ef8027121a2f3a478c02711e124360328bb91392028401388ed11e3025424b829101a20e04895462987b23bfa165c14b059618a448688f107261f0a478c90d11e225dc050890713a2251c0f28edb1222294448ac4b5136d24461ff89110d6e12ea488c90301e226da483c401120d24360508401121a1ad460685ee921b009c00d9129041e23c656f89aa8c53009c00d862911e20844814820c91e3009c00d8fa923d518a60a580a1080223c431489078d6a17da478c02718ae1f0a314c2cb13a22564032802712ee1abc7c681e7101621cc12f86610cca275c2e285df1356183c56f89b28597052c05080270bf21acc39c86f90732098a0a5c2c5014201944888907122a247c0a587670ec2248449186b30dea1ce20a5c14b121a2454894891e8297246448a891f120e0ffc165814b11e2254449086b3098618a24a8c2cb122a247c48382c512220284032840107fe1c0c3ad8cef12460e7480386b70c51052e48a891f120e0284032802700363e5c3c1927712421ad403386310e1a083c0a58eda922b241c162891100ca1da448c88cd121f125c2e14907858a2444032844508020ffc0108441004a254448a891f0ed21d7c48c89230da619943bb86f50056030c0a689070e4e1edc67186bf121e24341a18e531c1e065474c4915858a24444a880a100ca10041ff86d1122a24643b08923122f00ac3938572922b0b1448889510f0623c429b8915088a10f41ff83fd0dce0bb426f84e9122d25460328445087a0ffc490854d0eca247c260c6b70981242e35e84c08dd7009c1f4462981e224522f3ce9102ae3932162c43d004e006c16283f118d20b1414183f0858b1bac0328445004a0fc416280e706ea0e3c0a88bb71242247c3ab892301662cea162c5e728ae0bbc05082c50dd60fc401580650c52255c48589590eae2d82485c40107fe242a2f3c0a1058a1bac1f8802b08020ffc01084410bce02fc06183bb07e60bbc5d7862912ae25444ac890b87221c9c9e2890a92a301943b1875712a2256c24b85710b812ebe013837504c9179e37583f100ca) (q (ReplayFast.packedGroup 6 0x4c40a58155013e07fc168413f827e019a0ffc445087a0ffc260854c827f019438680a11d460f7c8024131829603bc48180ed12ed03be894809f8142019416e8131013e07fc49e813f11d5027e09880ef013e08d416186bf18d9027e09880650eca03bc16283fd127a197c594809f0c1a274464e8b18813f04c40a582dd00ca24f404f895c826303bc012814b02aa1114104815105ba0b14050806508020ff44cc897b0d920af411b899b06aa019c32f86a30e0a1c343b18b29132604c449483c928b615c433289910ea62e1434482190bde265461b85c50e923d247b0887909a2037211bc2c5133203bc0158c6d0d7e0d12077c02502960554222820902a20b741628065071a027ca2a82c501de08dc4b5899900ca26743ab830b133508de16e8065058a0e34077809f133226743ab85731335027e0a58155014210f400d813f013d03be032814b04120b742e380ef0ebe262c1a3802b046e092c36d8f2e849710041ff8727247e1b5466589d30c1a276211bc23500ca00940a58155088a08240a885df28a903be03285c7058a0e34077814a8413052c16280a100ca08dc1c683f70b8e1be4125923d046a08221fbc065058a08dc1c6814b014226644ce875713361be4125923d12110e361fb8cdc846f0b14032840107fe401c11b838d127a2664548899a871b052c0aa80a1088a10f400d86bd0a8e17e41c180a5278908de1ff8401200e052c0aa843d00361894671838d0e6a08da1c6c14b02aa1894671802705ba0b1405080650cbe199433f8b2924e2097c248812d0c6e2ce44ae42dd829605541628065004e00840ff86351332266c3ab8763133a264c31282dd12e2199412f8aaf0cea18dc06888d885bb0b1431a806503fe266c4cc8757071a2672098c97b02aa111421e83ff0262394c72f82dd073918d603281ff0296055421e8027003624f42e386250c6a029433282650c6f0a0c67146358296055403281ff127a171c5db8625888a00940a889710299171e47987650ebe277a16ec8930a9907fe0a5815501420194222802503fe0d1416186bf0496054463685c70ebe0fdc2ef945505ba14dc48284f51371177e0aa843d003602941ca86c28b8f0b0c35f8c6d0296055416280a100ca10f400d899d0eba264c2b980a5072a17e482b853711ea13d44c74573804a052c0aa84450142092c0a88bb686bb1b4c37a802b0f6d0d3e1ff84ba868b0b1411a896b061612f44c784f509ce23d4117899086170194162814b00560c2c4ce875d132614dc426430b8dea1b4c3db86bd109908d603283ff0ebe242c11a82e3814217e40a58155087a006c17180a10bf2052c0aa8445004a47c2171d17b28a908d60a58155088a10f42a3823502aa111401282330eee0534671830b05c625a4079897e85c70d1c171430b924e03cc496423588020ffc11986d300561c9a119c9b901e625e20ffc14b058a01944cc823301df08d429b89b503fe01940a582c5133208cc29b89b502aa028422280250496054416e80ef12010b7635f82c302aa10f420083ff0636415c16e87271f9a31bc0af8c4884971afc37c837f0e7508d61ff8c53046908dea2a8383014908d605085f90296009c11a86f904120e541314235936a02840a587390d7e07fa119c3f70da61bd401587b70d7a1afc104c9b503ff03cc4ba414b858a019420083ff029607fc104823706ba092c11982350a7e0fdc36985c6846b009c00d89651806083a119c24b06ba08dc0ef8209058a02840328401068a17bc35d893d069e25d44ed88f3060e2a8432f866510162ca418587f304662ea45a8423384320ff41578235046630040308491084d0d3e050806506ba0d1420085ef0d76082449e8765027e23b21a2c24b06ba08dc10481ff02960b140328401004e006c1fe820f04221bf42ef8765068a2ca44e8860d069e3c2a1a2c76908020ff437e853f07320d144e2860d0ae63cba2efc24b046e009c00d82110412052c03285df07321b0a2efc40107fa08dc00d824b004e083c37e835d13aa273c2e289750d5e077c10480a100ca24f44ed8aa10cfe202c24888731672177a2b5c40125990d7611b80a1004e006c58d835d0a73100435a86250bdd08de11b824b8296092c013856a849701943618208846f08240ff814b00ca10041ff824b0b9e08dc31a893d0a721b1c31b88f3200e0e36013838c8c6f08dc12585cf0c6a052c0ff8065041224f429c86c7058a10041ff87650ebe277c80386c3121a0e6a31ac065041208dc0a581ff0a7e0fdc369840107fe171e01587270d8515ce1eb8f0a87ef0fdc4e5875f138d0fde3b4876113b908de10481ff0296028403282370a7e1acc1fb85c70ae6411c49f87611291171e36881ff08020ffc24dc72705ce3f5a1fbc2370d66052c0ff853f0496173c10480a100ca073c34c8c930e760e640f041cf8d661b4420083ff0e4e1edc2b986f9039e0794768834313021d844c54237849608dc4bb89ab07ee2b7c4a343f783fe07941fb862f1dbd0fde222843d0c161b8c1658544846f092c10481ff029602840328445087a1d9c24d80670c8a1c3c1fb854512de08dc30586e287ef0284033824b0c8a052c165894f11e2236a11bc6a907ee0ff40f28ed71da22a840c1818510163a1472293af1b4621cc3f983df010a036404785df046e1eac2e392468937082403287671636) (ReplayFast.packedGroup 6 0xbb4735439d88021d2a1aec997068e26121a9c07104a504fe09f86130c1e2752055c6bb01550d2603c8633179502ae20080aa868b01e400d8399012a220a196c07907fa01bc212430d8d5a2a8490d871685c704b42b592ec859705fc20b424b85ce0bc41f941cfa09247a20dec1cf1dbd01962228441065a15ea010c98d134606f44d4876900ca1e4c4d189a90ed20194015840107fe13c44cf802116261b5c3908efe8043008417141bd931a0c644d68761075606f403283410f0226ac125835f06b623044a7896d201e0d4c165893b061a0f9a18cc779013d0c2e18589a2838b26344d189ad038a0c2e4d48af313460ff4278899f25c22b4a010c341004e006c01080250616334c489835912d90b8e57989a2838b1d840328781135606f41a0835f06b60d244a7896d12fa0d4c49d82af04b2257a0dec76100ca1e044d5824b1182403c45e88710dda14844cf82e323b206f40e2892b273a23da171c30d061e24ec47b8631119d092e3f3824b0aa21554495849b13410b2e0e290c311ed08be1178217813e1d54351840107fe22f44388217133e1b0425d90030a3e18fc38a422f87561bb404f87550e8d085e27384f50ee501e603c82cb045e085c46d422f863201e210bc3fd00f21244211801b00421094427822f042d02ae32791e480f302ac03280790f020d1210bc8eb11ba139c46f40ab81560b8c46c821711c90b8e03c86b305c623921a7c2711d510c76352860d0dbd0b8e05588d900f21d841ae88ee842f1da447540ab863a01e410b88dd0d7a006c0138021004a0d3c29b80ab05c60e74174854285c7009c012801b00420b8c03c439d863a01e410b88dd0d7a01941f782e7064631b4475875d11dd0c763758078863301e41ff89bc86171af41ff8541098507964ba81e5139d085e013801b0042009410b830b015601e437a86d308020ffc015869f0d662b32185c079042e1dfc46f82cb09ce23aa10bc8ef00f2100410b86bb0c9e17bc31388da842f0c2c18c88e5059623ac10b83fd11ce236c3098491063a23541ce8cd111d21874211439d863a235416588eb042e239c03c887f0fea12fc469838f26b50c7618582cb11d60ee47ea84f511950b2e16588da8633019403c875d11d60c64119430b80f2009c00d8021004a1e2c3c2855885c71e2c3c2830a842f234403c8401004e0ff430f878907d2203209fc9cf0c22273203cc8ed013e0b8c00d802107c201d403c8061045e0ed409f878d0f1e0e74317831d07ea1a84272942d127e270c4b78993042e183c0f284e289cb0b8c00d802107c201d403c813f0c5e233c46e44e386b64fe209fc13f11d50ed6171801b00420f8403c809f11d20b5e1fe861d0cee108a11dc3fd0cf219ec211413f827e0b8c1f08027004a006c01080ab00ea08bc27588de827f0b8c00d802107c2027c03c83fd0f22124464e84230c16187409f83b511b2027c3aa88ed0d462d3c45487f3062a0b8c00d802107c201d403082b111ce23a446984e30e3647b446688d703be0e4c95a413f85c6234447686a3013e1d541f08061062a2d3c45488ab0fe6403c11d8217027e265c4e682d707ca261412c895489c70d843aa86a30dbe22ac80788a310e21dec47786ed180a05bc38c44df84b20c9449b44d18506350224cc9450c1a25021f0c09f100e19f476188da876b0b8c468439d8d6a006c010807900ea18ac1fa42e387fa0ffc04f839d05c612442db85b509b6027c3c688eb1342139c25e899e86ab0bb417e825285c7027c1ce843d0882126417183b506aa0cb21dac3e115ba134447d83b511f1134626883b509da26c2268c9bb09e626ba260c78f0efa0cb41f0c4c107c226ec27b89be898323f448084eb11f50cb622283ff08820ff426d84df021a1602171c43d073a110424c832d05c5126e1ff83fd021a138a1fbc06108510f8627784ed138d0ed627484e511f90e7619683fd10510e3659c89a686ab1de41a2c02700360084012830a865b18cc46d43258de20e941a4832c86172b34055430993b62bf44e842e380e63b0a16ec4010d421aa435185f7139d0b5e1d2834907c1082617a820885a31b4c7ef42c588a6451205dc29d01750b0e1af8bbe857b117c9c3424b8eb20ed211bc32123d108d62248c8684671acc3414215894630e202fc46f00bd083e00c90f880a70b0c029420985da4e4a0ffc02f258d07860ab8cd8839f07844a0893503ce24c20a5c30905ad04fe10a821712c504c60cf8e3c81df0edc18b837307dd02862b681b2813f052c0aa809f026203bc05081ff027e12f4119413f80ca028409f814b01de1d6c4bb81cf01da240a0e7c09f014203bc4bb814b14a2082209fc14b013e03bc162896b01da03cc47a8a51131d0286077809f0da2052c0aa82c501420194222843d004e006c35982e3046a151c09f8a510dc200ac3db86f91e7e14e41078265046e0c940e78a20846f23d42768990846b0b8c04f86d108020ffc24d82e30a6e027c3c180ef02960b1403281550d862a2a09fc2e301de027c0a58155088a10f42a3896f14a203b447e413181de0b1409f813112d6266c04f814b02aa0284032840107fe07fc677839d200e1adc426413f813e052c0aa80a1088a10f435986f518da1ce417386e68263027c0a581550142111421e813114a2153409f814b01de027c0988a5112ee082607989b68263)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf9e00d926287c3006c84243b980361bda1d6c01b23190eae00d8f3c874b006c7ee439d8036419a1c6c01b20b10d7600d84c48537006c2234029803600a212ac3e304aa0a6a19cc01b050a19bc23b9165054a4a74130825f06720774110869f0cd6144c0a941498036013c23b9165054a2abc0a48265044219ac33783c90aee054a192c72923a502e619280b8869f0a94934432588b23a440bc87b4817302e46ca42d7811a43343d541698036308a05cce9f00360e3405c40ff913643ea05cce9f069e3a7c74880b9064a3a8c74c816901fe38f20b4ce9902d20d7205cc2d7007202e487c4393914e175c9b240b99d3e006c05c838d88a20c948c693711d490d9e866883e81730d9c05c437b88b20d861b0847e86cf3a7c1a7ce3f1d460c94141834f1c790d8e25a8c1e86c3210488786fa869f116423f8841107e1f447e38fb705260d166c3903c81733a441a280b91d460c9474f8e9901ff3aa4389834f009a117423f80ff23ae2104149904f0c9a3f9c5e441a1981e48b207fc45d08fe20fc7e391951066492c07f854f1f6e0a541d88841209e0d3c0978ea90e2619343a4887d075a4dc40d040b9864a3a7c33688a7108220fc3f48fc71f6e0a4c8c5862d03a63a647428ea704d202e2192c3251bed0d1619283451d463a7c6fb8e3d286e0d7674c8ea90e2614144538841107e443c295939f0a510d2634883be868b0c9423c80d30072062c89a432da27a098a117c5d7045208ba192c31305af0b5c693431d8a02162c43585288633006c68c40b9845200dc9a640b5803600f4316926503ae309c05c80b50e4600a437f8315894e49aa188c8590f8e03e2186c28328050c2628591c685bb0f5c15c42d7857e3a7a160c02d1b290afe02388b3114d0a66389864b086a4dba117c64d000e0d6c15c420d96ea0f5c85c41e5854a2abc297801f26f9078e4298800838b0afc16087948387013487241bf8a0a22d20ded1f9213503f63ad875f14f903e607e800501f106ee1b38363147906d600d8c230785066e87780d082a7006c930413f8bae212c45340ab88b24952052cfb31a11027e00d8449283901e62308199232a3edc0cd8298804f310439691af23a203fc01340658aee2e52013c3b105310096a118f23046208b4767402186b60c3200dc3fd00f2008400d862f0771006e0328021013e0b5c0108079092a00941fe801b004e3c0c782845918fe11fc69c883f1066153c2048e05000203148d28daa804f009401389d7004201e424a809f088a10f41fe80a50f222714055891d0a96148c7a28f4f18fe352c03784c08157027c3c8807900362554010809528821302052c025004e006c01083491286265c15789630cca00944cb89d713aa00841a48943062a027c3aa83fd13b21e4c1d5832d11fe02940df836107c620ac64e88a517022732052c021065a23fc03c8955092a0ff448e8095036a24bc0dd8ea11d3e3adc6ca4027804a006c4aa89d500420d244a18315013e1d5405587750f121e1c4e689d9138a2e04455900f004e24741a28bff1949009e4cb83ab013e1d540e18c0507ce0d74157825912c5006e01083491286019c015809f0802009c00d83ff04ce071410689cd03c6191464a89d70e420c2a034d1931db90096034802500ce19e404f4069804201e424a83fd08460082012c02100f20ff40128495192d009604f867300420d2403c8495004a04fc31f80a50bf60ff47978f0b045e3d4c184806907aa3a9a012c13f004a027c20083ff00561c843398cca804b04fc010809f0eaa06f41a48319084a0c24012831d027e00841a481df0c7e029418882dd114221dc40b8153128e24c426f893282a722544e8896112a60c9412c8982804b04fc0de8425063200841a48341014a027c3aa8445004a273c4a2899913b6255c2ed8895044a079443c887f07260dec438900f123e05444c3849b074a054a184c13f0612138c4a24309813e1d54184831d932a22dc49c43098432027c3aa82af0622250418e93410e910b7604f875506120b7436f43198bf604fc052809f0ce608be04f877d00f20f34010849508820ff47a48f531e1619ac22c829314b106f609f809f037a00841a4801b212906f63398ede814b008404f843d004e006c133822f00ca04fc0338349041a098c2f880a506160df433981bc861708ec76382e384e23b4211dc2770f8104fe2fd8021027e0d2424c422f84ce01940e2c0210692189c1714065804208ec04f4021813e130c032878f0041019620083fd038a187c032860b071a08bc327839c845f0714032860b08020ff430f838d1352130c4d6809f13561bb41858791045e263210bc2810cb907160e280650c16027c3aa893b1352300430989a7134a198432f895f135a19bc1d9839d13561bb410b91dc838b027c3c7831900431e340e2802080cb027c33b806509ca0ffc1fe84db07c20fa425d43e187de027c2d589a30f0e1e343bd83e089cb01941ff83fd1ea24d5c7a144e3855e26621f0c791013e1d541f044c38986027a032c09f00ca130e3bc877b061501962a8809f0eaa01943c3878d0f220f864d689ab1352263435183e0897f1164691923089774d647a4449b813e19cc7314425813e19cc78543ef9d4e0fa6339809e869301e424a834887c30c4436f88b90fcd0cb603c8493065906f6976812d03790ee624a8422876b) (ReplayFast.packedGroup 6 0x8c6e181a18ac606842b180b90a8211648da85f71bb238122fbc8410fa2116495692a10bed18464248e71108e41cc23b856a8bef376470792411be1158ea0985628bb716ac27545639bb238622a0c0b90a82158c22c8c0f2369158e2b18fa108a60134a128f9d074a19bc73e8fa3032a16bc5a545638cda3d722a0cdd91c3a19b470f452386ce46d2120ccf91a09014601d81d7078a09040288b228a07148c69041e58a06008205dc7130c8e1502011c0691b8e02e405d80690c3a079401186108a7b16ac2ed8d78804702e42d5845908fa20fc239850b1f8e18fc6b89087232a3edc6918d8503260a4c1d6853d21ae008c12f90a90521079605c80bb00d218742fb84770b56116423e883f107620cc31f8dc5099a0af42028d850bf60a940f2866b03261d142b145f7817216ac22c847d109239c442390731b4630c46878dab04da19cc2fb8dca8c3b183c6f6861d1af6464c0b48de88c3b113c20481690a2237a43ea8d8e8c2337148c98d708c1f19b46e445f787be4b6c14985cb0326069c5db81cc8bd313ac6db45c58a2217122e3c28525a517160c186e880d302ec05c84e3087601a48c992d9108220fc3e28fc7210e4654730819303021cfc06b811b27660cc221dc4e30172171c22c85ab08fa20fc424883b1ce217a42fb82bd0b8a37c470284eb0875171622885c48bef386c9f086ef1cc217c60c993e28bd316ac22c847d107e20ec61884511a9a345c15e84771a42177e288829a8b8f138c2e380b88bb7133408d85c88b8f11646fe8edd0b5611f441f88331076431415e8d2f27c239122e2c0c5061a096a2c5c4510ae7142c14d4571a2e634822b6c43923560732271c4510759137e1338ba1047512ee141944c887313943148f0e868b0c0417d81af26d9051e271909e817702e426f80bb028e0d1402690e51b0a11e422a83a506d750946e2414789be02ec6b8847909be02ec22a814701720d142d28459009e1204420883f221e20ec23b829b155e13fc0c9927d1b8a506437d8d84828f02e426f80bb028e34146188d6e828f02e41a2814709be02ec1b585a508b211e4956848101aa12ec42087d125020a9483b8a85003e064c132832b066e341c0ae904c86d7342c6188d9e868b137c05d8dc2828f137c05d8dc881d738fc1d28f2c81770dac0a3834508b202e405d80eb1cc63c2c95681c39c7e3cba075c3130386387205dc36b0172051c1a280bb01d63b1c21c8e3f1dfe116413b85598e2616948da8841221e413c8224439817202ec02690e51c9903ae02680b908b24ab4a12855501d60cc428b856c81d709b405c85a508b2120441f8fc71f6e0a4c420904f009a4ab4872808307f2394c141825f03a6409c01b801301d610dc85286731ccd03ae01b826d08b2120442087e9221e0fe421c8c1f0a521904075455588b24ab402690e50ab102ee05d83131c0902ee22c92ad01760c4c21d454b866245fc21dce3f1c1d02ee091854b04da116495680390ae215547298df118de031414180bb087515c613685a508b212044248e71108e41cc420910f02de1bec7308df108ea15ae01c80c5009e336c870829303260acc40481c88acf116495685550ab3391471f8ed08aab11642d28481108214044248e71107e20ec3e892ad02ba065c09b930f233d152e1898dfc86e30e9477d436b828e0dac05c8ee1009a116485e8e651c7e152a1b5c3450626387a0a3c0b90aaa051c7ad43319c7e3cb20a3cf5d1e0e051c71f8e5f044b156484341478ace3cac2b590f5025e0f5465e8cc104da11644208847107e350c8398fc7028e4b140cc8297052a08941728819059e05b41b8836b0e160cc22b6c47308b211e423f883f2696348a2b5cf2b1cbe50dc84381950f7a441483f85af0ce63d7a2b3c04d284a3bdc453847323ae211c41f829310c23f1c41990870a9e392c2fd86731c7e19ac77c8ed50e8a0f7c2d793608ab33f1c41f90f48aab14dc1a241f1802207c229bc3131c3110ee02780c50072096c21d884f21c2336c5b9807310424a7c50d831b147113be0c9852e868b02e427783451102354405c8d39009a439469084590a6d152e7988175059e14862d284b5023641b43e680f8868b02e4277927f068a14822a1c4c70ef616122a0c71321bd0d161a28d168a7334e46908537a55a148e71f8d40868b02e42d284591a72120442087d108b24ab46a082a51c7e0a0c1a28d208a4302e4277927f1aa113de01f891a89df02e427780b91862352a277d2811a69137e27784df0cda371a279c193265112ee6868eff0976368226fc0b90246137c336845308f2332c21180771c3a464c5bb8f61074a398a26fc0b90cda137c76f44ef8cda3d6a276cb7f1c1d13ae1ea930a89d307440e684f503261dbc3a2943289cb0f5467244e3a362121226fcf0b1eb612ec6a744db8b4a0f7c8da88491ce2246c0e644c5a17a3982261cb771c99130693f8d2e89773f048d88fda89370cac19b903d1b09126613482cf0e220dc203bc039018a01da223c29325b50216887815d0a0a021431e8528810b02148d140b981723a7a0fcc4730755006e00d81f880a3006c02842038036080a222c01b0bd1110600d8a448217006c085443d80362df2212c01b0e45103e00d840e8813006c8b2440180364efa1ffc01b0acd014e00d805287fb006c8b043ef803644321f4c01b22dd)) (q (ReplayFast.packedGroup 6 0x229c423879910821fa43e291af107e02e4a128451025e01e41d68ece825f004c0348403114e212473880b9009a509422885db01d5020e00980690302114440f812f0c16094423c84030106109c096837b1a7221ec697412f802611440348181103e100c04380228177423c7ed40138a6e004c05d8087080606841718f071c324a2c11d8d4a8027004c120812f0176504c11d8e1f226e18b493281450cce1092120c12f0176100c05c801308b2504c71f823b1c1e4ab4702423b83ae00f4062804f20c21f8c0a08028825f02ec0438403025e09041718dd904750b8ea0980ba825f116420180b9002604bc93f8538847711e40699001069103ee239917c81d308ec17140bb81f602ec70c8313080601a407d84010d3202e40748f5d08a6352c7ec902310860e943378f9f090903a6319826d01d1100607d8eda873b12d450340fb817601a422c84030d320e742008039017246d422a80fb09622dfc78644b18072019c16584ec81f701a416680fa88ab11648da884720e601a47028229059a4b1470f82cb1c1d10061ce860b00d2116423c8403084e094405c85a5236a211c421907320463f643158d3902fe05bc1148af6873b0e742008ee116fe37f2200c39d00d2100c6fe917f01723b742b38ec6873b100c26080b8869338349458d1e859b175c2d288a710820466136816f096102ee0438403034202ec05c81191eba114c0268069074a50947ac42bf805e4c8a08cc459236a20fc419854f0bf63f1c7db8293108e41cc026942500d2046415f8453074a3c2411492c506610afe305847927163d8a08cc04d284a01a47708453074a3b7205dc0870806068405c804d284a475c05582930bf602ec1128f588177169402680ab0bf6475c14988a71082413c887942500d204642eb80bb0662089631f81c58c1611e49c541198aaa3b1a07dce3f098903a671f862881074a2c7a58ec680f31b3c7e3804d01060fe401b85d7038a01e408c82cd045607bc30b801109ce03ea034c0e900d23932074c2bf00d2024c3ea86830a6e11441d68d3f0626382a049c403017101a629b8069225e024c0748e52812714dc1a4845908fe21044239073107e3f1c0348093225e212473887d1080602e4228815722e6421c0748f2d044a096c23a82670b5615aa112d12f1c1d03a622c834908fe100c05c884720e64d1c0344093a25e100c05c934708a901a6201808700d211641a4847f108e41cc42087e9209e18fc05c853701d2116423f88470f3241cc42087e90fa2413c28f80d902ae1f54112839d04da175c11486ab07264b140038617057210dc31d86ad0eca0f3c0498138873b3b7418c8dfc86930d241ce84010a6e44bc0238403017233dc3d291050a81100629b912f00c2048c31a439d869214dc033806108f2100c04380690462182c12884271446034c20180b90cde0e749c0828f1ac90e7621c83f116dd0d261a48d211cca100c05c8537073a2dfc6f8439d809a50940b48e60869314dc3418401073a019c8978123069114ce2998408873b387c29b912f051a075c316832d0cce0e72200c40301721a843ea840106323d8a200cb7f08023532350c403010e01a405c8d171c3e00e495782871bfa383c01b822904d20b3c96287fd0fd24a8c6fc81e88d07100c11280b88c674a0469e4611865a0a6a29bc0130806397c05c92811a96229c41f8fc7210e14da2e8c5d111610dee69785d71aa1004e009837b1bb2504c6f8401380261a82262ceff04761a0a009c699114e2104423904f0fd241cc009837b01d112e62eb84b1896a39d2074ce651c8a09b42eb822f006e08a40f68e5305660a4c0e98bc080271a643518453114e2124738883f1066211c839884108b20fe420184b11c8a00dc11480b9204e16949628e53051e096c6f88083009a47442a79425098a0a4c2fd866f08e6462c335838d1cce074c27f8cb1002603a460f44b18d46114c4538403096202e42d28b770c2112c645388410fa20fe422c816321d61414229863f108e1e648878403045202e42d28b77262a18cc29484b109720a3c381825b0cba31842e786150bfa0212351d28b06f63482350c45906c2393234cc08708060682341c713072519e61c28c3483b307e4239865d05360e5c399851303b20842323c427144503fe02680fe8c83165c0a3463da0e6166442384848c6f05a47674635a00211e40698349851a400405a81d7069118ce2d2845309da18463088dfc89db211c8398229258a13b2315c633080602e43158ed11a5e0f541188b6f26b62dea319cec71fb234e2315cfd904524b146a04629914e46cc42088471a8a413c3f49073045d189e11492c48c4b04b491046119d72096c0aa82670c21187e1f8843914a5183e23a93c08bef42dc87a45418bb63cc222ad2811a81068612080b90a82008c0d08dc708aa029c23c80d10b4a17dc33985c30c4e29822fbc455014e11e406882490076169433990950b860fc421c8a5688ab115430f8d7088ab49ec6e44241804606846e380230342090405c8541009a11e4307863f21ca115402694251b0a0e946e242418172150422c91b50172008c0d088432046090405c8023034215042fb84590c4a342c95693211a191896421902319f202e230fc4591b564ab430ed3211b6d17de42190230046068405c8241004606846e491090045158e22a83a48a83) (ReplayFast.packedGroup 6 0x1c3c40140239606004e05580930026008c026836a8047004c05580dd012635c40119281038902ae0af845901ba11cc05582af08fe20fc419804d23ae0a4c925850b012612fc23c80a7002603440d08023053649c429a843907e2187c52a862f09ce296a0d0c4790cfd057e22c81e5002636ac23f88491ce2211c83981a11ae202ac0498013113e36dc940816d1a1e057c0c990a120fd068600981a11ae1079606e80131b9107160848d0e83434c84011415f904e172c2238dca81bb037402680ab0126004ca12823a81f719b46bd40dd8026008c04980ab02d2116423f88410fa2037407d9173221235b207dc44f0a220a6c333862c81bb44246bc40ab81ba013400980fb0806024c0d0815f015617ec8eb8293284a07146f1415f8806024c0d080dd08b246d441f88330a9e17ec7e38fb70526013400980fb284a182c23c815f271636c20afc0dd0806024c0d08459236a20fc4198fc71f6e0a4c2a78841209e443c02685a516ee004c07d9425004611e40af8deb1b1a4d149208f2c82bf17ec305938a81f703740498023002603ec3378de706ce438a07dc0dd0126008c22c852281bb004c06e8d7702be35f40498459236a21247388843107a210488785ab002605bc08d84b5242242348c484f90a7a064c27f8d7f098e03ea0afc0930806068400980dd1aee18fc22c91b5109239c4421883d1082443c2d5802303be05bc08d84b50a4242340e881f325de079206ec0131b86004c04984030342037423b8459236a21247388841221e1694305802308f2372421184bd278a046c25a9211211a46242e48bed02be064c27f85431b95057e8878dc91b8a395c30e4109809e00ec0eb93292642439c014810906d904fe2e7936a81bb4424011c15f0026008c6d14027896612b406e4023804646cc0134083896a13f2013c25502be004c6d58403027e008c04184590b3a11f44239073004e057c0098229048235c212ad371004e0134041815f002609545ba85a323a202ac42088471b8a36ac14985fb0fa22184239866b0e8a1fec6db82850936098212ac15f002619bc6e542418cde372c6d5804f054a02e426d92c502ba36dc6c2822b850a49a209fc15f0026343a041c02702be004c0418dc3009a057c00993730475020e013815f0026100c05c85ab090a20fc41d80831b86113c1d684091b8a144415e8d848107057c0098d70804f057c0098241004e020c68a408588e619aa041c15f0026008c3058479114e20fc41980851afa01348e8854f052617ec9c58082810b008c009815f1b6a229c41f883b108e1e64114860b08b211e42ce80850c2a17ec09f4085804617642e9801302be36d4453884720e608a42018459107e20ec2ce80b9258a3cc4419884118b23154305847907f20a9409f85fb0442101413284cb066e02146c8413f88ee4ca41528193271619ac6f587451f9d009e01188a7108e1e642eb822b048220fc419815f002604fc8d7854f0d9e17fc01388a7107e20cc2a785fd235e132c367804d23ae1cb41d888470f32175c115907310821fa48278459045209b41668c83045e185c1c982b9000e1b6438483e305761a1209fc023114e211c3cc85d7045609040af8013004636ac2eb88a71082413c42390730fd21164114826d059a320c117813f05660ae42ff83a704a90abe41383090326131c45d9194845708ac36e86168483057c0098dab02be008c0098dc90452229c2eb826d072604fc42088470d9a17f482787e920e61e641178649000e185c21b863b05761a9c36d88b1099612bc06dc0db07f5057e15787f7055e00b40118a4d02be0b8c12081691d990b8e157802302be00b452688111d9d0abe7d982e3064a4dc40af82af0c6e3b32157c63f26e2008c026815f114e47448d780ab108e0a4c14a82970d9e133c2fd85fd0f3221841978c991dee19bc2398ef90cd616a436d87450ed61dbc1ee82af102a185c43a86a90bc10cbe8e8937102d2008c45388470f32057c32d826f055619bc7968efd0b8e1b6c2ae432582be3b1c1719371004601340af860b08f2474405582930bf6196c139938b1df50b8e0af802308f2100c12082e31d9a34d470188a7265221240c980b916ce39c42d583251dee50643378e4b1df2056483a43258c1611e42018551099a0cbc2118bf085c7057c763844f0806229c41f883b064a10240b484ff08aa0b8c05c4455a6e613dc5c7432582be37f2120c15f1d8e057c1208ee082bf3ecc0118459080200d4457801324562c0c0af80ff97e603fc78341398a0a04e40028cbe85530f2415440ff9e1a1714726407981b203fa011c02300f23b1c785866d064a3c3203cc02308b2100c03c803504d641542d580b880f3008c22c8edf0cda01e4770443b8a0e2c1456a902a880300d4a0a4371908212d42924349854a11dc2a8866b0ce61d141e184ef0ac10b8e22c8edd006a09ac9d0424184e6196a011c403004508ee0b48dc481073c046f5407980662f92034c00b2765004e00980690302114440f80790026100c21d4079802601a40c08079282201e40348013014e06042288479050e034c0514079802601a40c08451103e01e40098403017201a4228808323260e9479240838026020c03c8403010e008c034803901720134a128181187a099c2288371045203ac097c5f724b501e60098403010e008c02680ab0bfe))) (q (q (ReplayFast.packedGroup 6 0x9be22e80b9010a36b424d8035239a1714789412f825e09bc6d682691b7104be22e84b1045210040978db8896311746d684ad8b564ea2253c5a51922396a24dc0b9010a393c24c81690faa3c521f3c5ab07cd0b2e01c82ca89333c4c5bb8e4e88fb108c51944559bfe391c5bb8ee6880b45a434744039bfe369477292971d0d0fee70d80bb1c1d0fe61148b1c833f4b746e28d850b22141c0cf8485108220fc3e88fc7225a43ec149800b050a361c09d43ef9c3237f4702859d07cf433c0b043e1852608aa1b6c59d219d0af676d84011e0d07166d18dab1b8e370c5f98db7038a372a137c2bd1d9209bc76942bd84ea0af2180c45d08010b5e22e8360857b09ac77f424f88b611747134105809e330c1768105049e42020f2c2930cd506d614592e882fb1c9428e4167889e144420440bb82f60f5c3888d11104a1262056c7ab011e00d476c4085802602ec0b391370cda114c146803d02aa02144638ba1075a19bc794806b02fa31cc7288e771c7a39ec0d2859b015a37ca0bec0bb02ce01ac3368085007a0a345d0866f07e2004c15e8453075a231c0da817c80d700f48008c5b012201ac1f041b59e521b5c18082ef05f61a1c34886d3191233ac0d982db1112065c2ad8b4506962d320bec0bb02ce19b40be8084834b1024933853282fb00f41468ba1118e3f9c0eb83bf0cce1a2434a83ee82cf0b5c0f280131b32376c0be844f02ce36242888409232635d20b3c01303ca36646ed8daf032e45cc0ab8fc50fba19bc1b640bb817605f20a4d077050a3f2a05dc1e50026113c0b381490a220e942048e091c0202ec2278511081235d40c083a51c6238047048403007237ec1658f29059e0f540b681a5161a0ed427084cd161d069622782df0d8a1cc42a6414982ce079400981491b5e0ec470440bb8026346c71880470175052622781e502ce05240da83ad002606941d8c2a5227231120dac44f002635d46d38d13006219b41d68ddd1bb602a422f879f106648742fd8477054a19ac33781b507ce0f24297414982ce07940098149072700e49c08f29089e0eb45bf8dfb1c0237cc0d88e310cde065c13483928293004c2018d750cda11dc2278149054a0a1433785c7253a312c1f38f9b0cd5059e22781e50026059c6d783ad1e360ec41fc88391a750ec60098167089e0eb478d804d1ca243ec3dc87d122e63a4a0b3c461089e07940098167074a0ec41fd8d611de2376c018822703022e740c993350e7d0fee00983fb03020a1c834873f03264e348ca43fb9b4e344c0188227218a432485743b1889e0e9400983fb07f2004c8c98d9882cf029c22781e5002610140b383ad01a60ec46b08e77103a3aea1d8c01314563ca422783ad014e06c40989195050e1ef43378a13220a0ec20b3c0131b12059c1d68dda880b029c22781e5002610141d681b108aa04c48ca87bd220a111a22ac01303ca101401c93811e52113c1d680a703623bc473b8ebb04d206541b5444780724e04794836b0cde0ec2202c0131b12059c0b48dda87f7376c1fcc03926bd0ec61348e491d123bd40ad930e87270af41f88a15168a0a1c068436da61e37821b5c2870cde0fc415e8b44826306740984167809a059a0f2c0131d420b5c1b581e50026464c7a8436b80263a840be836b089e10242888013099a16544328e5c86d7113c1d680131ea10b5e0b4817c852f50647a8425587be169c0e641a59a3620e4718417d8cda02120b3d38d21f5021604280131e09057e069906282730674939408580263d3c0098f5302be004c0d28255197232d409c8ed904d608a40b087b30f5641cc3cc88611f8e20cc7db924b0a9e3e9c1498297052a132c26785fb0bfa3d44042866f0e8a3d5c36d94010572185c354870707ba38ca09cc01302fa004c316926524820a4c1958e5d1f6e059c3dc8d810fa204e20d2c15f00260b5c76c8229034a3ca413481e306cf19bc7ab41a5809a118400983670072069216bc4030846057c0268461002600f433781a51eae3ca41f886db0e220f5c5ec87ff17b505f6794826f02fa0b5a0d2c1a51d410d9e05380130482100c213825101a6288a0d2c2cb217a39720d0c6670c21057e0098f53034a19bc31f815f002606820d2c0132212385a0d0c1a11db1068e0d181a503aa38bc99292e8834309ac0b082291eae3a840d087b2865f4b9c1974339974a0ac45f393f317d10cbe34d851d0d1a17d2192c3c324c9078e1eb87110b3e1b6c16e81e30ee10716114817b05ba0f5c74d849882bf057c70f815f03890b8e2d0811b02de1b6c658832f01050686839930282bf06840af82e31b920c4c192432f907a1f82192c0c7089a37647b3830d04a2286c69b8f0c85c7004c7aa42cda262431a15ec2cd1e51090612082bd1ac50b3621c8ebf1d2509ee2d0811f159106860d0827a857b090469d82291a6506860d08c44857700a4157c4a701c90686201828f034109ee338825484cb12f49fa8a0684ab004c6e04241a8463c741168eca8443508ca2442038812080c34041e58026385a0afc15f1c3e071600986711c2d057e13381c50ce2057c6e441c584ce004c2018dc11eaa0686229840908ee0a949e98c45267e21b419c9269003e088434686890a3a2abc2bb866a82bf11340638d6681bb09ec1398efe81570a4c934402385a215fa009c0230026100c0b580b88127) (ReplayFast.packedGroup 6 0x39c4994866f032609546e540eb9b2a02ac6c287d51b8902ae056941901d602b40b38139228202ac6e38f611eb63c2c135845b20a102ae0b3815b045202ac84c816104d60a4c6c089251082206c1158f2c8157059c0ad82291b863714241884720e64b146db866f1b960f7c98182b704ce02aa0adcf091e0e07946d54139810a059c7818dbf02c23604420881b20be3dda075c0ad02ce50647518e911b2a3a9497a8160815b03ac09c828525ba08340568039270245c40b48f2909fe06c40b88e491c023bc4765815b032a118c0e2844682e303ac09c828525ba02b40b883931c1105c60758139050a4b7410680ad02d205c40d8819500724e04794816906d619bc13484391e36046c0f0417182d206c401c93811e5237cc7288e7704d205c2056c285059205a405642c9841a03ac14292dd027239740ac8dc0815b04e476c81391c2e03ac14292dd027239746e08f511e0a3bcc13580ac857b15e43354285841a04e40759141050a114c8a88f051ea63b6470b8f4f09fe08a415e8e5d032a05743378f5721362d2412a42bd9e0a114c16583a51e523d440ba826907aa06742c781cd0fca41cc15c4285827203ac8a08f5302723b6409c8dc11e9e083401a91c10f6641cc782826b045209be9818366841b04e475041c58fbe1f743e88fc7242d067e229828f04de105a09cc0eb033e00e48a08139038a4b749c081691be2383c70d8e1d1bee37f470282690b32065c114925b26aa4c720e2d1411c3a37dc70c8e050cde0b8c710413981d6067c22991510072450409c92dd270205a428781b1038a08347858e631e5e3d8461d815b0b323bcc3ee931c841b114c8a8816900724e0496e845d09fe0834142819521ea210441f87d11f8e46dc00591ab02690a16730863d057908360b4803927024b747848eff1c9a056c10681dba1c619bc78741c588ba3a147538e911d323a941148269026246841498287077e09845a181db206a222209cc19f01d645040e281391eb616941428c911cc50a162d291411e16114c16583a51ec23cbc0ce817520fe441442286f2827303ac0cf81c508a6454427f803902720b2c20b815521ea21043e882851cbe065484d428588ba16941b1426fa2a211bc197865d07720e1428e84a308321984130413981d6067c0e2845322a213fc09c943708ba43d44208847107e1f448398fc7050a0af40ca826f02690af672286271ca50a162618f06841b2124738883f033a166477981cd1ca60f547264139833e114c1d280eb038a0a144248e71041a3b6c76e8ed102723b1a106c19f01d6071401c820c850b1bcc40d8f58841b114c1d2931f090a211c42490731ce2083479686271e1108360ce866f0ad907168a08ea708ba071471e83611d4507161658ea31d0a3a64748822904d208343378eaa833f03ac23781c507d20a140cf80eb038a4b746fb8dfd1be2386c01a91ac850b067c6b8426f801646da0cfc1c502d203ac0e2819f050a117496e82bd08023c24726922904dd0af622e8edd1c8a0674137c81b02b247da0cfc1c502d203ac0e2828504de03ac0cf81c484df4b741378d8502b636da137d2dd1b0a37146db81950b323bcc3ee931d1b55071613781c507dd09be0e28d7083cb00d422d91cc838b11740e282bd1b85071614281c508ba00cc8e641c5850a169407581c504de11bc5b3922d16ee20fc4218d851f8e20f4164819303c90b2628b857d098e4fd413ac11b09f109be1378dc308ba0af2137c26f02e6117491691cd23ee00d40ce8edc84df3714916819d16ee20fc6c28fc703cb0f8491141c5850a11740e28f2b1b863b6c13a84ac838b09bc14281c516ce05cc2d2845d245a47345bb8841108e212401a8e45221e2184738866f1da20e9477183d909d20b220e2c0eb050a09bc2d2845d228211bc6db922d02ea20fc42492f91f8e39c46c2851716ce100c26c84d5038a50ac0688a60838b0e940f294330e9a07120f2c1930af207949114403a0e215f45148dca84df100c142845d263e370c795826f1db5100e202828508ba100c0b98edd245a06748fb4405850a11749788403850a11749168841107e2124887883b1ce236dc6e28175033a101487442859d0a365422e84011d2109be01a827520a9078e0428f428273169409c40eb8cda03aa097c0851b7d03ae04280eb025e3b920b8c19d06d504be0428ead1ee2388c0b88039050e04bc95782cb1eda39a42d0811b143d04be0428f1104523ab4794826907aa04bc0b4866f1ede17041f88e2a825f02147888f291eda078c0974171810a3ab47b88dcd006a3c44068822904d605c4794828508f905c60428171011e1ecc83982dd025f19bc7ba40eb817202140758ec90b5612144248e71025e00e42758ed3255e0b2c22a412f810a100c075c0851c2a02e4042845d01d63c5c0978dd300720a1c13792af0cde0b2c7bc8f871cde4be4964426f810a3c5c79d8269093104be2d5845d183103ae05c8085025e00e489a826f01d64abc16584a71e8903ae0aa82870172021424c82690b56121441f88491f8e39c40758e55032a2b3c91140eb88a62c2c0754499817212640b4866f07e216ac21c85c11745126605c866f07e216ac21c85c3174509be0aa826f02d2060478a87d51c9d09be2d58453093212141d288491e2a39c4585412f81720214068812f050a11f4137826b1b7d)) (q (ReplayFast.packedGroup 6 0x21403f816902b63ba40028d3102c637fc02094250171056e0f1802500fe00140428d470cde05a41d88f471e0638540ad8f4c83c719b4002802500fe11bc0f181ef851e2e8400a8019231619849a841e79ec2398c8aa8ea683c7009403f8163000a114c8a88eeb02e3143c229828701a64ae20b1c025076201fe042807f1dae19b403f80051a5e05c403f81631dbd05c603f80051a5e01fc337800502e23c8477c8e8b0b5e36a20b8c02500fe048c0b88edf0cde3a742299151051e00140f1848503ce211c0fc85130f32287476385fb0c0a508c30a869f0b9e1ccc32e41e7804a05c433785bf00fe078c0028251051e3b1ca118b5b10da0a9400c826116be105c1bb8b7083c7168c2d28e8e82e300140b8807f1a5d05c6336807f1dbe04bc0b1cec71bfa02ee017844a80ff0014042807f1a8e01fc33680851e8a02e47a4905f1086408c9e740ab8e661a7a03fc0bb000a352c002802500fe02ec22983a50156348416b8d168157001401280ab00fe048c05d828f0cda114c239829b0a2607e43378e9d143a058c2fd860502e21a7c39992f30b9e121442387991a9e08a430a41638b4a34aa05dc66d004a02ac00280bb02c6057c00c8f071c320104859879f28ce462a0b1c02508a602ac147866f00fe02ec0028d691eb611cc14d851303f2048c74e8a1d0bf6181434f873325e6173c30a8799108e12144b38f5e81e310b420840bb80620094229807f08e60a6c27f83a5015619bc14780bb03c608b49468e211c0a37c42d1814716ea058c00688411086443c3f490230a4e14a49e6870301e24bcc2e781ee83c73c2c70e8f690082078a05dc005004a01fc22984730536016c50e86611fd215d4216900a80ff001403f8d4b000a0094055807f06823534693848310821f448b9850280ff021403f8f450cda02ea07fce3f1cb502ee03f866f000a021421382511e06089c2df8ec516f501fe337866d000a02ec6b4807f1b523a8a05dc025015619bc33680050b7e19bc762845322a2094407f80bb1c7e0cba05dc28f16b6114c32e8b8703ce2d941cb837f1f8502ae05d80ab0cda009409780bb000a0214018820d1c223cec2258efe841b09442138f03044e09a430340bb800a009433682510176350421682871a72353c134822916b105c60028d38817700942298005017604bc0b3c28701a6062c05140bb8cda19bc012845322a2145c09780bb1c323c1c7ac8f5f02b7010432040bb81763d2c71083fb1c0902ee7b48f2f1e1602ec7b0412f988a009207fd423045a3c2a03fcf9f12ce3aaa012c07f004a3b6203fc0251b820094002807f04d63c1203fcd491e0a089c01a807f1a9103ee28d915080ff44440454025810a009476b80251b4600940028d2f01f600960028085004a01fc6a340ab810a00146a3407f804a0014687866d00fd029606a815a80ff0294012800500fe02ac0b48d3f0602347203fc0a525ba00942278005081205a427f807f0157116c2008d3880ff34fc6928d6b21320a4c7f4819327cd0096012812f0cda02ac22d80a525ba0094018800500fe088407f41499bbe45c207fcd7125aa361203fc07f000a2fcc06a814880ff001401280ab044236ac3378dcb00fe211c83993031b2902ae012823b014900963368025010a02ac22d84011e0502ae01280a5010a02ac07f81691c4e355478a40ff9e2e05c471440ab889e0214204816702d213fc7368f151efe058484c911f0f560a4c01f8fc5220e3ed2012c0a5004a02ac336845b01fe10047a58e0481ff4b7407f41718082447a07fc20d08b600c485f90550f5619bc2cb8fc71c72490c74040ab814a00940b480ab217e05c46c0845d108219bc86d8e36804b0294012845b0c7e147c200817101fe43fc748420d84d63c2a0b8c031245500960528169004a02ae1358f08804b02943368169004a02ac2e785c7014a001422780d5280502ae88b911c814b00140558171014a34d20b8c0ab1b4605c405580851dad05c605580fb82e219b476f8ec71aaa37f2055c005041a352c07d820d0156010488f8f0681570014055820d27063862115c66f0b7108367d980fa83cb15e420c40fb81f6370a0edc0d50b7e289207dc0fb015605c6002938281f705c40ed80fb03b60104337866d1b6637bc0f1c5a3028d076e7a5866f1afe168c242884320464f5a0e2c17b274d05c60028d0e8273035405f40eb885616e45bd40ad88ba481c8d890b2815702147a280851f6636fa002c0ad16fe04e40b880ab015a059c0759141000a39747828ed91ea6056401a826b0452023c3d9907304dd04160278477054e04140ad4171800a3b6409c81c504d600d40758171000a515404787af0f8e397406c8d591e9d07160028f0482e304e400280ad1e9e3b6414b8f0504d6410209cc0051b8103ae0028ea08157078c002c0ad16fe02ac056800502ce05a46d18e451dba116c74281591036166409c40059db603ac7428da31c8a43d44208d810fa2470400284f3242904e65e18841000a1f448ad40eb9d0a3b6c0e28da310b6099c1a78bf2815702b45bf80eb027202ac1f38170838b36048814171806a05c40b48f072382360442081da82e33c248d68e4c82b7308405e413981d600d4055813902d238f4751836d197d04e60758e9102c23604420921f1d4903ae6ca80ab015a03ac0b48d851b56370c0ae905f1092) (q (ReplayFast.packedGroup 6 0x49ac26a846f0c5a19a407840a5a16210fc237857b09aa0faa02ec37924c9009633785b9004a03bc02e8005003619bc1a080a5226e00f40af915106ee0e443a18b57058a040424381f720d6076c7ab810f171a0ebc5b541db84d6063e0878d491e0a08c47a9410f821e063c0ed8d210faa35320edc23103cd063e75382311a4d043e7488e4d0faa3c22052c05d000a006c14580250cde11bc64d80a50cba1c941c5944f021e082a052c64f01de0174337846f031e016c3a180a4831f0014012866f00ba17b437280ef019e06c40c7915116ae06eca2a81da821f0c7c08741db83f227dc8378f9483775154504419f94f6293c74b83ae831f017400d800500ff0ddc932405d8456001400d805d007a44240af405d81de0174337807e81df0014920801a80bb001400d828b004a03bc32e802b0e4a454428e8693094610b402e416591324e6c666876914fd0176805801523c201743f582d3187e086a077c64f01dd058e44b8fa91e7103be002910901de00120a7ca6914c21d9c52940ef81a640040c49455141a28243b38a02804b1954002801b004a2ef40028bf50cde16e4002801b051611bc015802505a6043c337889708a603ec0778f0e82872ecc5ef82b1170d05061e0931a81f72e940f787bf01f60ce415893f10ec62faa097ca2514ae28dc53c83e514ed0096328800500360a2c1058025063e0772012c00500360a2c1d084530049043e61f835504a63ee410e866a81f703ec2c685a31e3503ee78f85971e3103be7ab906f03b501ae74a85992661009692081888037006c0028025226e114c8a8818b0286319a02fc66505c5009600280250bda006c22991372002173403580d31d3a017a071c665278e2e5202fc0fb0315009600d8453000a00f423782c5077219bc39e81708037001400d85ed004a00ec071812f000a17342f6803b0ca2037c0c7864f0ca619bc23783f100be4e5c08780732522197c142405f87e2015401d80750402170c02f80ee825f0fd402a85f300e90446237805503c600ec8568029062a4542071c0250036038c08840e587fa0abc8a840e3800a01542f682db05da08140fd83fd01ca11bc02a81e3000a0cf407140e581ca1a5c1df4111804a001401d801b022211bc16541118ca63ce4002410f800a00ec79c40ef841e088206fc46f00aa078c85680fa804b001400d85ed0b9a00ac33786530ca2193c06f80fb031e059401284871ffe406c147915101de04bc77f8f3313fa28345058665056d037e23782ef05fe078c16d82530f45009600d864f0ca2194c33780050bda009408782db03f6081c1768101019e037a080c05b05761022012c1650036193c32886530cde001431f828f22a203bc0128eff1e66280c4fd83df056209bc7d489f881df1bfc88540df82ca058c5068a031722282a051c4d7022101fe03f8f5680bf017c0dd8a4b06d228ba02fc9ff13f60d94506405388de02f4661819e8037017c02a8005007619bc16480a30036014c0c780df03ea00a40a0926481bf0014161805e80a7015406f82db0d120b0c0fa83bf03ea015406f8c2525e6043c23781e300a62fd414280ef0776053a00dc00500aa037c01d81fd003601d40808126856f1d5c507428581fa0a12107c05508de197c1ae841881bf00ec122831b00e9028e15b805f800a0cbc32a915100be0c040c7405f80be30fc164832f0caa45443378657000a11bc1dc873d23c2083c7fb8fff0146037c0b28a0314161d7c50740df859219bc02f8fff065e195c237865507721cf40518c3f22a200148f0820f1fee0e9406f85bf167e280a051cf330146280c4ff835713f50cbe0c8866f00be3fdc7ff82c9000a0a145fa80fc850b3ccc0518285140628340fe835b13fd0a1679980a302c7280c506835f13f5017e002846f02c61fac21682850829006602f80188603051493242e397ae0ab45dd42d781de4992164c46f051e001416482cb80e20a1494842c9851e0014161c03b22450ade002803b02e10a5e6f78fa31f663e62147c005050f4424067421984321802142c6610c5903f696f80fd199e296a137ca01141628344178a0284d72e2c8ce8b8884732be459a8b33166e2cc411c8b0884c70f240a9424188de135428984190cbe161211dd109000908b6a18943b16822cf2110cf291e6616a40f742118a2a21a2107c46f0cbe50e420c41e588de197c0f2420d94ce1d5c53541f9941a50ec50441ef976a4fc460b875b17c1078e36b92fc83bb094c10e862c83b716fc06a81db14ae0ac451b419f805611bc8ef82a70cc24b920bbca5714860ab451b417183ae0a041084167860610b402f4163850200120adc51b029904be1a88b0715fe2c02051c17702f6379a012c025172e0b0c5e3834b179901fe6e58f6527d23d7a012c3cd284e2e5a00cd2e31622402a002c085000a01fc7a140058cda009400c846f000a07bc002802500323bac229915102e200941d880198cda01fc0028d4900fe3b6401280a3051e01fc0028241025e056c0af80190062098c1958e17215e1e843e88e5d207a3d3a0adc12f00b60094051866f051e01fc002824104a2114c8a8886d054a2abc00c81dd04c2105c0cf8a2d0cf20ddc2bb85690bea1ad43df8f56825f009471f80a3804a04bc051800508a6059a051c12f004a114c8a88005004a114c0698287041e502c051407f83c6) (ReplayFast.packedGroup 6 0x1fc1f8401b804a006c002906b058a0a342df80190146108c5fd8bd70eca2fe2051c03b02c500960029109004a006c00280d1064a028a055c60d0431028e002803b01460b5c0b840a3810a0064002803b1e9a03f40888004804b00141928085003200947c98f4d08460242012c23b01a1006e002801b0032109c05180ab0049028e2278019000a0214800912f226e0a341f880d30812069429886d10da6028c67040ab800a17b42f280190036109c22781df010a18fc88480210da6377c1c64021819e029444b86e50041006e00c84270035029604880559eea375c6ae8f871e1e3554716401b80aa006a03dc2a708ee199405f91e120661faa039cd471e9208c4781402194d2291c5358a530dda1d6c0104055800a0154162828680ab00640028085084e01cc7a6805508a640042df80a501a641ac2048b5700f5029600280550b7e114c04280191e9a01cc21385ed0bca028c3698663071a054c28d8c3f20d6063c07540a380da01ec9f8929281230834534407b97fa2fec3ab8bf880e7001444b8fa9222601560028019084e4424067801b8b7e41ac53040198cda001400d803b215a0062012c44f042d008e2c88f08803311bc00d805503c6001400c844f0b9a357c8a8850f0a1a49ac10b401b803205a4015866f000a0064011846f00360bbca2b922480370fc400d8c748047006496e800500460bd417382f105e602440918ca1185e33a46388c850366094c06a8ced0462065c50840238cde001400c807300460092029c05b00a5008e00292dd0046006a039c019000a173463a8737225e17b406a814908de1b443698e9d03c603f401f8c8d19fe33eca128c6a804b0a04002801925ba31d4011844f0b9a11bc32e802b1abd008e17d86911112499200dc5ed0b9a052200cc0050b9a11bc00d828b004a00ec02a81e301be19bc98080190b86008c08083f3077a0eec0d786cb048202aa011c0050cde170c01d828b260211bc02a81e30b9a008c3a881af00e61a7c26a92be80e70a2c16a873307360f043654023800a19bc2e18023048a00ec145930103aa11bc02a81e30b9a0c0c26c820900e61ccc39280e50d3d01ce979941e8047001401d828b26020754237805503c617340da820b224e0b54039807b00ea049c8f484d90046059a03dc46f00aa078c06881ad22ce0c0c24f84d91fa501ce145930108a6076489b4019800a006c06f866f004a01842df906b003201cc210862c80e704043379457020219bc14581df0416449c44b902506e60e2416292f302a2412ca2a82388033006c06f866f20d616fc012815f00320be403d80a314ee02940398a7309ba12840d440a58036037c337906b0b7e009400c807b14c2028e02a846f00e24a4480580a50946028c32a91508147198405140a5800a00ec145930108de01540f185cd0cc20294051c00500760a2c980846f00aa078c16280d10336068c0a0810e80f7006417482f9004a0154002803b00f6049c03a407b80320ba417c815f0cde009403d84bd021501ee002803b05d20be402a80a3024e01ea051c2f900aa11bc20684dd09464544229916b01a100660af80050036037c337906b0b7e009401d828b260211bc02a81e30b9a03ec122932500324c14209841900e6041c39987250d3e038405184a90a32014c0d84107833e19840bb8f0e8033001401d828b260211bc02a81e3264a091403892912016006426b86610336114c87882c502fa454207dc15f000a006c06f866f20d616fc012803b05164c040ea846f00aa078c2e681b50416449c18182d501f6494403a8103020e1064097839702b606ea097c19f1e1e04bc0a140fb800a006c145802501be0754237805503c600ec98081b5060603ec0838fd281f7001401280df003600ec1459301097a0754237805503c606d4181815f0cde16fc44280df000a006c145820b02be19bc83585bf004a00ec237805503c6043426b925f0e4a0b14979819b0cca03ec380829706fa0ceca2a8b30835f1c9419a8210835329dc4f884f514d9067e32f81ee82bf0094002803b01be19bc088c89702e1037e012865101be0014237805503c60fb40af40df800a00942f6801b0cde0d0423785bf02221b9483580df048a07dc21083f3076e0ef41dd866b2636193c0cf823f048a0154800840f06a6104a0cfc0d1033d04c60988e1b1d4a06547304131826237dc0cb8df08223006c328802501be00140fb8111000a0a2c0d740df80360094328866f1f26037a085c5bf024e2212072c0e118cd037e00285cd0bda00ec06f83c50cde16fc02a81a903f6039408584bd087a2212088c725022106be10081f70736454437f811083530a2c79c416789b20dba078cfe51ec102963998b6c804b19bc2e18025000a006c14585cd08de02940b3865d00561ccc39280f103521a7c17f81e304a6005484a41a98a264542078c02b08de0bbc169869f23c2135428980f10481059e01280a5074a001464d8167068a057c00241679d3a080a0afd15101df144c2ee40a5804a006c002843f014a19bc077810107e60eec44e4101863e06d2077c0a5000a006c2298c9b004a42c421f828b0caa0404077889d03520f04087c189073d040623782ed05d20b4c8f093510cc2197c95b9433255606ba077c46f162203bc2be80f183ca15ea077c4d902cd029600d8005004a326c05290b10e9e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c10682110ce6375a108c1b706e22c5a107c4790ce641aa106c08703fb06dc03d801303fa36fc8098d81108243d405c41fd841a01ec0db81f9041e35c402081fd23ae0a4c23786030ce6075c94741fd808211b422e847f23ae211c149860320e621845b492710ce6099c6db81fd1b95083e0db807b03f2404c6c08841182a436c3398e20841b01ec106812f8172004c097420d80f606dc0a581f9041a368ca318dfc841b00c41139115251a35c2105c4790ce641ac24242098a2e0a6a103c5911a99081602d84710a761064311861b2125080e81f8b16840344bc23784510536075c13f8eeb065907f62d481d883f73f1c9ef41e5a016043c21641e39fce3b9a0ecc70f07ae0ad40ec876c82bf114414d40e388b63c2203dcd3900f607946ec815f00f6078c78381e508a23b1c0098f031e1211dc90f884320463a4408f93cd1e16180c33982a50812038c335415f80f6078c783831903c901ee03d81e503c63c1c0fb815e80bb017480041e59b56078c78381fb1c0a07f47639285217e360442090db243e3c3c78488270326069c748823d03c907f623c80191e1a36ac8e988af1b023c2c42090db0ce63c3a0fdcba71b55057e784802302bd07e623c938283ef11bc2c541f58026351a0f8c19527c5079608f81e483cf0bf499341e5a3fe40ba0f1cd390f523a420ecc2932675003e0ba81d9001d07866c087d1265e47020eed0d30df5076e3d480b883b31c3418e417b8e2605ec13b817c83ab4c540e6d16d21b906ee0b78311276d06de23c81b58032019a0d7d2571bf906b611485d723e9001614985fb000906a601d932500e906960048eda8347004c7a2419f84e20b3c11485d7000d066e00c867e831f21849e5417d853210d421b8f7b08f505de2eb90b482e3004c8a08f0282d3004c7034167802645046df416384e6505a094cb490251012e71f8e4c801f118c2c7819d0a02395c0ba885510be3f1c41d800f1ce2450c0cc80b10ac218ec0e6804b23c60ecc1e9415f9a72116c5638e04800705cc2cc845b20a22f0c18e86430005056e0198c1a82a3503c722414f9d3a32ca0a5c26d04e6368a0a4d18526ba1ee20a1c249164905061148b8714ea01c45fb40ffa55a2ddc07f8f26825f503c76b4101a84a09b40804127a2820c4c70a41118c860c72087c46f2691042e0568ede801309c411740038006002490741078452175ca0341018452175c006800103d903f690f8227207d03ee08b81e081df0b3407b4029894a00a2075c16d151103960db91e881c3010c02283a7085d033e9448c10816b09cc1148fbc815709c47964007a6d61fc400340a583e24eca04fcf2d16ee38fc73640938072107c06288c48123450478a4085802645047a3406980d207aa041c0471cf101fe965901280f7004c781407384e2024a036c5a10105017e285809e80bb47ec05a405586ca052a012c46d0411008622c824e80370c1c1d44005800a4e2a00cc66d000b19bc04280190042006c002802500aa44dc1c883f080ab01540028019010a03aa02ac23b010a0064010801b000a009402a803b00f6039404280050032008400d802500aa01ec01d838b02e1015606780730c8e01747ff402580be00942298473010a0064010801b075605a4002803d00f644dc35c8170804b001488480190846021400c80210036001403d805f004a00ec32a9123201203445298a6700da3d32012c05f00f6021400c8021003600148848427019e294c02a86570caa0094036900914cd01b63b4875f14c20ffc535405f800a021400c8021003601fc00280ab226e055404280190042006c04890090e0616fc077805f084e30fc8ea906b00d9017e00280ab20d640040488071010a0064010801b0e0644dc0aa80ef014a16fc146900901c2017c5d540ef9eea3e0c18e8f7c8157021400c8005015603ae010801b00ff1cdc03f40ab800a442405540e180e201b2055c0850032008400d809100f60014055803b01c20396932897302e1038604280190042006c0708005012207d459740e1810a0064010801b000a0244055803b00f605c2036cbf917ae1d7c03640aba012109c61f80cf23aa299c5298a6b0ebe3d32048c00500f6424c04840a59e223c5418e8f1281230014884800500f6021400c80210036195c1618025884e033c511802514a501ee04280190042193c00d40218246335a00dc66f000a006c10b80e100370084072801b000a194403d804f26220fc408083f280f7001400c801b01ca008401d865101de0214229844f07e203447a6810107e6412c1db83bb02e20e24a1f8dd528a90086002807b042e01ec00d80eb004101ee0028019085603947c7808508a6194405286591e9a035403d8090814b19442298019085603947c7800503be021431f80cf14ce298c05286a50cca197c52080ab14c903ae00c8005010a32cc10140218032109c01040e58cde001488480e50032108a072c00501ca085c002808500320394162844f01a203ac7a640ef80760442075c5c3029d039632880e1800a006c2398019010a0a6c65980ee81bf02e4756402594c6082c51988970562299c3098f168043001400c801b03be021431f85e50bda1944069900100420b441c6401b8cde001400d8025225e01fa051c3b719bd01fe22792650c5a0a8c33391210535006e00c8005010a009489b8f4d0036) (ReplayFast.packedGroup 6 0x4c4248f451ce211b404e917f21c217c472f409d9d463c1c70c84eb1e5638fc0704005819e037c001809d018a00142ce80ad01a63c2c76f8e1d04da2ddc09f81198386398a038c003050638fc722826d0452175c5ae80711759042e7028b770095034e04e8003000a16742428841018a02b425e80d3021604dc6fe9227023104de09682831c7e04da085c59d03ba012a069c59d061604e2056ce911d0a39fc7538df7090a09b4114845d108e4cb43cc80d2813b001425e80ad0006167401c812d050602740aa810a826f2ddc7268e45096a09b42eb8bb0815b0c2c00284bd026e000c2ce80390aa2051c056809d031645fc09cc139027e383a056c59d04ce02b20a3cedf02f63cba056c003027204fc768854b006e02b4729413f8e2605d40be413988ba1bcc2ac88411da205bc25c4137825a3a447428e7f1d4e09b40cf84b51d320a0c5d8400588f23b6c7ad8ea31e0e219c136822921ea211c83987990009037e6ca90f5108e41cc3cc80de814b046c052410f96ee004c72d410b890a210488784b5146a14b43228a6e81d312d49dc40e183e2397a036c45908ba3852013cdc30b3a36549fa93c5023601b401380f9183e2bbc24e81b909a5033e285847302be365400190a1090a2124738884720e61e6406f80cf007611e40eb80e1078a4c8413e843d01a2046c4f340e19b2a428424288491ce217a46d540cf9b564a149589241019e35c206fc003002636fc8a08dc71b56368c0a5922f04520acc069c615052617ec11240cf83e2361205dc0131e4d02b625a811b039a1bea03dc1952709009e25a8274804312d4167811b0375000e01081f5004202ec1038021036e01ec0138d1708ba02b46878003017609cc2d48d53104e064c23f8c33272102ee01081b700f6009c68b80ad1a1e09cc0ad40ad8042000c69380ad1a9a206c42087d122e63bac69040ad83ee000a013c1f9004206dc03d8dd91a5e09b40108d27036e01ec0568d4d103621048278dd91a5e20fc41d884710c241cc3f4859908b618fc0138d4f04a204b42eb8229001213445ae40279a4e353402d846f0c0619cc0878d53098e076401340ad8632000e0108d4b0b3a000a012c37b04522e1a001c0211a9600840db807b1a4e000c68b845d16ee4ab4281926f1a1d000e03d80211a4e06dc0128d4d08b6000c24192ad1a1e210441f910f0fa220ec281815d111e4d4c1d78136804f4c24281402588f24e0c010805b08f207940138433017600840568d4f090a3dcc01240ad88e2016c05640278042120442390730f32009c05dcdd91a5d009e23c805b03ca008423880271a9e02b630180de804f182c0db807b08f209b42eb8229000b185400282b2804b01ec01481b6804306dc03d84790026008401280271b7e3d24139823127ba35547f6911d08ae3854149803f0271009e03d81b7015a09cc01690130f5e408c01380bb04622e4c6aa8fed1e6a222c1878c6118ba038205dc07b036e02b401380211c3a00b4a0640ad804a008403d8dc7004e02ec6b8402783f2009603d8013004a06dc0108479084e3d241188027015a376470a40ad836e01ec0098021004a11e42138f490462033c013cf490c7e3b5c1288624804b009c100807b004a11e40698021036e18fc1289423025a00bc513928d244d009e05680cf004d02b6013807b0176009c03d802102163d6a013c0251c3200840138e1c804b3764056807b046200840db847904a2009431f812d178a4d3a003c0e91d322f147428ea30e26289c5ae8007035a02541ac8afa825f18fc128812d178a3a14136828316b903f60178eb31115009601280ad804201ec7538dbd1bb2508a021c27103b500a613686aa804f01ec1188202804b502403d402183fa009403d8013036e00a40138f471c2a008402086731e9a165c2408847107e41cc7e3923724860a4c72d8fe71c7e3b5c793882d044e0b72013c029004a009c33980ad0402010401280290086116c107848103f620fa056c043036e487c420910f0402388470c84b51899010e0678e1a804f00a40128027008602b407e807a815b01ec1138031251a386a021cedd1bfa487c41f8fc71dd6490c7224027804e00a60148dd9025e01ea014c0250ce6016c0878043005211e42e084c700f602b474280fd1d4902b603d90f50b5636f408f883f1086089c41d883d1dba13e422d84ab2612160c0a84043804a00a4012820b108620f441f883b041e016c0878603008600941078ea31d4a140422d83488087131c03d8dbd023e089c27c84b51db500a602d803d03ae00a4102402583fa02b40fb80431fce0a4c60880431fce0a8c14f807b03c64f940eb827f015a180c01e81b71c32318c0128b170606084c42082472126413c09f8e0e8087078c013c07b035e00c41138673251a01ec1138031036e09b470c8c5d18c238842ce8b170e1a051c85d8841001a010c02283d107ba413c3f4852503da1e5c32585d50c76009a0d7c1af1db5001e136800683c702b4236805b0c06037c08741dba55a05d421a40df854a0af455740ad83fa138c06f820d002602b46b992571b9d02b606f807b0026076c70a8041015a475c9448ed683b701ec0098e250082117423f91d710860a4c81190b303c5037e03d801308f2037c10881db1b7a089c9ba4211841a004c6e781b700f6004c106821104ce09b48738da48423)) (q (ReplayFast.packedGroup 6 0x36e24a8a8c81a7060400180db01be05b416783d501a62c3206fc181000603ac06dc45105be1afc362930c81a74c4c7d840cf833a010a062c0d901f902ee2ca93c881730ed47d8400f844e003a03cce9f00f23a92058cf091c9a48ec03c8f02815b36fc41c8dc48007000c79440a580063c1204fc0031f2102760018d488127000c65a4091800632e2042c0031e8501f60018f4e80ef000c7a8407580063d5a038c0031ea501b60018ea080d7000c70b4053800632ea028c0031d25012e0018e5c8087000c73b4029800639a2013c0031edd008e0018ee48037000c76c401380063bc2007c0031d1100260018eee800b3704001c4790032019c001800f000a00249548033201a3ecc5f287ab1b023a8c218845b1f8a2104752848521b6161c755874d104e0b840c991011c79003e00192a91d2100269548df6800b000c0b18003252e3a42001c0030012006c0118043000a008c001801b0012010c00980090046006c014827f001e009a014c003018a05a2007c7e30006092484985e30bd6444c830837d20ae479c03e40058036008c002800e804f000c12d81688027002401180050036009c014805100960144009800280a3000c02180b88027004c021c039028609240eb84412225004e0098f770086027a025c19d103620fc7e392892445009e748801308ba001400180090122067440d883f1f8e02c414980231fce006a011c0090036008c0018013024d008e011800900360014013802901a6012c0ce80130b32029c23c82831c7e06c4028826d168e19cc2df40518006450476b404b81a6206c42087d1107e11740258f068053009c00184bb0035009e01180090006450422e80b90b32067405d8481002621247818e7120f9008e0028009010a000a00dc0ad0011003e00180b900263d1c40d88410fa2003c0d1802700860314793828928a645cc0bf8e5a801f02e440d884720e6004c89793471e4d0026002800308f2008c091802900720024009800f0b76006c02780c5029e066c23b86ef00ee47bc8c784230cc2014c20c82ed048a129426e81a926fe1a3434b8237065217bc83d93070e81006e004800f20f201440368481109239c400d809c80a3037c751400f8012000c01c912f08a209fc0eb8fe7118e0682004c4790006048c096801300a2116c00490790b76120441f883b001e013c062814f14ea219c23b86ef00ee47bc280819308461984952855e801f11e400490790b7601ac028807108b6120441f8fc710821f446628cc91c3a3d6c75e800f023101c622d8481108e41cc42087e9209e04b404980751c7e06c40988a1916aa01c44338b77244d024e95681a480d704b40018ea71d0a39fc0a040098026000c01c8123001203140a793e10209002602880030072487c42087e9001201ac95780759c1e3cbc0808ed080d7487c4248e710b2213aa004c84720e621043f4904f000600e47538e8500124abc74c4051800600e423c8ea51dba3d842d5826d045242ec1ea8f2d06620c4c9578283036204c48cc402988f2000c0118005214200a42dd806b02120142035c0031b8e04b46d1922f028100a601180051b8a147c01480512642365487a88491ce242842f4405188f2000c0118d95002636fc87a883f1f8e00146e2845b214203446b8819d01620a4c6339271173236dc50c83d503361e4450a40299b8e365487a88470f3241cc420904f1886311c6d1814b245e0fe41148029258a193430b84370c7218ec36c88b1095e132406d4023800a000c23c80511b56008c0358f091d22038c78385bb0902210441f910f0fa2395c77f80930512012c70280c511c2238ca298a3702aa01d2025cfc71d7a012a049cf0b00063a440968ec70216175c0628a7480eb0444907406d88b6117470d402380460804071848110821fa43e28f0b00063a4401c8ec70bae137c95780a51dfd01460028dab08f2108c0018ca11e12328c781937100ee3812021c5a50085001606780050006048c028859d00da013c23a80e10026053c05680390126463c8bf80c521c2396c0d5819302ba090c03a905f022639ca070c0031b2a024c05c406d800601b405680d32282009a069c003228202e2056c167000501b60b8800280a3000c00991411e89009e0098e1500da03fa002c005019e009c23a80e10026053c001804f015a16740918485109239c4028918f22fe031487081ab032606a408981c902aa50dc144945080a302b4001859d01c2034c2428841221e413c9a28013029e048c6db81dd00a23612013c0cf000a038406980ad0aa2009c00dc01b1c7e167407481dd1be103a6001801b0512167424288491ce221043e2803b021e075c63383c501ae10f425e9027096a046c6ac81d11562000415691d6803716742428841221e413c9a288491ce220fc7e387c50026077c0018f271c1e32b422e819918ce035c0b784b50236356407c921103e60744000801b052a475a013c01303be35c422e92d9255a210441f88430f8a3f1c41e8199004d038605680031b2a02e423680df22fe438471e819326ee1bea06fc59d1bee11749228841221e03a474c8e3f06c238f2069c003015a3a446d580d31c0a11d48bf90e11c9a064c28281bd0df5034e0018e910b3a2ddc3798e4d108212f488780e91dfe05fc144945127f605bc08d806f964e01bc54740ad8006370c751909d21ea) (ReplayFast.packedGroup 6 0x184052811701710316224854481770e0462781888173027400d8085044e011c0f540b184e20ae2057c17f173502ae0748066814f0f5438980ea813f1c3424b8be280f309c40574041800617e41f880410aa5009e69c8d2f1aa2353c013804d8cee354a020c70f0e26027a013c26d02ed001e23481591e0d000607480010162029c03c80011d52009c69380b108d2182c0208d95089a3a44118804d025a09440978006809b0a6c75187e3103e05540a284b51c7a047406240418002009c693804101723a42013c0e90002009c75386750161009e0008e9100f23a8c75480b108d202ac2268b9b0196009c90c829b02aa446474f8e9909fe2f14230804d0e264dac443888d10663f8c06f40ab80023aa474880791d4602c46ca817901563a145e281610f66416c85a86771d5502ae0008d951d5201e475180b122f21ecc3d888611fc619dc755859f23b61b6c9d187711c7a4904361402781961134055841d004d02e68098231223501e605c8451075a00040588079014f19d47534079816201e40008139014e3a940988e9108c600bc18240798002349c05c80b11736055493a80011c7a01e47a08d26817302ec058844908d202e42b980011d22000405381791c7a3a94098902a817704e405840b980023652058c06d000303a400040ab889a11949028565250d01ee2488a0880870574447885704a9009e23493aa804719d421491c88027085422240018026168408d8a1f004e010c226802300020e9473240138046004c7ae4043804e008c000801301623d742d0811b143e12d40b784bd1b9239948bc87b1220a32c427580431ed5009e024802380460004009811b097a009c226807b024a02ac2d084b5022102ae6a5881d074a397a03dc013097a046c0588b9b01961c7c33b80e700f6168425a8a1f14aa0f7c272817f1ccd01ee7af83df0b5a33d2021c51708e616d43a68b2b0b02304c09e83af17a1009e05880130002008c9e280270b42046c50f84b5097a010c0c48147092e2caa021c517074a11142458a6c804f046c6e1900d0f6244148a386771ebd008e0008013023602c403e85a102de12d450f81510096000c71f85628003004c0118f5d00023d8a011c0130162009c092811b014e12f4011807b0246113402181b102622a6c25a8f590292397a021c11b00863d642d0816f096a0544547817f1e59010e0178041023600048c291750f7605b48118f2b00c643c41138eda804f004c0588043023612f403d8b9b01963d0401389ed096a3d148c98f58804f12f408d93b1004e3d642d084b5143e02e40bf8e60804f046c00080271e8901ee0538077029e01f2021c0130162008e08d93c500463d646e285a1096a484c03d803322f209cc09f815109fe39843d78f2d0f8e035c6ac40238002044c6e140138046004c2348449008615cc08d8d51057e3d8a021c01308d211240118125008615cc058811b014e04e40d8813101562a0c0b681571a4239847298041005e461489787bb1c8a408c96040ab93c6061404a816301562a52021c013089211a42b98023014e0334092811b008606c409889e2808704e4009c0130091008e0118066804f029c0ce84cd142e03944f740238236004c224802317363d0493a8155075a029c09880272326052c2d680298cee3d92013cf470176396a011c01300be004c22484690236029c0118027232637140198fc90bbe3982013cdbf02263d1a011c41d240a112409c81b102622a647c5850d250d004e05880d108a20eb408d81330046033c014802700861184026908701b2055c3dc87bb0f7a052c3e28835220a46f40e3803707aa03740094029823616548c994290051008e228811b0302008c71f881f01a6004a011c18108a2046c8c98e3f103e034c0114133823611bc03b859502be50a402540d182ce029c068811b000a05ac80687ab0f623f14882914700ea16cc18488270e9a064c0e383cd07aa000c39787930dc2152402581cf02660ebc4fa416780ee044c002415ba432062a037c06f140d02e679683d5017229520a8c3d5262d03768978002816302c40ad80dc816302c40a88d391e12179c8ba4163833a058c2db843907e22a5a0b1c595033a2a720a8c0dd014a11a40a8815f88a2177a058c15101ba114405284690ae6054406e80a51736061477f8f4124ea02c20adc4e302a104de266813682b311242b941519e0e029433a8f0b1e1a19dc0a18f0e81bb03746d5414f833a16ec2d084bd023612d456b80e516a5052e8a59194828712d40b7811b2492420c8c440dd81ba3c3209cc4690271037605280a70286052c0ac814f0892054413c80dd24e20eb456d41518892056404687ab1de60eb4784414f829606540df8f068297050c72641479cbe062425e839c8287029423481391e0e05cc28f80a5006647043d88fe327f6462433b8f0e8283112414d413fa02e023209cc4490bbd04de203883710a213ea03dc19503c21f7c03d4127892e2b5a091cd4b1a9a000625a816f02364534000811b229d033e0ca80ce8233119c104411182222b5a087c3df021d044e0b59065033a1ec488292a6822327b42498aca821f047c2d08d96821701f409288be81af035c58a4109951a2a4c24989e0820b38fc0014101896a493a07fce3f009503ae13681ac81d319c400c40e381ba42fa070c3b90e71037e29591770a51))) (q (q (ReplayFast.packedGroup 6 0x402b813908ea069c06180c10fb6007406393bb2779015e00080970002069c647405188120006028800102250146074806b0cee019c028814f028e050c0914053815e05fc0928a8e804f055c0134001829e000407481588003000409180518cea01aa000c0530296182c31f80510266165408d8057004a049402e816d029244bc09e8001025a0944a118aa880bb00bc035805d0302042202ec13302a206c409880d922e62a0c54e87d31f8a061429f87c70fba052454f80f506b6072a02bc06b24ea2e6c7a0815102aa218c097405380a204cc035816b004e04e40a8405180be01aa026c2311ba2095c058404b90da0e0c895404983ae4c8419f912a8027125463b853b0cc2004c7f44043854a41dc186919680831acc39c403780b6339c29d8cc3021a0282013c19701b900966938145013a009c24a82a70922122469c86771aa602ac01b8d4d08d630b4615859b0082343c88c809d004e124469c86751a9e03a4697924d253e0092020c3df04e6295c51b83f10e860b641c7830302a60c8c74b40279a7202ac0208d4104e2009c69380430f661f5c02493db1a1d012601b8d4d013a05148c085708087027433b8d53006e3534693859b008234e46a083d701561c3c33a818f1a9d009e04e86771aa634e40208d4107ae02ac38786751a9e03a401b8d4d028a352c2fc858d0086217482d886126d6009c3b88613054a428c5ed80a31705010e01b8d4d013a19dc0e28d52808301046a58d27013a34e433a8d4f0cee354c05580e9006e35340a291cf1a1e00d4697837b04da05bc61440419a4e027469c86771aa602ac01b8d4d028a01042888d210086322c0638d0f240640549c440438a22348404e86771aa600dc6a6859b028a125c9f580d71a8d01060a2809d08d6050201bc09d009a027402f8d4b01d2354469c8d27239e343c01b8d211a4e05740a28003024a12f425a811b151e062c01a80d31a5d00de2268118806b031c1634033854a41dc060801f00ae2b4490081b2801f003c0284031878e054a00dc6bd01c1005e22f8136802311242a38391018900160b5813e800701ac00b932900da005c05280df000a06d4008800307aa40343d8910502d62bb2008c06b0022024200bc09d036a004400d806b1bb24c84152800501c6029406a8073005a1ebc7f880752046021433980a900e10046052801103be01b403581b504da005c04e80310066001406a808b1fe21ebc81180b8806700cc03582a5036a02941418e3f227221b4130804b00fa074c00f832b155e064c82680430fae01d43f78673020e01c2019c06b054a05ac0028e3f2272012c0ae807c802f02940358313000a00d40da826d009e022c3d89105054a05ac01980e500950046052806d002212ac08d8003002e0274167816d006e03e43e487c70f621f84035826907aa023c0e388130009005e167816d006e09a4113811700a603e40f487c9001a1e94031401180da020403c809d000a00bc08b80170006029402080490036089c167805303d2003400880631d624eca029c1170fda1fbc3e487a700d1012603c808d00090106052805300d609c4134804900ba006a00bc0a500da005c03b8079000a03fc040809d022e01e40029173032e055c07d80191f8a0f7c03e87dd00ea0614397920b039100662c79173032e04a200bc079000a005c0528019014e06d200cc06b08ea145c08280a504e21094024401780da005c001816d0102027408b804100f2001405280eb00322a1c0c08092802f01b4040809d022e010403c8005002e012c0ab80950125005e0368081013a045c0208079000a01ac0d3851702fe053400b80eb118e2a1c0b7807c812b06149e14041814a01b4040809d022e01e400280990082006404a818502150266035847500f2001428b809b1062026414d409b8a2e11d404d829a81d7020409240a780f2001403580a704da376400d40a780f200140208019030a0a0c049c06d0102027408b807d024a102a00cc06d0096055c03c801900090106036804b02ae01e400280930033000c0da8271003201b41ea806b09c6376403e80410ce6006c0538070812701b4025815700f200141418081013a01e4002808d0036089c0368019009209b457889fb2566045c543408d9bb201aa03cc08d014a020404e807900ea06d413986731fda01c203cc0a5010202740da90130f6641cc139808d00d601e41598003044e0246990801a811b0294040809d036a021c0358293256e02146798071008e19cc03a807324e2447c00d4073814a404c3d988230c7e021c001872b065603ac039408180da029406f80050222056c025803380320124139808d0f6244143d787c70f563f143d9905b0122024c01980d922e6046c6ac807721ba451c03e84b7095e01d44138193116a4ce421b85090ce6020432585d100e1056e06f806b00320014052804904e601b4088808d0f62441402782a501cb3ed430780e48003000491341598002387a0a8c0011be1053e0008df6829700046b841498002383a0a3c0011c4105160008d16827b000470241338002386a097c0011c29048e0008e1c8227000470c411181be0014075c16b00d903960c992a700ed037e189806a81bb50848b940d7899a117c3ec40d38b42046c01b84b503a901ae000806a81a3007c89540cf84ee460a066c76717f9032e0ad8b9a8173) (ReplayFast.packedGroup 6 0x408c3d58fc5005a00040aa8e35157e01dc0248f6901523d32024c04f0006001408e81830002055439780f70956458c33e8e6322e63d82022c005010e03e40c34001800201a40278d95008a020c74f4045800603fc02780011b2a01a401fd0bf0f5e408c04c400181d2000c754804f000e00140aa844901ba01e40c28181023a00bc7428e991c7a036411382cf01ea1f2c3e487ef0f4a033c6ad8e7f1d3e106c000941a8053098c00bc3c3013500160278003002e01e40028d95023e03a46e48449011e014409c83ad09fe143c6c28dc5032e16548658dbf0cea02dc6e381e7008e012401180ed01ae48bc0968aa8800b013c01680070006005c03c80e9000a404ca1e8088800b00a400287b1220a05ac0038abf009d00a607c8e3d0006005c03c806908920eb406f8ea4800b000c22480750bbe000c00b8079000a01a402790bf0f5e1f1c8118e3d005203547524029809e000c85f87af20461eac7e287b320e63aac6408c7d000e01d4283867d1d4e008c05190ab05660ae408a8121007e002c02283a705ca064c09d882b026a0d1c1f14005800a000c22483ad005103e609c8002800b000c09c804f00060474070801700f22edc002819701f50016001801700f22edc2ca804f00060474070801700f203a407c800481ff02a475340fb8b2a399c07cc5b7152503de38e804e81ab000c00b8079176e013c11a84ab1fd5005e02780e101aa000c027801713d503be1f8843913d1035608e804e802f005c33a83f6809f013c06a8002800b3c3c7b58dcb023609cc00240ed820604aa05fc21d01b500fe01180bf21560a4c01f809480e300ac03a80c700e20bdc304403380660142048c0c507e501f652480ed13d9016602c809100f903ae01c8037000d039600e80e4815f390474f40a18c42087c19380da802f02bc0508661002d0396001808b01ca047c001808b097a4fd4070812681cb16842ca8de281c7000c02fc01d00be000a06ac08b0179025e03a804f0116025a030c06101a90386030812481b7018412940d780c2093201cc06104a1009601c80248117022c012404f809e0092026c04d000d02ee05d8190817f3fb4003407780463e22000c077000100ce2218032814b4ac400340a39ba2001a04cc02318c901c6049866a80a7024c038403d811e098201ac0791f7d008e1188006804301b41ba80d6802f016c03a80c30832122410a9286800f029400b808b00f236ac0128e91000e44fc7814017814a19d478580a50cee3c3c74886db006a009408f8e91014a008478386771e1e16b40038f0300c2005c0118f08800f001c784803d1c9a036406d80a500f2022c6d58e91004a00b45e9403d814a008409c8f06800f02940038021814a147c00e8020806b013c05e40219d223c2407580e51066147c052858f006a36ac04c8025023e431478180a101d2064c78680a3007a4fec25e8ec701de05bc0108e4d00a63bfa051cf0901d603944198099004a431478180af014a00d46d58fbf0142028c12c81550326047c2c7851f27f612f4092858901de2b1442c885f1c9a1f1c738805301f2072c1a18efe813300d46d580e51076029404c8039032602fc99e80e0806b038c072883b014a02640c9933d1e06107407480351e1a09e482040eb814a01e46d58e910116038e01291c30f623f8c28f80e31e124fec97d40a9883602a2072c85501c63c242c4816f1d21038e052851f0039038620e8f028163009404780b0806f508c1a64001806e0002019c0330001004e009800081a3034400040498092000206fc43b0001012e025800081bb4af400040bb8176000206dcff10001035e895800081a74c6c00040cb85520002064d3210001010e0218000818f097400040c585b20002061cc77000103066618000817f496400040bda0ee000205ccdd9000102de7f480008163434400040afa3be0002054cd570001029e96780008147482400040a199ce000204ec8310001026e29780008133155c0004097817e000204ac0c30001016602c8000812711dc0004091853a0002047c2a500010236150800081170324000404f809e0002042c0c10001020605e800080fb3eec000407b816e000203cc0c7000101de238800080eb11ac000405b80b60002039caaf000101c6860800080df0bac17b83f2806300041318031018101b6436800080d707bc03587630eba1da45f5406b80d61d843b38c1c80d72f9c3ac8be880d33a440bc8d9480bb16b49d6404785da457201dc5ad0b263b0200bc047002d00d6000803b24b1007601a805d003a032a01ac025023a00d4034801d286e000402e80c7089a407401ac0350002049402e80c7092227aa01ac001097a017400e818b01d200d4092844d018e47f494f806b15ae2b649268aa50cea39fc2d08f2080d7000402e80c7024a01ac4f884f113e501ae000805d089a031c8fe80350c5e049401293fb249a508c4f240698002049402e80c713c10176034801d0312515402e826480d3000402e801d28aa06240648125004a047425e93f5151d017600e800100ba38f403480250aae064c7518e910a0a05e4456406980ba3a8c02e8e431c7a00b489980f680bb007400080871c86062408d805d0192155c03491e9065212f45028a0b00de13c403d4069800203244f0405d9c86021c0c4811b024a036c4f04057896a3a8a00ec001054a)) (q (ReplayFast.packedGroup 6 0x360018005089a01e4a0d879116dd00160028002801700046e14005801e19f40098011002a001400080e4800b0004058802d0032008c0088007079e0f541ed8013278a003c00b8cbd1982045c33d902f1eba1ebc81187c700c60034005880f016a07fc0028f84802f02c401680190022005c8e040198026371c0008f5b003a03c200ac0110162004c00093c5097a038408f89ed27ea005481780178f5e408c03b4015800212d47ad401380020044058807500f2007400383d501ba016400982831c7e00d400a80c10102011c96b80d7006e19f4007401380f2038400084bd02023caa007c009002210e400b800f1b96017c0098f64801f00040048f5f003a003c0bf8f650032399a00bc009002210e400b8dcb00f2113480e401780020024009801d1ec9004e00080090745004600180010022365403c844d003a00ca008c0091d5619f4753800702f200fc058400f811611340128c5e801300040078755001203a42fc400f819203a4001867500021d540049011001e001c02280392846005c008839915f62bd41ef8e7e8023002400b80010026003c001800900221d5401e86f9070a125c0208b1e8027023c0094017871e0de401e40138eaa000c00480110126123c1c68049003e012a007c0010012003c1ca87550022000c03c80450126125424780e90cea006c01c856f00462de40798b62801f00440018079007a0cdc5db40098eaa003c017806f07e2002418f87430496011402b80d6801f000c00b801100f2003c0748dc8801f0044003800f07be004c2d3809e802f004c008808b001e043c003400f8022022c007800700f200241118d9502f242fc3d79023015d004e00080110116003c00380790012088c00b8d9502f243f4757400f801e0044045807500121d5402d80210062032c00981528043028456f80c2802f001c1ef800f0022022c015807500121d5424b8495004e2f5c5ed86d30ec62f641938631017e005c06380650719005e17b82e901b5003e2478010801301140048021002e04740708aad15561d9455140098002005c010803100221d5400485c30b7a12341ff4009802e008401880090eaa01d4008848f0052125403c80e906ba0e94027800707be2f52004c0010022001c03080e1044e02e4007800907be09ea018c00100221d54487806a804300c43aa83f100e6007c01040458022022c0014031802201ec018803b812e000a018c0010eaa00444878755205a0c8418b80170062008c08e801100f600ec5718ab915822b8402a8757156602cc572403b802201ec01d8ae7157a1d7457580b3156e0aac003403b80221d643b18abb15d22b0c0598055156900c63aa902d0642005c08e8aad154e1d8c555401780061d5402f804d002e44a40088079011601d4047803100e6014c074803b008a0142026c01100be013403a875500ce0174247826280cf0c8c816405d80ba0042018c755002200c4026805d892a009a02bc1d704fa029a028c08d012a0f2c00f83330522097a026c497002101260658065012900ee06983230da219d4372868b00e1009e01d8bdb004e2f7201dc03b17f61d84605403b8eb60332018c32307e50046008826700a10046008805d00760004001801d0002000c226828300ea1d542de803100ae01a201dc00100ba00443aa804d009216f401d86c314ad015e00090208077167c000803a80930004024818d00ad0126024809c809b01740268010809f00046ca82c11c7a3a8c8ed8e431641013602780670eaa015c1e1804c80af000404e9455000212f45018a0727f60f7c02b40678002000c3aa8067073201b400e85bc80db00043aa806d27f6015c1ef81651406295c7d581c113d101b600084bd14e229543b08a6c80cf00043aa80670b7a01a60348a5f14ba1d6452b406980d22a043b38a7a80d31d6c3b08a7880cf0004024809d28aa283c501875b14190176008800300ea1d5407380c507e202441c3838f06460c8402e80e3000212f43aa85bd045a3a5c2d6805700f90176000801d000201d4048832106461d0c2de944f0d2e1fe45cf40118006004400180750eaa019c02e803080cf000c2448a3280bb01d41c686650aee0212008c05d0cea004202ec003092228ca028c06d003e02f2027c381009b034405e4049800202ea022c05b014218648a9402f85de0bec1f940278eb22f5a008ca37147e1d743b08759147628c41198a3c800b1ac48af4001808a00040278007000a000c08f8049030a060c6c2802f004e371428585b10022372c3979163095643cc3e487a501460142008c04f005e00140708001023e055400185ad07be2afc56487df00221f1434e40498002013c08f8045000a055400180e9009201740268dc880bb0004001804f00f20384077404d8872047c0718db71b963714026805d1b8e1f7441990c5015236fa024c001009e047c0228007000603a403380491b6e0f5402680518cfa371a024c0030002013c06e807901c219f407540458002013c003800502aa000c0748087008a012405290f70f5e1ec4811910500ee2afc7b3867d1ed50126000804f000603a4022811f000e00140aa81831cca009c06c8f630a1616c40248f6b0e5e458c25580fd004619f47b34049809e00140708001023e055400185ad07be2afc56487e1002212ac38e4045809e000c0028045000e404c3d891050f5e) (q (ReplayFast.packedGroup 3 0x52005c00500150006001800d000a00043d68008801b001405c8010800b038c0098003000e02ac002807f20263d2482e8f60800b001400180ac800b000c00983f7000e02e4a1180390019000e0038003001e0014753400f800a02ac03f8d95004602ac31f800f017204b401c8bc5144d002e00c8010800b02ac00287df1b02404c3f090230006002c05c94231f11002e03b8dc6800b00040b780050003002c0008013002d002e00380ab00fe002c00cc00f0032010a001c0a9000500160028e3a80331134001400980123d32000c0011eb5005e00080091ebd00560048ee2802719f400140118012372a007c0790005) (ReplayFast.packedGroup 0 0x11e00ec0558003000e0014000800b20261ebc811800921da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32921 : (runProg 6 (evenMask 217) (s32921,get4 s32921 0) p32921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h74 h80 h85 h88 h98 h108 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s32921 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3548,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z924,(R Z4756 u8 8),Z924,Z924⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5776 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2616 u55 55),Z7087,(R Z2616 u55 55),(R Z2616 u55 55)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3795,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1128 85),(R Z4903 u8 8),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z6311 u34 34) u80 80) u98 98),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2915 57),Z7394,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4112,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1392 91),Z5090,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2278 37),Z6690,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3155 u117 117),(R Z7640 u88 88),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z706,Z4488,Z706,Z706⟩,⟨Z1534,(R Z5379 u36 36),Z1534,Z1534⟩,⟨Z2432,(R Z6917 u80 80),Z2432,Z2432⟩,⟨(R u120 Z3301 120),Z7788,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3602,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z977 91),(R Z4788 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1863,Z5958,Z1863,Z1863⟩,⟨Z2682,(R (R Z7136 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨(R Z296 u69 69),Z3858,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1188 85),Z4937,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2093 121),(R (R (R Z6454 u34 34) u88 88) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2946,(R (R (R Z7445 u34 34) u80 80) u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u44 Z585 44),Z4184,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1426 91),Z5145,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2341,(R (R Z6769 u34 34) u98 98),Z2341,Z2341⟩,⟨Z3188,(R Z7674 u88 88),Z3188,Z3188⟩⟩,⟨⟨Z747,(R Z4560 u36 36),Z747,Z747⟩,⟨Z1552,Z5452,Z1552,Z1552⟩,⟨(R u44 Z2448 44),Z6948,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3352,Z7837,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3690,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1019,(R (R Z4816 u8 8) u36 36),Z1019,Z1019⟩,⟨(R u101 Z1894 101),(R Z6053 u88 88),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2758,(R Z7299 u80 80),Z2758,Z2758⟩⟩,⟨⟨(R Z350 u69 69),Z3886,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4984,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z6547 u34 34) u98 98),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2980 121),(R Z7474 u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z650,Z4292,Z650,Z650⟩,⟨Z1500,Z5192,Z1500,Z1500⟩,⟨Z2374,(R (R Z6829 u34 34) u98 98),Z2374,Z2374⟩,⟨Z3209,Z7724,Z3209,Z3209⟩⟩,⟨⟨Z790,Z4644,Z790,Z790⟩,⟨(R u91 Z1591 91),Z5596,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6993 u34 34) u98 98),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3390⟩⟩,⟨⟨⟨Z141,Z3750,Z141,Z141⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R Z4861 u8 8) u36 36),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u37 Z1971 37),(R (R Z6131 u34 34) u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 (R u119 Z2839 119) 120),(R (R Z7357 u34 34) u98 98),(R u120 (R u119 Z2839 119) 120),(R u120 (R u119 Z2839 119) 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4021 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1363 27),Z5039,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2221 u108 108),Z6600,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3091,(R (R Z7528 u34 34) u98 98),Z3091,Z3091⟩⟩,⟨⟨(R u10 Z677 10),Z4400,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1516,Z5341,Z1516,Z1516⟩,⟨Z2406,Z6858,Z2406,Z2406⟩,⟨Z3274,(R (R Z7759 u34 34) u98 98),Z3274,Z3274⟩⟩,⟨⟨Z894,(R Z4733 u8 8),Z894,Z894⟩,⟨Z1628,Z5735,Z1628,Z1628⟩,⟨(R Z2566 u34 34),Z7015,(R Z2566 u34 34),(R Z2566 u34 34)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z930,(R Z4761 u8 8),Z930,Z930⟩,⟨(R Z1788 u36 36),(R Z5787 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2644,(R Z7110 u88 88),Z2644,Z2644⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3811,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1138,Z4908,Z1138,Z1138⟩,⟨(R u120 Z2049 120),(R Z6320 u80 80),(R u120 Z2049 120),(R u120 Z2049 120)⟩,⟨(R u121 Z2931 121),(R Z7403 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4128,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1396 27),Z5108,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2296 37),Z6717,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3166,(R (R (R Z7647 u34 34) u88 88) u98 98),Z3166,Z3166⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4508,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1538,Z5400,Z1538,Z1538⟩,⟨(R u44 Z2436 44),Z6924,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u120 Z3305 120),Z7795,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3615,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1002,(R Z4794 u8 8),Z1002,Z1002⟩,⟨(R (R Z1868 u98 98) u108 108),Z5986,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u120 Z2686 120),Z7141,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z320,Z3862,Z320,Z320⟩,⟨(R u119 Z1194 119),Z4946,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2112,(R (R Z6493 u34 34) u98 98),Z2112,Z2112⟩,⟨(R u57 Z2951 57),(R (R (R Z7450 u34 34) u80 80) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4212,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1430 91),(R Z5156 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2353 u38 38),(R Z6784 u80 80),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3196,(R (R Z7689 u34 34) u98 98),Z3196,Z3196⟩⟩,⟨⟨Z766,(R Z4580 u36 36),Z766,Z766⟩,⟨(R u27 Z1559 27),Z5463,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u44 Z2452 44),Z6956,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3696,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1031,(R Z4829 u8 8),Z1031,Z1031⟩,⟨(R u101 Z1933 101),(R (R Z6064 u34 34) u98 98),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7312,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z386,Z3930,Z386,Z386⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5005,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2171 44),(R (R Z6555 u34 34) u98 98),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7503 u88 88),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z660,Z4312,Z660,Z660⟩,⟨Z1504,Z5221,Z1504,Z1504⟩,⟨Z2378,(R (R Z6840 u34 34) u98 98),Z2378,Z2378⟩,⟨Z3234,(R (R Z7737 u34 34) u98 98),Z3234,Z3234⟩⟩,⟨⟨(R Z799 u8 8),Z4668,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1598 91),Z5607,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2516 121),(R (R Z6998 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3417⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3756,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1106,(R (R Z4866 u8 8) u36 36),Z1106,Z1106⟩,⟨(R u119 (R u101 Z1987 101) 119),Z6154,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,⟨(R u119 Z2850 119),Z7362,(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨(R u10 Z463 10),(R Z4032 u8 8),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u91 Z1379 91),Z5055,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2227 44),Z6610,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z3102 u108 108),Z7534,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z681,Z4424,Z681,Z681⟩,⟨Z1520,Z5352,Z1520,Z1520⟩,⟨Z2412,Z6870,Z2412,Z2412⟩,⟨Z3283,(R (R Z7765 u34 34) u98 98),Z3283,Z3283⟩⟩,⟨⟨Z904,(R Z4740 u8 8),Z904,Z904⟩,⟨Z1632,Z5751,Z1632,Z1632⟩,⟨Z2580,Z7027,Z2580,Z2580⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z934,(R Z4768 u8 8),Z934,Z934⟩,⟨Z1812,Z5799,Z1812,Z1812⟩,⟨Z2656,Z7119,Z2656,Z2656⟩⟩,⟨⟨Z284,Z3817,Z284,Z284⟩,⟨(R Z1147 u88 88),Z4913,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 Z2054 120),Z6358,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u121 Z2935 121),(R (R (R (R Z7424 u34 34) u80 80) u88 88) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z560,Z4148,Z560,Z560⟩,⟨(R u27 Z1401 27),Z5120,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2311 101),Z6722,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3174,(R Z7652 u88 88),Z3174,Z3174⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4524,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1542,Z5407,Z1542,Z1542⟩,⟨(R u44 Z2440 44),Z6929,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u120 Z3310 120),Z7807,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1008,(R Z4802 u8 8),Z1008,Z1008⟩,⟨(R u37 Z1879 37),Z6014,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2691 120),Z7147,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R Z324 u8 8),Z3873,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1212,Z4957,Z1212,Z1212⟩,⟨(R u10 Z2124 10),(R (R Z6534 u34 34) u98 98),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u57 Z2956 57),(R Z7456 u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z621,Z4256,Z621,Z621⟩,⟨(R Z1473 u21 21),Z5172,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2359,Z6797,Z2359,Z2359⟩,⟨Z3201,(R (R Z7694 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨(R Z772 u80 80),Z4596,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1570 27),Z5475,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2463,(R Z6977 u88 88),Z2463,Z2463⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3727,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1038 u88 88),(R Z4847 u8 8),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u101 Z1940 101),Z6082,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2791 120),(R Z7335 u88 88),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z3988 u8 8),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1329,(R Z5018 u36 36),Z1329,Z1329⟩,⟨Z2181,(R (R Z6559 u34 34) u98 98),Z2181,Z2181⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7512 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4344,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1508,(R Z5276 u36 36),Z1508,Z1508⟩,⟨Z2382,(R (R Z6845 u34 34) u98 98),Z2382,Z2382⟩,⟨(R u119 Z3257 119),(R (R Z7743 u34 34) u98 98),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R Z803 u8 8),Z4688,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1615,Z5673,Z1615,Z1615⟩,⟨Z2542,Z7004,Z2542,Z2542⟩,Z3443⟩⟩,⟨⟨⟨Z186,Z3776,Z186,Z186⟩,⟨Z1110,(R Z4875 u8 8),Z1110,Z1110⟩,⟨(R u101 Z1997 101),Z6262,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 (R u119 Z2888 119) 120),Z7367,(R u120 (R u119 Z2888 119) 120),(R u120 (R u119 Z2888 119) 120)⟩⟩,⟨⟨(R u10 Z475 10),Z4052,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1383 91),Z5073,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2235 44),Z6618,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z3112 57),Z7541,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z685,Z4448,Z685,Z685⟩,⟨Z1526,Z5366,Z1526,Z1526⟩,⟨Z2418,(R (R Z6891 u34 34) u98 98),Z2418,Z2418⟩,⟨(R Z3290 u56 56),Z7772,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z908,(R Z4744 u8 8),Z908,Z908⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5761 u36 36),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2589,(R (R Z7058 u34 34) u98 98),Z2589,Z2589⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z954 27),(R Z4777 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1817,Z5851,Z1817,Z1817⟩,⟨Z2675,(R (R Z7131 u34 34) u98 98),Z2675,Z2675⟩⟩,⟨⟨Z289,Z3835,Z289,Z289⟩,⟨(R (R Z1170 u21 21) u55 55),(R Z4927 u36 36),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z2059,Z6377,Z2059,Z2059⟩,⟨(R u121 Z2941 121),(R (R (R Z7434 u34 34) u80 80) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z577 10),Z4164,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u91 Z1422 91),(R Z5138 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),Z6739,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3181,(R Z7661 u88 88),Z3181,Z3181⟩⟩,⟨⟨Z729,Z4544,Z729,Z729⟩,⟨Z1546,Z5432,Z1546,Z1546⟩,⟨Z2444,(R Z6938 u80 80),Z2444,Z2444⟩,⟨Z3326,Z7814,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1013,(R Z4807 u8 8),Z1013,Z1013⟩,⟨(R (R u37 Z1888 37) u38 38),Z6030,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u37 Z2706 37),Z7169,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z336,Z3880,Z336,Z336⟩,⟨(R (R Z1227 u8 8) u56 56),Z4972,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u10 Z2136 10),(R (R Z6539 u34 34) u98 98),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 Z2976 121),(R Z7462 u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z643,Z4272,Z643,Z643⟩,⟨(R u85 Z1482 85),Z5180,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2368,(R (R (R Z6819 u34 34) u88 88) u98 98),Z2368,Z2368⟩,⟨Z3205,Z7700,Z3205,Z3205⟩⟩,⟨⟨Z780,Z4620,Z780,Z780⟩,⟨(R u91 Z1584 91),Z5508,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2482 u108 108),Z6983,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3745,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1070 85),(R Z4853 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1959 37),Z6091,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2795 120),Z7350,(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4008 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1355,Z5023,Z1355,Z1355⟩,⟨Z2214,Z6572,Z2214,Z2214⟩,⟨(R u44 Z3066 44),(R (R Z7523 u34 34) u98 98),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z673,Z4364,Z673,Z673⟩,⟨Z1512,(R Z5317 u36 36),Z1512,Z1512⟩,⟨Z2392,Z6851,Z2392,Z2392⟩,⟨Z3267,(R (R Z7754 u34 34) u98 98),Z3267,Z3267⟩⟩,⟨⟨(R u65 Z866 65),Z4708,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1622,(R Z5714 u36 36),Z1622,Z1622⟩,⟨Z2556,Z7010,Z2556,Z2556⟩,Z3449⟩⟩,⟨⟨⟨Z190,Z3786,Z190,Z190⟩,⟨Z1114,(R Z4887 u8 8),Z1114,Z1114⟩,⟨Z2011,(R Z6296 u80 80),Z2011,Z2011⟩,⟨(R u120 Z2896 120),Z7374,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u10 Z482 10),Z4088,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1388 91),Z5081,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6627,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z3138 121),Z7556,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u10 Z689 10),Z4468,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1530,(R Z5373 u36 36),Z1530,Z1530⟩,⟨Z2427,Z6896,Z2427,Z2427⟩,⟨(R u120 Z3295 120),Z7783,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z914,(R Z4752 u8 8),Z914,Z914⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5771 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2593 u98 98),(R Z7073 u80 80),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z926,(R Z4757 u8 8),Z926,Z926⟩,⟨Z1765,(R Z5778 u36 36),Z1765,Z1765⟩,⟨(R u119 Z2626 119),Z7089,(R u119 Z2626 119),(R u119 Z2626 119)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3799,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1129 85),Z4904,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z6312 u34 34) u80 80) u98 98),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u57 Z2923 57),(R Z7400 u80 80),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4116,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1393 91),Z5095,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2284 37),Z6698,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3158,(R (R (R Z7643 u34 34) u88 88) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z707,Z4492,Z707,Z707⟩,⟨Z1535,(R Z5380 u36 36),Z1535,Z1535⟩,⟨Z2433,Z6921,Z2433,Z2433⟩,⟨Z3302,Z7790,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3603,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,(R (R Z4789 u8 8) u36 36),Z989,Z989⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5970 u80 80),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2683,Z7137,Z2683,Z2683⟩⟩,⟨⟨(R Z297 u69 69),Z3859,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z4941,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u121 Z2102 121),(R (R (R Z6456 u34 34) u88 88) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2947 57),(R (R (R Z7447 u34 34) u80 80) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4188,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1427 91),Z5146,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2345,Z6770,Z2345,Z2345⟩,⟨Z3192,(R Z7678 u88 88),Z3192,Z3192⟩⟩,⟨⟨Z761,(R Z4564 u36 36),Z761,Z761⟩,⟨Z1553,Z5457,Z1553,Z1553⟩,⟨Z2449,(R (R Z6949 u34 34) u98 98),Z2449,Z2449⟩,⟨Z3353,Z7839,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3691,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1025,(R Z4819 u8 8),Z1025,Z1025⟩,⟨(R u101 Z1895 101),(R (R Z6061 u34 34) u98 98),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2762,(R Z7301 u80 80),Z2762,Z2762⟩⟩,⟨⟨(R Z352 u69 69),Z3888,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4988,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z6550 u34 34) u98 98),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2981 121),(R Z7475 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z651,Z4296,Z651,Z651⟩,⟨Z1501,Z5193,Z1501,Z1501⟩,⟨Z2375,Z6830,Z2375,Z2375⟩,⟨Z3210,(R (R Z7733 u34 34) u98 98),Z3210,Z3210⟩⟩,⟨⟨Z793,Z4652,Z793,Z793⟩,⟨(R u91 Z1592 91),Z5599,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6995 u34 34) u98 98),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3412⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3752,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R Z4862 u8 8) u36 36),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u37 Z1973 37),(R (R Z6132 u34 34) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 (R u119 Z2840 119) 120),(R (R Z7358 u34 34) u98 98),(R u120 (R u119 Z2840 119) 120),(R u120 (R u119 Z2840 119) 120)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4023 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1364 27),Z5040,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2222,Z6605,Z2222,Z2222⟩,⟨(R Z3099 u108 108),(R (R Z7530 u34 34) u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u10 Z678 10),Z4404,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1517,(R Z5342 u36 36),Z1517,Z1517⟩,⟨Z2407,Z6859,Z2407,Z2407⟩,⟨Z3276,(R (R Z7760 u34 34) u98 98),Z3276,Z3276⟩⟩,⟨⟨Z896,(R Z4734 u8 8),Z896,Z896⟩,⟨Z1629,Z5736,Z1629,Z1629⟩,⟨Z2571,Z7022,Z2571,Z2571⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3568,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z931,(R Z4765 u8 8),Z931,Z931⟩,⟨(R Z1789 u36 36),(R Z5788 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2647,(R Z7113 u88 88),Z2647,Z2647⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3813,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1139,Z4910,Z1139,Z1139⟩,⟨(R u120 Z2051 120),(R Z6334 u80 80),(R u120 Z2051 120),(R u120 Z2051 120)⟩,⟨(R u121 Z2932 121),(R Z7405 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4132,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1398 27),Z5115,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2304 101),(R Z6719 u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3167,(R (R (R Z7648 u34 34) u88 88) u98 98),Z3167,Z3167⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4512,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1539,Z5401,Z1539,Z1539⟩,⟨Z2437,Z6926,Z2437,Z2437⟩,⟨Z3306,Z7803,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨Z1004,(R Z4796 u8 8),Z1004,Z1004⟩,⟨(R Z1869 u108 108),(R (R Z5990 u34 34) u98 98),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2687,Z7142,Z2687,Z2687⟩⟩,⟨⟨(R Z321 u8 8),Z3864,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1202,Z4949,Z1202,Z1202⟩,⟨Z2117,(R (R Z6494 u34 34) u98 98),Z2117,Z2117⟩,⟨(R u57 Z2952 57),(R (R (R Z7452 u34 34) u80 80) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4216 u36 36),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1447,Z5158,Z1447,Z1447⟩,⟨(R Z2354 u38 38),(R Z6787 u80 80),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3197,(R (R Z7691 u34 34) u98 98),Z3197,Z3197⟩⟩,⟨⟨Z768,(R Z4584 u36 36),Z768,Z768⟩,⟨(R u27 Z1560 27),(R Z5466 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u44 Z2453 44),(R (R (R Z6972 u34 34) u88 88) u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3699,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1035,(R Z4836 u8 8),Z1035,Z1035⟩,⟨(R u101 Z1934 101),Z6066,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7314,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z392,(R Z3976 u8 8),Z392,Z392⟩,⟨Z1307,(R Z5012 u36 36),Z1307,Z1307⟩,⟨(R u44 Z2172 44),(R (R Z6556 u34 34) u98 98),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7504 u88 88),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4320,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1505,Z5236,Z1505,Z1505⟩,⟨Z2379,(R (R Z6842 u34 34) u98 98),Z2379,Z2379⟩,⟨(R Z3236 u55 55),(R (R Z7738 u34 34) u98 98),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z800,Z4672,Z800,Z800⟩,⟨Z1603,(R Z5616 u36 36),Z1603,Z1603⟩,⟨(R u121 Z2529 121),(R (R Z7000 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3418⟩⟩,⟨⟨⟨Z173,Z3757,Z173,Z173⟩,⟨Z1107,(R (R Z4867 u8 8) u36 36),Z1107,Z1107⟩,⟨(R u101 Z1988 101),Z6168,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u119 (R Z2858 u117 117) 119),Z7364,(R u119 (R Z2858 u117 117) 119),(R u119 (R Z2858 u117 117) 119)⟩⟩,⟨⟨(R u10 Z469 10),(R Z4040 u8 8),(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R u91 Z1380 91),Z5056,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2229 44),Z6612,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z3103 u108 108),Z7536,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u10 Z682 10),Z4428,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1521,Z5356,Z1521,Z1521⟩,⟨Z2414,Z6874,Z2414,Z2414⟩,⟨(R Z3285 u56 56),(R (R Z7767 u34 34) u98 98),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z905,(R (R Z4741 u8 8) u36 36),Z905,Z905⟩,⟨Z1645,Z5752,Z1645,Z1645⟩,⟨Z2582,Z7028,Z2582,Z2582⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,(R Z4769 u8 8),Z935,Z935⟩,⟨Z1813,Z5801,Z1813,Z1813⟩,⟨Z2662,Z7125,Z2662,Z2662⟩⟩,⟨⟨Z285,Z3823,Z285,Z285⟩,⟨Z1148,Z4914,Z1148,Z1148⟩,⟨Z2055,(R (R Z6362 u34 34) u98 98),Z2055,Z2055⟩,⟨(R u121 Z2937 121),(R (R Z7426 u80 80) u88 88),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z565,(R Z4152 u36 36),Z565,Z565⟩,⟨(R u27 Z1402 27),Z5124,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2313 101),Z6723,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3178,(R Z7654 u88 88),Z3178,Z3178⟩⟩,⟨⟨Z724,Z4528,Z724,Z724⟩,⟨Z1543,Z5415,Z1543,Z1543⟩,⟨(R u44 Z2441 44),(R Z6935 u80 80),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3313,Z7809,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3642,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1010,(R (R Z4803 u8 8) u36 36),Z1010,Z1010⟩,⟨(R u37 Z1880 37),Z6016,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2692 120),Z7149,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z331,Z3874,Z331,Z331⟩,⟨(R (R Z1224 u8 8) u56 56),Z4959,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u44 Z2129 44),(R (R Z6536 u34 34) u98 98),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2973 121),(R Z7457 u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z639,Z4260,Z639,Z639⟩,⟨(R u85 Z1475 85),Z5175,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2365,Z6798,Z2365,Z2365⟩,⟨Z3202,(R (R Z7696 u34 34) u98 98),Z3202,Z3202⟩⟩,⟨⟨(R Z773 u80 80),Z4604,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1571 27),Z5488,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2464,(R Z6978 u88 88),Z2464,Z2464⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3729,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1040 u88 88),(R (R Z4849 u8 8) u36 36),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1941 101),Z6086,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2792 120),(R (R Z7343 u34 34) u98 98),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z3992 u8 8),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1344,(R Z5020 u36 36),Z1344,Z1344⟩,⟨Z2196,(R (R Z6560 u34 34) u98 98),Z2196,Z2196⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7513,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4348,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1509,Z5278,Z1509,Z1509⟩,⟨Z2387,(R (R Z6847 u34 34) u98 98),Z2387,Z2387⟩,⟨Z3260,(R (R Z7744 u34 34) u98 98),Z3260,Z3260⟩⟩,⟨⟨Z830,Z4692,Z830,Z830⟩,⟨Z1618,(R Z5708 u36 36),Z1618,Z1618⟩,⟨Z2545,Z7005,Z2545,Z2545⟩,Z3445⟩⟩,⟨⟨⟨Z187,Z3780,Z187,Z187⟩,⟨Z1111,(R Z4876 u8 8),Z1111,Z1111⟩,⟨(R u119 (R u101 Z1998 101) 119),Z6264,(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,⟨(R u120 (R u119 Z2890 119) 120),Z7369,(R u120 (R u119 Z2890 119) 120),(R u120 (R u119 Z2890 119) 120)⟩⟩,⟨⟨(R u10 Z478 10),Z4060,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1384 91),Z5074,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2236 44),Z6619,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z3118 57),Z7543,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z686,Z4452,Z686,Z686⟩,⟨Z1527,Z5367,Z1527,Z1527⟩,⟨Z2420,Z6892,Z2420,Z2420⟩,⟨Z3291,Z7773,Z3291,Z3291⟩⟩,⟨⟨Z909,(R Z4748 u8 8),Z909,Z909⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5765 u36 36),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2590 u98 98),Z7060,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z964 91),(R Z4784 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1850,Z5852,Z1850,Z1850⟩,⟨Z2676,(R (R Z7132 u34 34) u98 98),Z2676,Z2676⟩⟩,⟨⟨Z293,Z3837,Z293,Z293⟩,⟨(R (R Z1174 u21 21) u55 55),Z4928,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u57 Z2070 57),Z6386,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2942 121),(R Z7435 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4168,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1423 91),Z5139,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),Z6740,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3182,(R Z7662 u88 88),Z3182,Z3182⟩⟩,⟨⟨Z732,Z4548,Z732,Z732⟩,⟨Z1548,Z5436,Z1548,Z1548⟩,⟨Z2445,(R Z6940 u80 80),Z2445,Z2445⟩,⟨Z3339,Z7816,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1014,(R Z4810 u8 8),Z1014,Z1014⟩,⟨(R u101 Z1889 101),Z6038,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2708 37),(R Z7296 u80 80),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z347 u69 69),Z3881,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4976,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6540 u34 34) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2977 121),(R Z7463 u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z644,(R Z4276 u36 36),Z644,Z644⟩,⟨Z1483,Z5184,Z1483,Z1483⟩,⟨Z2369,(R Z6821 u88 88),Z2369,Z2369⟩,⟨Z3206,Z7701,Z3206,Z3206⟩⟩,⟨⟨Z783,Z4624,Z783,Z783⟩,⟨(R u91 Z1585 91),(R Z5544 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6986,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3746,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1073 85),(R Z4856 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1960 37),(R Z6110 u80 80),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2797,(R (R Z7353 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z4012 u8 8) u36 36),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1356 u74 74),Z5026,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2217 u108 108),Z6580,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u44 Z3069 44),(R (R Z7525 u34 34) u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z674,Z4368,Z674,Z674⟩,⟨Z1513,Z5320,Z1513,Z1513⟩,⟨Z2401,Z6853,Z2401,Z2401⟩,⟨Z3268,(R (R Z7755 u34 34) u98 98),Z3268,Z3268⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4724,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1623,(R Z5715 u36 36),Z1623,Z1623⟩,⟨Z2559,Z7011,Z2559,Z2559⟩,Z3465⟩⟩,⟨⟨⟨Z191,Z3789,Z191,Z191⟩,⟨Z1115,(R Z4888 u8 8),Z1115,Z1115⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z6308 u80 80),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2899 120),Z7376,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u10 Z483 10),Z4092,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u91 Z1389 91),Z5082,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6628,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z3143 121),Z7558,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4472,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1531,(R Z5375 u36 36),Z1531,Z1531⟩,⟨Z2429,Z6897,Z2429,Z2429⟩,⟨(R u120 Z3298 120),Z7784,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z918,(R Z4753 u8 8),Z918,Z918⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5772 u36 36),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2594,(R Z7074 u80 80),Z2594,Z2594⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z927,(R (R Z4758 u8 8) u36 36),Z927,Z927⟩,⟨(R Z1786 u36 36),(R Z5780 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u119 Z2632 119),(R (R (R Z7108 u34 34) u88 88) u98 98),(R u119 Z2632 119),(R u119 Z2632 119)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3805,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1130 85),Z4905,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z6318 u80 80),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2929 57),(R (R (R Z7401 u34 34) u80 80) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4120,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1394,Z5099,Z1394,Z1394⟩,⟨(R u37 Z2285 37),Z6713,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3160,(R (R (R Z7644 u34 34) u88 88) u98 98),Z3160,Z3160⟩⟩,⟨⟨Z717,Z4496,Z717,Z717⟩,⟨Z1536,(R Z5381 u36 36),Z1536,Z1536⟩,⟨Z2434,(R (R Z6922 u34 34) u98 98),Z2434,Z2434⟩,⟨Z3303,Z7791,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3604,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1000,(R Z4792 u8 8),Z1000,Z1000⟩,⟨(R (R Z1866 u98 98) u108 108),Z5974,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u120 Z2684 120),Z7139,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R Z298 u69 69),Z3860,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z4943,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u121 Z2106 121),(R Z6462 u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2948 57),(R (R (R Z7448 u34 34) u80 80) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4196,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1428 91),Z5147,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2350 u38 38),Z6774,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3193,(R Z7679 u88 88),Z3193,Z3193⟩⟩,⟨⟨Z764,(R Z4568 u36 36),Z764,Z764⟩,⟨(R u27 Z1554 27),Z5461,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2450,Z6950,Z2450,Z2450⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3692,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1029,(R Z4827 u8 8),Z1029,Z1029⟩,⟨(R u101 Z1898 101),(R (R Z6062 u34 34) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2771,(R (R Z7310 u34 34) u98 98),Z2771,Z2771⟩⟩,⟨⟨Z380,Z3890,Z380,Z380⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4993,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z6553 u34 34) u98 98),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2982 121),(R Z7482 u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z654,Z4304,Z654,Z654⟩,⟨Z1502,Z5211,Z1502,Z1502⟩,⟨Z2376,Z6833,Z2376,Z2376⟩,⟨Z3211,(R (R Z7735 u34 34) u98 98),Z3211,Z3211⟩⟩,⟨⟨Z796,Z4656,Z796,Z796⟩,⟨(R u91 Z1596 91),Z5600,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2490 57),(R (R Z6996 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3413⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3753,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R Z4863 u8 8) u36 36),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u101 Z1985 101),Z6136,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u120 (R u119 Z2841 119) 120),(R (R Z7359 u34 34) u98 98),(R u120 (R u119 Z2841 119) 120),(R u120 (R u119 Z2841 119) 120)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4024 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1377 27),Z5041,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2224 44),Z6607,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3100,Z7531,Z3100,Z3100⟩⟩,⟨⟨Z679,Z4412,Z679,Z679⟩,⟨Z1518,Z5345,Z1518,Z1518⟩,⟨Z2409,Z6860,Z2409,Z2409⟩,⟨Z3277,(R (R Z7762 u34 34) u98 98),Z3277,Z3277⟩⟩,⟨⟨Z898,(R Z4735 u8 8),Z898,Z898⟩,⟨Z1630,Z5737,Z1630,Z1630⟩,⟨Z2574,Z7023,Z2574,Z2574⟩,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3570,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z932,(R Z4766 u8 8),Z932,Z932⟩,⟨Z1799,Z5789,Z1799,Z1799⟩,⟨Z2649,(R Z7115 u88 88),Z2649,Z2649⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3814,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1140,(R Z4911 u36 36),Z1140,Z1140⟩,⟨Z2052,(R Z6348 u80 80),Z2052,Z2052⟩,⟨(R u121 Z2933 121),(R Z7406 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4140,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1399 27),Z5116,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2307 101),Z6720,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3172,(R (R (R Z7649 u34 34) u88 88) u98 98),Z3172,Z3172⟩⟩,⟨⟨(R Z721 u80 80),(R Z4516 u36 36),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1540,Z5402,Z1540,Z1540⟩,⟨Z2438,Z6927,Z2438,Z2438⟩,⟨(R u120 Z3307 120),Z7804,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,(R Z4797 u8 8),Z1005,Z1005⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R Z5992 u34 34) u98 98),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2688,Z7144,Z2688,Z2688⟩⟩,⟨⟨(R Z322 u8 8),Z3866,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1203,Z4950,Z1203,Z1203⟩,⟨(R u44 Z2118 44),(R (R Z6495 u34 34) u98 98),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u57 Z2953 57),(R Z7453 u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4220,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R Z1469 u21 21),Z5164,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2355 u38 38),(R Z6792 u80 80),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3199,(R (R Z7692 u34 34) u98 98),Z3199,Z3199⟩⟩,⟨⟨Z770,(R Z4588 u36 36),Z770,Z770⟩,⟨(R u27 Z1564 27),(R Z5467 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u44 Z2454 44),(R Z6973 u88 88),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3724,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1036 u88 88),(R Z4838 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1935 101),Z6070,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R (R Z7333 u34 34) u88 88) u98 98),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z3980 u8 8),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u10 Z1321 10),(R Z5013 u36 36),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u44 Z2175 44),(R (R Z6557 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7506 u88 88),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4328,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1506,Z5247,Z1506,Z1506⟩,⟨Z2380,(R (R Z6843 u34 34) u98 98),Z2380,Z2380⟩,⟨(R u119 Z3245 119),(R (R Z7740 u34 34) u98 98),(R u119 Z3245 119),(R u119 Z3245 119)⟩⟩,⟨⟨(R Z801 u8 8),Z4676,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1606,Z5661,Z1606,Z1606⟩,⟨(R Z2537 u117 117),Z7001,(R Z2537 u117 117),(R Z2537 u117 117)⟩,Z3420⟩⟩,⟨⟨⟨Z184,Z3763,Z184,Z184⟩,⟨Z1108,(R Z4869 u8 8),Z1108,Z1108⟩,⟨(R u101 Z1995 101),(R (R Z6254 u34 34) u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 (R u119 Z2886 119) 120),Z7365,(R u120 (R u119 Z2886 119) 120),(R u120 (R u119 Z2886 119) 120)⟩⟩,⟨⟨(R u10 Z471 10),(R Z4044 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1381 91),Z5065,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2230 44),Z6614,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z3106 57),Z7538,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4432 u36 36),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1522,Z5357,Z1522,Z1522⟩,⟨Z2415,Z6885,Z2415,Z2415⟩,⟨(R Z3288 u56 56),Z7770,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z906,(R Z4742 u8 8),Z906,Z906⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5754 u36 36),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2585,Z7031,Z2585,Z2585⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z941 27),(R Z4773 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1814,Z5820,Z1814,Z1814⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7128 u34 34) u98 98),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨Z287,Z3830,Z287,Z287⟩,⟨Z1154,Z4922,Z1154,Z1154⟩,⟨(R u120 Z2056 120),(R (R Z6364 u34 34) u98 98),(R u120 Z2056 120),(R u120 Z2056 120)⟩,⟨(R u121 Z2939 121),(R (R Z7428 u80 80) u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u44 Z574 44),Z4156,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1403 27),Z5125,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2316 101),Z6728,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3179,(R Z7655 u88 88),Z3179,Z3179⟩⟩,⟨⟨Z726,Z4532,Z726,Z726⟩,⟨Z1544,Z5417,Z1544,Z1544⟩,⟨(R u44 Z2442 44),(R (R (R Z6936 u34 34) u80 80) u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3317,Z7811,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1011,(R Z4804 u8 8),Z1011,Z1011⟩,⟨(R u37 Z1881 37),Z6018,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2693,Z7151,Z2693,Z2693⟩⟩,⟨⟨Z332,Z3875,Z332,Z332⟩,⟨(R (R Z1225 u8 8) u56 56),Z4963,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R Z6537 u34 34) u98 98),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2974 121),(R Z7458 u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z640,Z4264,Z640,Z640⟩,⟨Z1477,Z5176,Z1477,Z1477⟩,⟨Z2366,Z6800,Z2366,Z2366⟩,⟨Z3203,Z7697,Z3203,Z3203⟩⟩,⟨⟨(R Z774 u80 80),Z4612,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1572 27),Z5506,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2469,(R Z6979 u88 88),Z2469,Z2469⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3742,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1041 u88 88),(R Z4850 u8 8),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1957 u98 98),Z6089,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨(R u120 Z2793 120),Z7344,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z3996 u8 8),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1351,Z5021,Z1351,Z1351⟩,⟨Z2207,(R (R Z6566 u34 34) u98 98),Z2207,Z2207⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7516,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z671,Z4352,Z671,Z671⟩,⟨Z1510,Z5292,Z1510,Z1510⟩,⟨Z2388,Z6848,Z2388,Z2388⟩,⟨Z3264,(R (R Z7745 u34 34) u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z859 65),Z4700,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1620,(R Z5709 u36 36),Z1620,Z1620⟩,⟨Z2548,Z7006,Z2548,Z2548⟩,Z3446⟩⟩,⟨⟨⟨Z188,Z3783,Z188,Z188⟩,⟨Z1112,(R Z4883 u8 8),Z1112,Z1112⟩,⟨(R u101 Z1999 101),Z6278,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 (R u119 Z2891 119) 120),Z7371,(R u120 (R u119 Z2891 119) 120),(R u120 (R u119 Z2891 119) 120)⟩⟩,⟨⟨(R u10 Z480 10),Z4080,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1385 91),Z5077,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2239 44),Z6620,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z3132 121),Z7545,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z687,Z4460,Z687,Z687⟩,⟨Z1528,Z5370,Z1528,Z1528⟩,⟨Z2421,Z6893,Z2421,Z2421⟩,⟨(R u120 Z3292 120),Z7775,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z911,(R Z4750 u8 8),Z911,Z911⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5767 u36 36),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2591 u98 98),(R Z7068 u80 80),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3598,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),(R Z4786 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1851,Z5872,Z1851,Z1851⟩,⟨(R u120 Z2679 120),(R (R Z7133 u34 34) u98 98),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R Z294 u69 69),Z3841,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1186 85),Z4930,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u57 Z2076 57),Z6398,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2943 121),(R Z7438 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4172,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1424 91),Z5140,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2325,Z6743,Z2325,Z2325⟩,⟨Z3184,(R Z7663 u88 88),Z3184,Z3184⟩⟩,⟨⟨Z733,Z4552,Z733,Z733⟩,⟨Z1549,Z5441,Z1549,Z1549⟩,⟨(R u44 Z2446 44),(R Z6942 u80 80),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3341,Z7833,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1015,(R Z4811 u8 8),Z1015,Z1015⟩,⟨(R u101 Z1890 101),(R Z6042 u80 80),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2722 u21 21) u55 55),(R (R (R Z7297 u34 34) u80 80) u98 98),(R (R Z2722 u21 21) u55 55),(R (R Z2722 u21 21) u55 55)⟩⟩,⟨⟨(R Z348 u69 69),Z3882,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4977,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z6545 u34 34) u98 98),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2978 121),(R Z7465 u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z647,Z4280,Z647,Z647⟩,⟨(R u85 Z1493 85),Z5190,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2370,(R Z6823 u88 88),Z2370,Z2370⟩,⟨Z3207,Z7702,Z3207,Z3207⟩⟩,⟨⟨Z787,Z4632,Z787,Z787⟩,⟨(R u91 Z1586 91),(R Z5550 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6989,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3747,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4857 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1962 37),(R (R Z6129 u34 34) u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2804 u117 117),(R (R Z7354 u34 34) u98 98),(R Z2804 u117 117),(R Z2804 u117 117)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4016 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1357 u74 74),Z5029,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2219 u108 108),Z6590,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u44 Z3072 44),(R (R Z7526 u34 34) u98 98),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z675,Z4380,Z675,Z675⟩,⟨Z1514,Z5321,Z1514,Z1514⟩,⟨Z2402,Z6855,Z2402,Z2402⟩,⟨Z3270,(R (R Z7756 u34 34) u98 98),Z3270,Z3270⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4728,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1624,(R Z5716 u36 36),Z1624,Z1624⟩,⟨Z2563,Z7012,Z2563,Z2563⟩,Z3469⟩⟩,⟨⟨⟨Z192,Z3791,Z192,Z192⟩,⟨(R u85 Z1126 85),(R Z4901 u8 8),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z6309 u34 34) u80 80) u98 98),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u120 Z2902 120),Z7384,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u10 Z485 10),Z4096,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1390 91),Z5085,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6658,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z3144 121),Z7560,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z691,(R Z4476 u36 36),Z691,Z691⟩,⟨Z1532,(R Z5376 u36 36),Z1532,Z1532⟩,⟨Z2430,Z6898,Z2430,Z2430⟩,⟨(R u120 Z3299 120),Z7786,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z920,(R Z4754 u8 8),Z920,Z920⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5773 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2597,(R (R Z7085 u34 34) u98 98),Z2597,Z2597⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z929,(R Z4759 u8 8),Z929,Z929⟩,⟨(R Z1787 u36 36),(R Z5782 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u119 Z2639 119),(R Z7109 u88 88),(R u119 Z2639 119),(R u119 Z2639 119)⟩⟩,⟨⟨Z247,Z3810,Z247,Z247⟩,⟨(R u85 Z1131 85),Z4906,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u120 Z2047 120),(R Z6319 u80 80),(R u120 Z2047 120),(R u120 Z2047 120)⟩,⟨(R u121 Z2930 121),(R Z7402 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4124,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1395 27),Z5100,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2291 37),Z6715,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3161,(R (R (R Z7646 u34 34) u88 88) u98 98),Z3161,Z3161⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4504,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1537,Z5397,Z1537,Z1537⟩,⟨Z2435,Z6923,Z2435,Z2435⟩,⟨(R u120 Z3304 120),Z7793,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1001,(R Z4793 u8 8),Z1001,Z1001⟩,⟨(R Z1867 u98 98),(R Z5982 u88 88),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u120 Z2685 120),Z7140,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨(R u119 Z1193 119),Z4945,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u121 Z2109 121),(R Z6482 u88 88),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2950 57),(R (R (R Z7449 u34 34) u80 80) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4204,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1429 91),(R Z5148 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2351 u38 38),(R (R (R Z6783 u34 34) u80 80) u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3194,(R (R Z7688 u34 34) u98 98),Z3194,Z3194⟩⟩,⟨⟨Z765,(R Z4572 u36 36),Z765,Z765⟩,⟨(R u27 Z1558 27),Z5462,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2451,Z6951,Z2451,Z2451⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3694,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1030,(R (R Z4828 u8 8) u36 36),Z1030,Z1030⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R Z6063 u34 34) u98 98),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7311,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z383,Z3891,Z383,Z383⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5003,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2170,(R (R Z6554 u34 34) u98 98),Z2170,Z2170⟩,⟨Z2998,(R (R (R Z7502 u34 34) u88 88) u98 98),Z2998,Z2998⟩⟩,⟨⟨Z656,Z4308,Z656,Z656⟩,⟨Z1503,Z5215,Z1503,Z1503⟩,⟨Z2377,(R (R Z6839 u34 34) u98 98),Z2377,Z2377⟩,⟨(R Z3233 u55 55),(R (R Z7736 u34 34) u98 98),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R Z798 u8 8),Z4664,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1597 91),Z5606,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2497 57),(R (R Z6997 u34 34) u98 98),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3415⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3754,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1095,(R (R Z4865 u8 8) u36 36),Z1095,Z1095⟩,⟨(R u101 Z1986 101),Z6140,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u120 (R u119 Z2842 119) 120),(R (R Z7361 u34 34) u98 98),(R u120 (R u119 Z2842 119) 120),(R u120 (R u119 Z2842 119) 120)⟩⟩,⟨⟨(R u10 Z462 10),(R Z4028 u8 8),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u91 Z1378 91),Z5054,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2226 44),Z6608,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R Z3101 u108 108),Z7533,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z680,Z4416,Z680,Z680⟩,⟨Z1519,Z5346,Z1519,Z1519⟩,⟨Z2411,Z6862,Z2411,Z2411⟩,⟨Z3280,(R (R Z7763 u34 34) u98 98),Z3280,Z3280⟩⟩,⟨⟨Z901,(R Z4736 u8 8),Z901,Z901⟩,⟨Z1631,Z5750,Z1631,Z1631⟩,⟨Z2578,Z7026,Z2578,Z2578⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z933,(R Z4767 u8 8),Z933,Z933⟩,⟨Z1811,Z5793,Z1811,Z1811⟩,⟨Z2651,(R (R Z7118 u34 34) u98 98),Z2651,Z2651⟩⟩,⟨⟨(R Z272 u38 38),Z3816,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1141,Z4912,Z1141,Z1141⟩,⟨(R u120 Z2053 120),(R Z6354 u88 88),(R u120 Z2053 120),(R u120 Z2053 120)⟩,⟨(R u121 Z2934 121),(R Z7410 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4144,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1400 27),Z5119,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2310 101),(R (R Z6721 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3173,(R (R (R Z7651 u34 34) u88 88) u98 98),Z3173,Z3173⟩⟩,⟨⟨(R Z722 u74 74),Z4520,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1541,Z5405,Z1541,Z1541⟩,⟨Z2439,Z6928,Z2439,Z2439⟩,⟨(R u120 Z3308 120),Z7805,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3619,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1007,(R Z4800 u8 8),Z1007,Z1007⟩,⟨(R u37 Z1878 37),Z5998,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u120 Z2690 120),Z7146,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R Z323 u8 8),Z3868,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1206,Z4955,Z1206,Z1206⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6518,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨(R u57 Z2955 57),(R Z7455 u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z618,Z4236,Z618,Z618⟩,⟨Z1470,Z5165,Z1470,Z1470⟩,⟨Z2356,(R (R Z6796 u34 34) u98 98),Z2356,Z2356⟩,⟨Z3200,(R (R Z7693 u34 34) u98 98),Z3200,Z3200⟩⟩,⟨⟨(R Z771 u80 80),Z4592,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1566 27),(R Z5472 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2455,(R Z6974 u88 88),Z2455,Z2455⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3726,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1037 u88 88),(R Z4842 u8 8),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1939 101),Z6071,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2790 120),(R Z7334 u88 88),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R Z402 u88 88),(R Z3984 u8 8),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u10 Z1324 10),(R Z5014 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 Z2179 44),(R (R Z6558 u34 34) u98 98),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7507 u88 88),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4332 u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1507,Z5261,Z1507,Z1507⟩,⟨Z2381,(R (R Z6844 u34 34) u98 98),Z2381,Z2381⟩,⟨(R u119 Z3251 119),(R (R Z7742 u34 34) u98 98),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R Z802 u8 8),Z4684,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1614,(R Z5671 u36 36),Z1614,Z1614⟩,⟨Z2541,Z7003,Z2541,Z2541⟩,Z3441⟩⟩,⟨⟨⟨Z185,Z3775,Z185,Z185⟩,⟨Z1109,(R Z4870 u8 8),Z1109,Z1109⟩,⟨(R u119 (R u101 Z1996 101) 119),(R (R Z6256 u34 34) u98 98),(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,⟨(R u120 (R u119 Z2887 119) 120),Z7366,(R u120 (R u119 Z2887 119) 120),(R u120 (R u119 Z2887 119) 120)⟩⟩,⟨⟨(R u10 Z472 10),(R Z4048 u8 8),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1382 91),Z5066,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2233 44),Z6617,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z3110 57),Z7540,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u10 Z684 10),Z4444,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1524,(R Z5363 u36 36),Z1524,Z1524⟩,⟨Z2416,Z6887,Z2416,Z2416⟩,⟨(R Z3289 u56 56),Z7771,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z907,(R Z4743 u8 8),Z907,Z907⟩,⟨(R Z1654 u88 88),(R Z5760 u36 36),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2588 u98 98),Z7033,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z945 27),(R Z4776 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1815,Z5850,Z1815,Z1815⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z7129 u34 34) u98 98),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨Z288,Z3833,Z288,Z288⟩,⟨Z1156,Z4926,Z1156,Z1156⟩,⟨(R u120 Z2057 120),Z6370,(R u120 Z2057 120),(R u120 Z2057 120)⟩,⟨(R u121 Z2940 121),(R (R Z7429 u80 80) u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z576 10),Z4160,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1421 91),Z5136,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),(R (R Z6738 u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3180,(R Z7656 u88 88),Z3180,Z3180⟩⟩,⟨⟨Z728,Z4536,Z728,Z728⟩,⟨Z1545,Z5431,Z1545,Z1545⟩,⟨Z2443,(R Z6937 u80 80),Z2443,Z2443⟩,⟨Z3319,Z7812,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3647,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1012,(R Z4806 u8 8),Z1012,Z1012⟩,⟨(R u37 Z1885 37),Z6026,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2697,Z7166,Z2697,Z2697⟩⟩,⟨⟨Z334,Z3879,Z334,Z334⟩,⟨(R (R Z1226 u8 8) u56 56),Z4964,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u44 (R u10 Z2133 10) 44),(R (R Z6538 u34 34) u98 98),(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,⟨(R u121 Z2975 121),(R Z7460 u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z642,Z4268,Z642,Z642⟩,⟨(R u85 Z1481 85),Z5177,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2367,Z6803,Z2367,Z2367⟩,⟨Z3204,Z7699,Z3204,Z3204⟩⟩,⟨⟨(R Z775 u80 80),Z4616,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1580 91),Z5507,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2475,(R (R Z6982 u34 34) u98 98),Z2475,Z2475⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3743,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1069 85),(R Z4852 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1958,Z6090,Z1958,Z1958⟩,⟨(R u120 Z2794 120),Z7347,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z406,(R Z4000 u8 8),Z406,Z406⟩,⟨(R Z1354 u74 74),Z5022,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2211,Z6570,Z2211,Z2211⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7522 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4360,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1511,Z5316,Z1511,Z1511⟩,⟨Z2390,Z6850,Z2390,Z2390⟩,⟨Z3265,(R (R Z7747 u34 34) u98 98),Z3265,Z3265⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4704,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1621,(R Z5710 u36 36),Z1621,Z1621⟩,⟨Z2554,Z7008,Z2554,Z2554⟩,Z3447⟩⟩,⟨⟨⟨Z189,Z3784,Z189,Z189⟩,⟨Z1113,(R Z4886 u8 8),Z1113,Z1113⟩,⟨(R u119 (R u101 Z2000 101) 119),(R Z6294 u80 80),(R u119 (R u101 Z2000 101) 119),(R u119 (R u101 Z2000 101) 119)⟩,⟨(R u120 (R u119 Z2893 119) 120),Z7372,(R u120 (R u119 Z2893 119) 120),(R u120 (R u119 Z2893 119) 120)⟩⟩,⟨⟨(R u10 Z481 10),(R Z4084 u36 36),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1387 91),(R Z5078 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2242 44),Z6625,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z3137 121),Z7552,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u10 Z688 10),Z4464,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1529,Z5372,Z1529,Z1529⟩,⟨Z2424,Z6895,Z2424,Z2424⟩,⟨Z3293,Z7782,Z3293,Z3293⟩⟩,⟨⟨Z913,(R Z4751 u8 8),Z913,Z913⟩,⟨Z1659,(R Z5768 u36 36),Z1659,Z1659⟩,⟨(R Z2592 u98 98),(R (R (R Z7072 u34 34) u80 80) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3599,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z971 91),(R Z4787 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1854,Z5954,Z1854,Z1854⟩,⟨(R u120 Z2680 120),(R (R Z7134 u34 34) u98 98),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R Z295 u69 69),Z3854,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z4935,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z2086,(R Z6450 u88 88),Z2086,Z2086⟩,⟨(R u121 Z2945 121),(R (R (R Z7444 u34 34) u80 80) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u44 Z583 44),Z4180,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1425 91),Z5141,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2329,Z6745,Z2329,Z2329⟩,⟨Z3187,(R Z7673 u88 88),Z3187,Z3187⟩⟩,⟨⟨Z739,(R Z4556 u36 36),Z739,Z739⟩,⟨Z1550,Z5443,Z1550,Z1550⟩,⟨(R u44 Z2447 44),(R Z6947 u88 88),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3351,Z7836,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,⟨Z1018,(R Z4812 u8 8),Z1018,Z1018⟩,⟨(R u101 Z1891 101),Z6046,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2753,(R Z7298 u80 80),Z2753,Z2753⟩⟩,⟨⟨(R Z349 u69 69),Z3883,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4980,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z6546 u34 34) u98 98),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2979 121),(R Z7467 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z648,Z4288,Z648,Z648⟩,⟨Z1496,Z5191,Z1496,Z1496⟩,⟨Z2371,(R Z6824 u88 88),Z2371,Z2371⟩,⟨Z3208,Z7704,Z3208,Z3208⟩⟩,⟨⟨Z789,Z4640,Z789,Z789⟩,⟨(R u91 Z1590 91),Z5587,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2485 u80 80),(R (R Z6992 u34 34) u98 98),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3749,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R Z4858 u8 8),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u37 Z1969 37),(R (R Z6130 u34 34) u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 (R u119 Z2837 119) 120),(R (R Z7356 u34 34) u98 98),(R u120 (R u119 Z2837 119) 120),(R u120 (R u119 Z2837 119) 120)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4020 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1358 u74 74),Z5033,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2220 u108 108),Z6592,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3074,(R (R Z7527 u34 34) u98 98),Z3074,Z3074⟩⟩,⟨⟨(R u10 Z676 10),(R Z4384 u36 36),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1515,Z5333,Z1515,Z1515⟩,⟨Z2404,Z6857,Z2404,Z2404⟩,⟨Z3271,(R (R Z7758 u34 34) u98 98),Z3271,Z3271⟩⟩,⟨⟨Z883,Z4732,Z883,Z883⟩,⟨Z1626,Z5732,Z1626,Z1626⟩,⟨(R Z2565 u34 34),Z7013,(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3470⟩⟩,⟨⟨⟨Z193,Z3792,Z193,Z193⟩,⟨(R u85 Z1127 85),(R Z4902 u8 8),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R Z6310 u34 34) u80 80) u98 98),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 (R Z2911 u88 88) 120),Z7388,(R u120 (R Z2911 u88 88) 120),(R u120 (R Z2911 u88 88) 120)⟩⟩,⟨⟨(R u27 Z531 27),Z4104,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1391 91),Z5089,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2276,Z6688,Z2276,Z2276⟩,⟨(R u121 Z3150 121),(R (R (R Z7633 u34 34) u88 88) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z705,Z4480,Z705,Z705⟩,⟨Z1533,(R Z5377 u36 36),Z1533,Z1533⟩,⟨Z2431,Z6900,Z2431,Z2431⟩,⟨Z3300,Z7787,Z3300,Z3300⟩⟩,⟨⟨Z922,(R Z4755 u8 8),Z922,Z922⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5774 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2604,Z7086,Z2604,Z2604⟩,Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32921 ok32921)
